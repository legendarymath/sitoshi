"""Verify opened seed trees and reconstruct binary VOLE columns on one core.

SVF1 is a standalone benchmark encoding. A tree commits to its ordered leaf
seeds. U is the XOR of all expanded leaf rows. W_j is the XOR of rows whose
leaf index has bit j set. Each tree publishes C = U xor w for a common w.
For a hidden index h the opened leaves suffice to compute
    Q_j = XOR(rows[i] where bit_j(i xor h)) xor bit_j(h) * C
        = W_j xor bit_j(h) * w.
The prover calculates the right side, including the hidden row. The two native
verifiers calculate the left side with either per-leaf or per-subtree XORs.
A public synthetic payment digest enters the opening challenge. This component
does not prove a payment authorization, a BIP-32 derivation or HMAC gates.
"""

import ctypes
import hashlib
import json
import os
from pathlib import Path
import platform
import ssl
import statistics
import subprocess
import sys
import tempfile
import time


WIDTH = 195590
ROW_BYTES = (WIDTH + 7) // 8
WIDTH_MASK = (1 << WIDTH) - 1
MAGIC = b'SVF1'
PAYMENT = hashlib.sha256(b'Sitoshi SVF1 synthetic payment').digest()
TRIALS = 8
ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sr1h_seed_opening_subtree_row_fold.json'


def digest(data):
    return hashlib.sha256(data).digest()


def row_value(data):
    return int.from_bytes(hashlib.shake_256(data).digest(ROW_BYTES), 'little') & WIDTH_MASK


def row_bytes(value):
    return value.to_bytes(ROW_BYTES, 'little')


def tree_fixture(tau, tree_id, depth):
    layers = [[digest(b'SVF1 public fixture' + bytes([tau, tree_id]))]]
    for _ in range(depth):
        children = []
        for seed in layers[-1]:
            pair = hashlib.sha512(b'S' + seed).digest()
            children.extend((pair[:32], pair[32:]))
        layers.append(children)
    leaves = layers[-1]
    hashes = [digest(b'L' + seed) for seed in leaves]
    leaf_hashes = hashes.copy()
    while len(hashes) > 1:
        hashes = [digest(b'N' + a + b) for a, b in zip(hashes[::2], hashes[1::2])]
    full_xor = 0
    prover_columns = [0] * depth
    for index, seed in enumerate(leaves):
        value = row_value(b'R' + seed)
        full_xor ^= value
        for bit in range(depth):
            if index & (1 << bit):
                prover_columns[bit] ^= value
    return layers, leaf_hashes, hashes[0], full_xor, prover_columns


def make_fixture(tau):
    depths = [128 // tau + int(t < 128 % tau) for t in range(tau)]
    witness = row_value(b'SVF1 shared synthetic witness')
    prefix = bytearray(MAGIC + bytes([tau]))
    trees = []
    for t, depth in enumerate(depths):
        layers, leaf_hashes, root, full_xor, columns = tree_fixture(tau, t, depth)
        prefix.extend(root + row_bytes(full_xor ^ witness))
        trees.append((layers, leaf_hashes, columns))
    challenge = int.from_bytes(digest(b'C' + PAYMENT + prefix)[:16], 'little')
    answer = hashlib.sha256()
    opening = bytearray()
    indices = []
    for depth, (layers, leaf_hashes, columns) in zip(depths, trees):
        hidden = challenge & ((1 << depth) - 1)
        challenge >>= depth
        indices.append(hidden)
        opening.extend(leaf_hashes[hidden])
        for bit in reversed(range(depth)):
            opening.extend(layers[depth - bit][(hidden >> bit) ^ 1])
        for bit, column in enumerate(columns):
            answer.update(row_bytes(column ^ (witness if hidden & (1 << bit) else 0)))
    assert sum(depths) == 128 and challenge == 0
    assert len(opening) == 32 * (tau + sum(depths))
    return bytes(prefix + opening), answer.digest(), depths, indices


NATIVE = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <memory>
#include <stdexcept>
#include <vector>
#include <openssl/evp.h>
#include <openssl/sha.h>

using Byte = unsigned char;
using Row = std::vector<Byte>;
using Hash = std::array<Byte, 32>;
constexpr size_t WIDTH = 195590;
constexpr size_t B = (WIDTH + 7) / 8;
constexpr Byte LAST = (1u << (WIDTH % 8)) - 1;

void add(Row& dst, const Row& src) {
    for (size_t i = 0; i < B; ++i) dst[i] ^= src[i];
}

Hash leaf_hash(const Byte* seed) {
    Byte data[33] = {'L'};
    std::copy_n(seed, 32, data + 1);
    Hash h;
    SHA256(data, sizeof(data), h.data());
    return h;
}

Hash node_hash(const Hash& left, const Hash& right) {
    Byte data[65] = {'N'};
    std::copy(left.begin(), left.end(), data + 1);
    std::copy(right.begin(), right.end(), data + 33);
    Hash h;
    SHA256(data, sizeof(data), h.data());
    return h;
}

struct Tree {
    int depth, hidden;
    bool grouped;
    const Byte* opening;
    EVP_MD_CTX* xof;
    std::vector<Row> columns, scratch;

    Tree(int d, int h, bool g, const Byte* o, EVP_MD_CTX* ctx)
        : depth(d), hidden(h), grouped(g), opening(o), xof(ctx),
          columns(d, Row(B)), scratch(d, Row(B)) {}

    void expand_row(const Byte* seed, Row& target) {
        Byte data[33] = {'R'};
        std::copy_n(seed, 32, data + 1);
        if (EVP_DigestInit_ex(xof, EVP_shake256(), nullptr) != 1 ||
            EVP_DigestUpdate(xof, data, sizeof(data)) != 1 ||
            EVP_DigestFinalXOF(xof, target.data(), B) != 1)
            throw std::runtime_error("SHAKE256 expansion failed");
        target.back() &= LAST;
    }

    // A null seed identifies the unique subtree containing the hidden leaf.
    // Each recursive level owns one right-child buffer. The left child uses total.
    Hash visit(int level, int prefix, const Byte* seed, Row& total) {
        if (level == depth) {
            if (!seed) {
                if (prefix != hidden) throw std::logic_error("hidden path");
                std::fill(total.begin(), total.end(), 0);
                Hash h;
                std::copy_n(opening, 32, h.begin());
                return h;
            }
            expand_row(seed, total);
            if (!grouped) {
                for (int j = 0; j < depth; ++j)
                    if ((prefix ^ hidden) & (1 << j)) add(columns[j], total);
            }
            return leaf_hash(seed);
        }
        const int bit = depth - level - 1;
        const bool hidden_right = (hidden & (1 << bit)) != 0;
        Byte derived[64];
        const Byte *left, *right;
        if (seed) {
            Byte parent[33] = {'S'};
            std::copy_n(seed, 32, parent + 1);
            SHA512(parent, sizeof(parent), derived);
            left = derived;
            right = derived + 32;
        } else {
            const Byte* sibling = opening + 32 * (1 + level);
            left = hidden_right ? sibling : nullptr;
            right = hidden_right ? nullptr : sibling;
        }
        Hash a = visit(level + 1, prefix * 2, left, total);
        Row& right_total = scratch[level];
        Hash b = visit(level + 1, prefix * 2 + 1, right, right_total);
        if (grouped) {
            add(columns[bit], hidden_right ? total : right_total);
            if (level > 0) add(total, right_total);
        }
        return node_hash(a, b);
    }
};

// 1 = verified, 0 = invalid wire, -1 = internal error.
extern "C" int verify(const Byte* wire, size_t size, const Byte* payment,
                      int mode, Byte* output) {
    try {
        if (size < 5 || std::memcmp(wire, "SVF1", 4)) return 0;
        const int tau = wire[4];
        if (tau != 15 && tau != 16) return 0;
        if (mode != 0 && mode != 1) return -1;
        const size_t prefix_size = 5 + tau * (32 + B);
        if (size != prefix_size + 32 * (tau + 128)) return 0;
        for (int t = 0; t < tau; ++t)
            if (wire[5 + (t + 1) * (32 + B) - 1] & ~LAST) return 0;
        SHA256_CTX transcript, answer;
        Hash challenge;
        SHA256_Init(&transcript);
        SHA256_Update(&transcript, "C", 1);
        SHA256_Update(&transcript, payment, 32);
        SHA256_Update(&transcript, wire, prefix_size);
        SHA256_Final(challenge.data(), &transcript);
        SHA256_Init(&answer);
        std::unique_ptr<EVP_MD_CTX, decltype(&EVP_MD_CTX_free)> ctx(
            EVP_MD_CTX_new(), EVP_MD_CTX_free);
        if (!ctx) return -1;
        int used = 0;
        size_t pos = prefix_size;
        for (int t = 0; t < tau; ++t) {
            const int depth = 128 / tau + (t < 128 % tau);
            int hidden = 0;
            for (int j = 0; j < depth; ++j, ++used)
                hidden |= ((challenge[used / 8] >> (used % 8)) & 1) << j;
            const Byte* root = wire + 5 + t * (32 + B);
            const Byte* correction = root + 32;
            Tree tree(depth, hidden, mode == 1, wire + pos, ctx.get());
            Row total(B, 0);
            Hash actual = tree.visit(0, 0, nullptr, total);
            if (std::memcmp(root, actual.data(), 32)) return 0;
            for (int j = 0; j < depth; ++j) {
                Row& q = tree.columns[j];
                if (hidden & (1 << j))
                    for (size_t k = 0; k < B; ++k) q[k] ^= correction[k];
                SHA256_Update(&answer, q.data(), q.size());
            }
            pos += 32 * (depth + 1);
        }
        if (used != 128 || pos != size) return -1;
        SHA256_Final(output, &answer);
        return 1;
    } catch (...) {
        return -1;
    }
}
'''


def flip(data, offset, mask=1):
    changed = bytearray(data)
    changed[offset] ^= mask
    return bytes(changed)


def panel(verify, tau):
    wire, expected, depths, indices = make_fixture(tau)
    output = ctypes.create_string_buffer(32)
    prefix_size = 5 + tau * (32 + ROW_BYTES)
    bad_inputs = {
        'magic': (flip(wire, 0), PAYMENT),
        'tree_count': (flip(wire, 4, 32), PAYMENT),
        'short': (wire[:-1], PAYMENT),
        'trailing': (wire + b'\0', PAYMENT),
        'noncanonical_correction': (flip(wire, 5 + 32 + ROW_BYTES - 1, 128), PAYMENT),
        'root': (flip(wire, 5), PAYMENT),
        'correction': (flip(wire, 5 + 32), PAYMENT),
        'hidden_leaf_commitment': (flip(wire, prefix_size), PAYMENT),
        'last_sibling_seed': (flip(wire, -1), PAYMENT),
        'payment': (wire, flip(PAYMENT, 0)),
    }
    for mode in (0, 1):
        assert verify(wire, len(wire), PAYMENT, mode, output) == 1
        assert output.raw == expected
        for name, (data, statement) in bad_inputs.items():
            assert verify(data, len(data), statement, mode, output) == 0, (name, mode)
    samples = {'per_leaf': [], 'subtree': []}
    for trial in range(TRIALS):
        for mode in ((0, 1) if trial % 2 == 0 else (1, 0)):
            start = time.thread_time_ns()
            result = verify(wire, len(wire), PAYMENT, mode, output)
            elapsed = time.thread_time_ns() - start
            assert result == 1 and output.raw == expected
            samples[('per_leaf', 'subtree')[mode]].append(elapsed)
    ratios = [b / a for a, b in zip(samples['per_leaf'], samples['subtree'])]
    return {
        'tree_depths': depths, 'hidden_indices': indices,
        'wire_bytes': len(wire), 'header_bytes': 5, 'root_bytes': 32 * tau,
        'correction_bytes': ROW_BYTES * tau, 'opening_bytes': len(wire) - prefix_size,
        'wire_sha256': digest(wire).hex(), 'verifier_columns_sha256': expected.hex(),
        'expanded_row_bytes': ROW_BYTES * sum((1 << d) - 1 for d in depths),
        'control_names_rejected_by_both': list(bad_inputs), 'thread_cpu_ns': samples,
        'median_thread_cpu_ms': {k: statistics.median(v) / 1e6 for k, v in samples.items()},
        'median_paired_subtree_over_per_leaf': statistics.median(ratios),
        'subtree_faster_pairs': sum(r < 1 for r in ratios),
    }


def main():
    if not __debug__:
        raise RuntimeError('Verification requires Python assertions')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    assert os.sched_getaffinity(0) == {cpu}
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / 'verify.cpp'
        library = Path(directory) / 'verify.so'
        source.write_text(NATIVE, encoding='utf-8')
        flags = ['-std=c++11', '-O3', '-fPIC', '-shared', '-Wno-deprecated-declarations']
        subprocess.run(['g++', *flags, str(source), '-lcrypto', '-o', str(library)], check=True)
        module = ctypes.CDLL(str(library))
        verify = module.verify
        verify.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_char_p,
                           ctypes.c_int, ctypes.POINTER(ctypes.c_char)]
        verify.restype = ctypes.c_int
        panels = {str(tau): panel(verify, tau) for tau in (15, 16)}
    report = {
        'status': 'PASS', 'profile': 'SVF1', 'witness_bits': WIDTH, 'row_bytes': ROW_BYTES,
        'row_xof': 'SHAKE256', 'seed_bytes': 32, 'payment_digest_hex': PAYMENT.hex(),
        'trials_per_mode': TRIALS, 'pinned_cpu': cpu, 'machine': platform.machine(),
        'python': sys.version, 'python_ssl': ssl.OPENSSL_VERSION, 'compiler_flags': flags,
        'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
        'source_sha256': digest(Path(__file__).read_bytes()).hex(), 'panels': panels,
        'scope': 'Warm fixed fixtures. Both timers include native parsing, transcript, GGM, Merkle roots, SHAKE256 row expansion, correction application, allocation and a digest over every output column. The synthetic payment digest is supplied separately. SVF1 uses its own encoding and PRG. Its times cannot be added to Turn 1757 or substituted for another suite. Gate checks and payment authorization are outstanding.',
        'complete_payment_proof_bytes': None, 'complete_payment_proof_verify_ms': None,
    }
    encoded = (json.dumps(report, sort_keys=True, indent=2) + '\n').encode()
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as stream:
        pending = Path(stream.name)
        stream.write(encoded)
    try:
        assert json.loads(pending.read_bytes()) == report
        os.replace(pending, DATASET)
    finally:
        if pending.exists():
            pending.unlink()
    assert DATASET.read_bytes() == encoded
    print(json.dumps({'status': 'PASS', 'dataset': DATASET.relative_to(ROOT).as_posix(),
                      'sha256': digest(encoded).hex(), 'panels': panels}, sort_keys=True))


if __name__ == '__main__':
    main()
