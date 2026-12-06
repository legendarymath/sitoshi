"""Verify a relay multiproof using top leaves produced during SLH-DSA verification.

Run from any directory with Python, liboqs-python, cc and OpenSSL headers.
The payment digests, public keys and their order are external to all formats.
Only the 64-record benchmark frame is supported. No consensus or wallet changes.
"""
import ctypes
import hashlib
import itertools
import json
import os
import platform
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs

COUNT = 64
SIG = 7856
PREFIX = 7712
HEIGHT = 9
N = 16

# The native routine consumes R, FORS, six complete XMSS signatures and the
# seventh WOTS+ signature. The caller authenticates the resulting top leaf.
C_SOURCE = r'''
#include <stdint.h>
#include <string.h>
#include <openssl/sha.h>

typedef unsigned char byte;
typedef struct { SHA256_CTX seeded; } hashes;

static void be32(byte *p, uint32_t x) {
    for (int i = 3; i >= 0; --i) { p[i] = (byte)x; x >>= 8; }
}
static void address(byte a[22], unsigned layer, uint64_t tree, unsigned type,
                    uint32_t keypair, uint32_t x, uint32_t y) {
    a[0] = (byte)layer;
    for (int i = 8; i >= 1; --i) { a[i] = (byte)tree; tree >>= 8; }
    a[9] = (byte)type;
    be32(a + 10, keypair); be32(a + 14, x); be32(a + 18, y);
}
static void thash(const hashes *ctx, byte out[16], const byte addr[22],
                  const byte *input, size_t size) {
    SHA256_CTX s = ctx->seeded;
    byte digest[32];
    SHA256_Update(&s, addr, 22); SHA256_Update(&s, input, size);
    SHA256_Final(digest, &s); memcpy(out, digest, 16);
}
static void ascend(const hashes *ctx, byte node[16], const byte *siblings,
                   unsigned levels, unsigned layer, uint64_t tree,
                   unsigned type, uint32_t keypair, uint32_t index) {
    for (unsigned h = 1; h <= levels; ++h) {
        byte pair[32], a[22];
        unsigned side = index & 1;
        memcpy(pair + 16 * side, node, 16);
        memcpy(pair + 16 * (1 - side), siblings, 16);
        siblings += 16; index >>= 1;
        address(a, layer, tree, type, keypair, h, index);
        thash(ctx, node, a, pair, 32);
    }
}
static void wots_leaf(const hashes *ctx, byte node[16], const byte *sig,
                      unsigned layer, uint64_t tree, unsigned leaf) {
    unsigned digits[35], checksum = 0;
    byte endpoints[35 * 16], a[22];
    for (unsigned j = 0; j < 32; ++j) {
        digits[j] = (node[j / 2] >> ((j & 1) ? 0 : 4)) & 15;
        checksum += 15 - digits[j];
    }
    digits[32] = checksum >> 8;
    digits[33] = (checksum >> 4) & 15;
    digits[34] = checksum & 15;
    for (unsigned j = 0; j < 35; ++j) {
        byte *p = endpoints + 16 * j;
        memcpy(p, sig + 16 * j, 16);
        for (unsigned k = digits[j]; k < 15; ++k) {
            address(a, layer, tree, 0, leaf, j, k);
            thash(ctx, p, a, p, 16);
        }
    }
    address(a, layer, tree, 1, leaf, 0, 0);
    thash(ctx, node, a, endpoints, sizeof endpoints);
}
/* Fixed-size ABI: pk[32], payment[32], signature prefix[7712], out[16]. */
int top_leaf(const byte *pk, const byte *payment, const byte *sig, byte *out) {
    byte pad[64] = {0}, inner[32], mgf[68] = {0}, digest[32];
    const byte pure_context[2] = {0, 0};
    hashes ctx; SHA256_CTX s;
    memcpy(pad, pk, 16); SHA256_Init(&ctx.seeded); SHA256_Update(&ctx.seeded, pad, 64);
    SHA256_Init(&s); SHA256_Update(&s, sig, 16); SHA256_Update(&s, pk, 32);
    SHA256_Update(&s, pure_context, 2); SHA256_Update(&s, payment, 32); SHA256_Final(inner, &s);
    memcpy(mgf, sig, 16); memcpy(mgf + 16, pk, 16); memcpy(mgf + 32, inner, 32);
    SHA256(mgf, sizeof mgf, digest);
    uint64_t tree = 0;
    for (unsigned i = 21; i < 28; ++i) tree = (tree << 8) | digest[i];
    tree &= (UINT64_C(1) << 54) - 1;
    unsigned leaf = ((unsigned)digest[28] << 8 | digest[29]) & 511;
    const byte *p = sig + 16;
    byte roots[14 * 16], a[22];
    for (unsigned i = 0; i < 14; ++i) {
        uint32_t local = 0;
        for (unsigned bit = 12 * i; bit < 12 * (i + 1); ++bit)
            local = (local << 1) | ((digest[bit / 8] >> (7 - bit % 8)) & 1);
        uint32_t index = (i << 12) + local;
        byte *r = roots + 16 * i;
        address(a, 0, tree, 3, leaf, 0, index);
        thash(&ctx, r, a, p, 16); p += 16;
        ascend(&ctx, r, p, 12, 0, tree, 3, leaf, index); p += 12 * 16;
    }
    address(a, 0, tree, 4, leaf, 0, 0); thash(&ctx, out, a, roots, sizeof roots);
    for (unsigned layer = 0; layer < 7; ++layer) {
        wots_leaf(&ctx, out, p, layer, tree, leaf); p += 35 * 16;
        if (layer == 6) return (tree == 0 && p - sig == 7712) ? (int)leaf : -1;
        ascend(&ctx, out, p, 9, layer, tree, 2, 0, leaf); p += 9 * 16;
        leaf = tree & 511; tree >>= 9;
    }
    return -1;
}
'''


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def top_parent(pk, height, index, left, right):
    # SHA2 compressed TREE address at layer 6, tree 0, keypair 0.
    addr = b'\x06' + bytes(8) + b'\x02' + bytes(4)
    addr += height.to_bytes(4, 'big') + index.to_bytes(4, 'big')
    return hashlib.sha256(pk[:16] + bytes(48) + addr + left + right).digest()[:N]


def native_leaf(lib, pk, payment, prefix):
    require((len(pk), len(payment), len(prefix)) == (32, 32, PREFIX), 'native ABI length')
    out = ctypes.create_string_buffer(N)
    index = lib.top_leaf(pk, payment, prefix, out)
    require(0 <= index < 512, 'native prefix consumption')
    return index, out.raw


def levels(indices):
    active = set(indices)
    for height in range(HEIGHT):
        parents = sorted({index // 2 for index in active})
        yield height, parents
        active = set(parents)


def record(mapping, key, value):
    require(mapping.setdefault(key, value) == value, 'inconsistent shared node')


def encode(pks, sigs, positions):
    # The encoder reads the canonical signatures. Boundary order is implicit.
    paths, leaves = {}, {}
    for pk, sig, index in zip(pks, sigs, positions):
        leaves.setdefault(pk, set()).add(index)
        for h in range(HEIGHT):
            offset = PREFIX + N * h
            record(paths, (pk, h, (index >> h) ^ 1), sig[offset:offset + N])
    packet = bytearray([COUNT])
    packet.extend(b''.join(s[:PREFIX] for s in sigs))
    for pk, occupied in sorted(leaves.items()):
        active = set(occupied)
        for h, parents in levels(occupied):
            for parent in parents:
                for child in (2 * parent, 2 * parent + 1):
                    if child not in active:
                        packet.extend(paths[pk, h, child])
            active = set(parents)
    dictionary_bytes = 1 + COUNT * PREFIX + N * len(paths)
    distinct = sum(map(len, leaves.values()))
    require(dictionary_bytes - len(packet) == 2 * N * (distinct - len(leaves)), 'dictionary delta')
    return bytes(packet), dictionary_bytes, distinct


def full_check(lib, raw, pks, payments):
    require(len(raw) == 1 + COUNT * SIG and raw[0] == COUNT, 'raw frame')
    for i, (pk, payment) in enumerate(zip(pks, payments)):
        offset = 1 + i * SIG
        index, node = native_leaf(lib, pk, payment, raw[offset:offset + PREFIX])
        offset += PREFIX
        for h in range(HEIGHT):
            sibling = raw[offset:offset + N]
            offset += N
            left, right = (sibling, node) if index & 1 else (node, sibling)
            index //= 2
            node = top_parent(pk, h + 1, index, left, right)
        require(node == pk[N:], 'full signature root')


def compact_check(lib, packet, pks, payments, restore=False):
    end = 1 + COUNT * PREFIX
    require(len(pks) == len(payments) == COUNT, 'external payment count')
    require(len(packet) >= end and packet[0] == COUNT, 'prefix frame')
    groups, positions = {}, []
    for i, (pk, payment) in enumerate(zip(pks, payments)):
        offset = 1 + i * PREFIX
        index, node = native_leaf(lib, pk, payment, packet[offset:offset + PREFIX])
        record(groups.setdefault(pk, {}), index, node)
        if restore:
            positions.append(index)
    known = {}
    for pk, nodes in sorted(groups.items()):
        for h, parents in levels(nodes):
            next_nodes = {}
            for parent in parents:
                children = []
                for child in (2 * parent, 2 * parent + 1):
                    if child in nodes:
                        value = nodes[child]
                    else:
                        require(end + N <= len(packet), 'short boundary')
                        value = packet[end:end + N]
                        end += N
                    children.append(value)
                    if restore:
                        known[pk, h, child] = value
                next_nodes[parent] = top_parent(pk, h + 1, parent, *children)
            nodes = next_nodes
        require(nodes[0] == pk[N:], 'compact signature root')
    require(end == len(packet), 'trailing boundary data')
    if restore:
        return [packet[1 + i * PREFIX:1 + (i + 1) * PREFIX] + b''.join(
            known[pk, h, (index >> h) ^ 1] for h in range(HEIGHT))
            for i, (pk, index) in enumerate(zip(pks, positions))]


def stock_check(verifier, raw, pks, payments):
    require(raw[0] == COUNT and len(raw) == 1 + COUNT * SIG, 'stock frame')
    for i, (pk, payment) in enumerate(zip(pks, payments)):
        pos = 1 + i * SIG
        require(verifier.verify(payment, raw[pos:pos + SIG], pk), 'liboqs signature')


def must_reject(call):
    try:
        call()
    except ValueError:
        return
    raise AssertionError('negative control accepted')


def panel(lib, algorithm, key_count):
    payments = [hashlib.sha256(b'Sitoshi SLH fused verifier v1' + bytes([key_count, i])).digest() for i in range(COUNT)]
    pks, sigs = [None] * COUNT, [None] * COUNT
    for group in range(key_count):
        with oqs.Signature(algorithm) as signer:
            pk = signer.generate_keypair()
            for i in range(group, COUNT, key_count):
                pks[i] = pk
                sigs[i] = signer.sign(payments[i])
    require(all(len(s) == SIG for s in sigs), 'parameter set')
    positions = [native_leaf(lib, pk, m, s[:PREFIX])[0] for pk, m, s in zip(pks, payments, sigs)]
    raw = bytes([COUNT]) + b''.join(sigs)
    compact, dictionary_bytes, distinct = encode(pks, sigs, positions)
    rebuilt = compact_check(lib, compact, pks, payments, restore=True)
    require(rebuilt == sigs, 'canonical signature reconstruction')
    wrong_payments = [hashlib.sha256(payments[0]).digest(), *payments[1:]]
    corrupt_prefix = bytearray(compact)
    corrupt_prefix[1 + N] ^= 1
    corrupt_boundary = bytearray(compact)
    corrupt_boundary[-1] ^= 1
    for data, context in [(compact, wrong_payments), (bytes(corrupt_prefix), payments),
                          (bytes(corrupt_boundary), payments), (compact[:-1], payments),
                          (compact + b'\x00', payments)]:
        must_reject(lambda: compact_check(lib, data, pks, context))
    with oqs.Signature(algorithm) as verifier:
        stock_check(verifier, bytes([COUNT]) + b''.join(rebuilt), pks, payments)
        must_reject(lambda: stock_check(verifier, raw, pks, wrong_payments))
        checks = {'liboqs_full': lambda: stock_check(verifier, raw, pks, payments),
                  'reference_full': lambda: full_check(lib, raw, pks, payments),
                  'reference_compact': lambda: compact_check(lib, compact, pks, payments)}
        for check in checks.values():
            check()
        timings = {name: [] for name in checks}
        for order in itertools.permutations(checks):
            for name in order:
                start = time.thread_time_ns()
                checks[name]()
                timings[name].append(time.thread_time_ns() - start)
    if key_count == COUNT:
        require(len(compact) == len(raw), 'independent-key byte control')
    ratios = {name: statistics.median(a / b for a, b in zip(timings['reference_compact'], timings[name]))
              for name in ('liboqs_full', 'reference_full')}
    return {'keys': key_count, 'distinct_key_leaf_pairs': distinct,
            'packet_B': {'full': len(raw), 'address_dictionary': dictionary_bytes, 'compact': len(compact)},
            'thread_cpu_ns_per_64_payments': timings, 'median_paired_compact_over': ratios,
            'canonical_signatures_checked': len(rebuilt), 'compact_negative_controls': 5,
            'fixture_sha256': hashlib.sha256(b''.join(pks) + b''.join(payments) + raw).hexdigest(),
            'compact_sha256': hashlib.sha256(compact).hexdigest()}


def main():
    def normalized(name):
        return ''.join(c for c in name.lower() if c.isalnum())
    choices = [a for a in oqs.get_enabled_sig_mechanisms() if normalized(a) in
               {'slhdsapuresha2128s', 'slhdsasha2128s'}]
    require(bool(choices), 'FIPS 205 pure SHA2-128s unavailable')
    algorithm = sorted(choices)[0]
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as tmp:
        source, shared = Path(tmp) / 'leaf.c', Path(tmp) / 'leaf.so'
        source.write_text(C_SOURCE, encoding='ascii')
        subprocess.run(['cc', '-std=c99', '-O3', '-fPIC', '-shared', str(source), '-o', str(shared), '-lcrypto'], check=True)
        lib = ctypes.CDLL(str(shared))
        lib.top_leaf.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.POINTER(ctypes.c_char)]
        lib.top_leaf.restype = ctypes.c_int
        rows = [panel(lib, algorithm, n) for n in (1, 8, 64)]
    print(json.dumps({'status': 'PASS', 'algorithm': algorithm, 'liboqs': oqs.oqs_version(),
                      'cpu': cpu, 'machine': platform.machine(), 'panels': rows,
                      'scope': 'Fresh signatures. C FORS/WOTS+/lower XMSS and Python top-tree hashing. Stock liboqs is an independent verifier. Timings exclude signing, encoding and optional canonical reserialization. Relay bytes exclude externally supplied public keys, digests and ordering. Host measurements only.'}, sort_keys=True))


if __name__ == '__main__':
    main()
