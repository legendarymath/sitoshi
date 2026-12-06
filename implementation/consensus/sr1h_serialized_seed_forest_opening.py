"""Benchmark a candidate SHA-256 seed-opening component for SR-1H F36.

Public inputs are a 32-byte synthetic statement digest, tree count and 32-byte
forest commitment. The forest absorbs leaf commitments in tree and leaf order.
The first 128 challenge bits select one hidden leaf per tree, MSB first. Each
opening gives that leaf's commitment followed by 16-byte sibling seeds from
root to leaf. No indexes, padding or length fields occur on this fixed wire.
This profile defines its own domain tags. Compatibility with a complete SR-1H
transcript and the soundness of that protocol require separate verification.
"""
import ctypes
import hashlib
import json
import os
import platform
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'sr1h_serialized_seed_forest_opening.json'
FLAGS = ['-std=c++11', '-O3', '-fPIC', '-shared', '-Wno-deprecated-declarations']
PROFILES = (15, 16)
TRIALS = 12

NATIVE = r'''
#include <openssl/sha.h>
#include <openssl/crypto.h>
#include <cstddef>
#include <cstdint>
#include <cstring>

using Byte = unsigned char;

static void digest(const Byte* data, size_t n, Byte out[32]) {
    SHA256_CTX h;
    SHA256_Init(&h);
    SHA256_Update(&h, data, n);
    SHA256_Final(out, &h);
}

// Hash one addressed seed. Heap addresses start at 1 at the tree root.
static void seed_hash(Byte tag, const Byte* ctx, int trees, int tree, int node,
                      const Byte* seed, Byte out[32]) {
    Byte b[53];
    b[0] = tag;
    std::memcpy(b + 1, ctx, 32);
    b[33] = static_cast<Byte>(trees);
    b[34] = static_cast<Byte>(tree);
    b[35] = static_cast<Byte>(node >> 8);
    b[36] = static_cast<Byte>(node);
    std::memcpy(b + 37, seed, 16);
    digest(b, sizeof(b), out);
}

struct Tree {
    const Byte* ctx;
    int trees;
    int index;
    int depth;
    int hidden;
    const Byte* hidden_commit;
    const Byte* siblings;
    SHA256_CTX* forest;

    void disclosed(int node, int remaining, const Byte* seed) const {
        Byte out[32];
        seed_hash(remaining ? 1 : 2, ctx, trees, index, node, seed, out);
        if (remaining == 0) {
            SHA256_Update(forest, out, 32);
            return;
        }
        disclosed(2 * node, remaining - 1, out);
        disclosed(2 * node + 1, remaining - 1, out + 16);
    }

    void opening(int node, int level) const {
        if (level == depth) {
            SHA256_Update(forest, hidden_commit, 32);
            return;
        }
        const int below = depth - level - 1;
        const Byte* sibling = siblings + 16 * level;
        if ((hidden >> below) & 1) {
            disclosed(2 * node, below, sibling);
            opening(2 * node + 1, level + 1);
        } else {
            opening(2 * node, level + 1);
            disclosed(2 * node + 1, below, sibling);
        }
    }
};

extern "C" int verify_opening(const Byte* ctx, size_t ctx_len, int trees,
                              const Byte* root, size_t root_len,
                              const Byte* wire, size_t n) {
    if (!ctx || !root || !wire || ctx_len != 32 || root_len != 32) return 0;
    if (trees != 15 && trees != 16) return 0;
    if (n != static_cast<size_t>(32 * trees + 16 * 128)) return 0;
    Byte header[66], challenge[32], computed[32];
    header[0] = 4;
    std::memcpy(header + 1, ctx, 32);
    header[33] = static_cast<Byte>(trees);
    std::memcpy(header + 34, root, 32);
    digest(header, sizeof(header), challenge);
    header[0] = 3;
    SHA256_CTX forest;
    SHA256_Init(&forest);
    SHA256_Update(&forest, header, 34);
    int cursor = 0;
    size_t offset = 0;
    for (int i = 0; i < trees; ++i) {
        const int depth = 128 / trees + (i < 128 % trees);
        int hidden = 0;
        for (int j = 0; j < depth; ++j, ++cursor)
            hidden = 2 * hidden + ((challenge[cursor / 8] >> (7 - cursor % 8)) & 1);
        Tree t{ctx, trees, i, depth, hidden, wire + offset, wire + offset + 32, &forest};
        t.opening(1, 0);
        offset += 32 + 16 * depth;
    }
    SHA256_Final(computed, &forest);
    return cursor == 128 && offset == n && CRYPTO_memcmp(computed, root, 32) == 0;
}
'''


def sha(data):
    return hashlib.sha256(data).digest()


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def depths(trees):
    base, extra = divmod(128, trees)
    return [base + (i < extra) for i in range(trees)]


def fixture(trees, trial):
    # Generate the complete trees breadth first, independently of native DFS.
    run = trial.to_bytes(4, 'big')
    ctx = sha(b'SR1H synthetic statement v1' + run)
    header = ctx + bytes([trees])
    forest = hashlib.sha256(b'\x03' + header)
    saved = []
    for index, depth in enumerate(depths(trees)):
        prefix = header + bytes([index])
        nodes = [b'', sha(b'SR1H public fixture seed v1' + run + prefix)[:16]]
        width = 1 << depth
        for node in range(1, width):
            pair = sha(b'\x01' + prefix + node.to_bytes(2, 'big') + nodes[node])
            nodes.extend((pair[:16], pair[16:]))
        leaves = [sha(b'\x02' + prefix + pos.to_bytes(2, 'big') + nodes[pos])
                  for pos in range(width, 2 * width)]
        forest.update(b''.join(leaves))
        saved.append((nodes, leaves, depth))
    root = forest.digest()
    selection = int.from_bytes(sha(b'\x04' + header + root)[:16], 'big')
    remaining = 128
    wire = bytearray()
    fields = []
    for nodes, leaves, depth in saved:
        remaining -= depth
        hidden = (selection >> remaining) % len(leaves)
        fields.append(len(wire))
        wire.extend(leaves[hidden])
        path = []
        pos = len(leaves) + hidden
        while pos > 1:
            path.append(nodes[pos ^ 1])
            pos //= 2
        for sibling in reversed(path):
            fields.append(len(wire))
            wire.extend(sibling)
    require(remaining == 0 and len(fields) == trees + 128, 'fixture shape')
    return ctx, root, bytes(wire), fields


def flipped(value, pos):
    copy = bytearray(value)
    copy[pos] ^= 1
    return bytes(copy)


def save(data):
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATA.parent, delete=False,
                                     encoding='utf-8') as tmp:
        name = tmp.name
        try:
            json.dump(data, tmp, indent=2, allow_nan=False)
            tmp.write('\n')
            tmp.flush()
            os.fsync(tmp.fileno())
        except BaseException:
            tmp.close()
            os.unlink(name)
            raise
    try:
        os.replace(name, DATA)
    finally:
        if os.path.exists(name):
            os.unlink(name)


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
    with tempfile.TemporaryDirectory() as folder:
        src = Path(folder) / 'opening.cpp'
        lib = Path(folder) / 'opening.so'
        src.write_text(NATIVE, encoding='utf-8')
        subprocess.run(['g++', *FLAGS, str(src), '-lcrypto', '-o', str(lib)], check=True)
        binary = ctypes.CDLL(str(lib))
        verify = binary.verify_opening
        ptr, size = ctypes.c_char_p, ctypes.c_size_t
        verify.argtypes = [ptr, size, ctypes.c_int, ptr, size, ptr, size]
        verify.restype = ctypes.c_int

        def check(trees, ctx, root, wire):
            return verify(ctx, len(ctx), trees, root, len(root), wire, len(wire))

        panels = {}
        for trees in PROFILES:
            ctx, root, wire, fields = fixture(trees, 0)
            require(check(trees, ctx, root, wire) == 1, 'reference opening rejected')
            for start in fields:
                require(check(trees, ctx, root, flipped(wire, start)) == 0,
                        f'changed opening field accepted at {start}')
            controls = [(trees, flipped(ctx, 3), root, wire),
                        (trees, ctx, flipped(root, 11), wire),
                        (trees, ctx, root, wire[:-1]), (trees, ctx, root, wire + b'\x00'),
                        (trees, ctx[:-1], root, wire), (trees, ctx, root[:-1], wire),
                        (14, ctx, root, wire), (31 - trees, ctx, root, wire)]
            for args in controls:
                require(check(*args) == 0, 'changed public input or framing accepted')
            panels[trees] = {'tree_depths': depths(trees), 'opening_bytes': len(wire),
                             'detached_commitment_bytes': len(root),
                             'disclosed_leaves': sum(1 << d for d in depths(trees)) - trees,
                             'changed_fields_rejected': len(fields),
                             'other_controls_rejected': len(controls), 'samples': []}

        for trial in range(1, TRIALS + 1):
            order = PROFILES if trial % 2 else PROFILES[::-1]
            inputs = {t: fixture(t, trial)[:3] for t in PROFILES}
            for position, trees in enumerate(order):
                ctx, root, wire = inputs[trees]
                before = time.thread_time_ns()
                accepted = check(trees, ctx, root, wire)
                elapsed = time.thread_time_ns() - before
                require(accepted == 1 and elapsed > 0, 'timed verification failed')
                panels[trees]['samples'].append({'fixture': trial, 'order': position + 1,
                    'thread_cpu_ns': elapsed, 'statement_hex': ctx.hex(),
                    'commitment_hex': root.hex(), 'opening_sha256': sha(wire).hex()})

    for panel in panels.values():
        times = [s['thread_cpu_ns'] for s in panel['samples']]
        panel['median_thread_cpu_ms'] = statistics.median(times) / 1e6
        panel['max_observed_thread_cpu_ms'] = max(times) / 1e6
    ratio = statistics.median(b['thread_cpu_ns'] / a['thread_cpu_ns'] for a, b in
                              zip(panels[15]['samples'], panels[16]['samples']))
    model = next((s.partition(':')[2].strip() for s in Path('/proc/cpuinfo').read_text().splitlines()
                  if s.startswith('model name')), platform.machine())
    # Obtain the version of the linked crypto library through the loaded object.
    version = binary.OpenSSL_version
    version.argtypes = [ctypes.c_int]
    version.restype = ctypes.c_char_p
    data = {'status': 'PASS', 'profile': 'sr1h-sha256-seed-forest-v1', 'cpu': model,
            'pinned_logical_cpu': cpu, 'kernel': platform.release(), 'compiler_flags': FLAGS,
            'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
            'libcrypto': version(0).decode(), 'source_sha256': sha(Path(__file__).read_bytes()).hex(),
            'panels': panels, 'median_paired_cpu_ratio_16_over_15': ratio,
            'serialized_payment_proof_bytes': None,
            'scope': 'Warm native verification from detached commitment, synthetic statement digest and serialized opening. Includes challenge hashing, seed descent, leaf hashing, ordered forest hashing, commitment comparison and Python call overhead. Wide VOLE share expansion, correlation checks, circuit checks and Bitcoin payment parsing are outside the measurement. Combining this timing with another component requires checking for overlap in seed expansion and commitment work. This fixture supplies no protocol security estimate or F36 verdict.'}
    save(data)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATA.relative_to(ROOT)),
                      'sha256': sha(DATA.read_bytes()).hex(), 'profiles': {
                          t: {k: v for k, v in p.items() if k != 'samples'}
                          for t, p in panels.items()}, 'paired_ratio_16_over_15': ratio}))


if __name__ == '__main__':
    main()
