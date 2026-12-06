"""Compare two physical Merkle orders for the same public SR-1 opening requests.

There are 2^15 trace rows and a blowup of 64. In natural exponent order,
advancing the trace argument one step adds 64 on the evaluation domain.
Each leaf opens an antipodal pair. Rotating the six residue bits to the top
makes the successor the next physical leaf within a residue class. FRI
indices, challenge sampling and logical row values stay the same.

This is a public commitment benchmark. Whether the eventual AIR verifier
requires these successor openings is a separate protocol choice.
"""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import statistics
import struct
import subprocess
import tempfile
import time

import numpy as np

TRACE = 1 << 15
STRIDE = 64
DOMAIN = TRACE * STRIDE
PAIRS = DOMAIN // 2
OWNERS = 12
LOCAL = 3
QUERIES = 81
PANELS = 16
CAP_BYTES = 4 * 1024 * 1024
MAGIC = b'SR1M'
U32 = struct.Struct('<I')
NATIVE = r'''
#include <openssl/sha.h>
#include <stddef.h>
#include <stdint.h>
void hash_records(uint8_t tag, const uint8_t *src, size_t n, size_t width,
                  uint8_t *dst) {
    #pragma omp parallel for schedule(static) num_threads(8) if(n >= 4096)
    for (size_t i = 0; i < n; ++i) {
        SHA256_CTX ctx;
        SHA256_Init(&ctx);
        SHA256_Update(&ctx, &tag, 1);
        SHA256_Update(&ctx, src + width*i, width);
        SHA256_Final(dst + 32*i, &ctx);
    }
}
'''


def require(ok, message):
    if not ok:
        raise ValueError(message)


def native_hasher(directory):
    source = directory / 'rows.c'
    library = directory / 'rows.so'
    source.write_text(NATIVE)
    subprocess.run(['cc', '-O3', '-fPIC', '-shared', '-fopenmp', '-Wno-deprecated-declarations', str(source), '-lcrypto', '-o', str(library)], check=True)
    fn = ctypes.CDLL(str(library)).hash_records
    fn.argtypes = [ctypes.c_uint8, ctypes.c_void_p, ctypes.c_size_t, ctypes.c_size_t, ctypes.c_void_p]
    fn.restype = None

    def digest(tag, rows):
        rows = np.ascontiguousarray(rows)
        require(rows.ndim == 2 and rows.dtype == np.uint8, 'native input shape')
        out = np.empty((len(rows), 32), dtype=np.uint8)
        fn(tag, rows.ctypes.data, len(rows), rows.shape[1], out.ctypes.data)
        return out
    return digest


def make_wallets(digest):
    indices = np.arange(PAIRS, dtype='<u4').view(np.uint8).reshape(-1, 4)
    wallets = []
    for owner in range(OWNERS):
        rng = np.random.Generator(np.random.PCG64(731001 + owner))
        # Two public eight-byte rows and a public sixteen-byte fixture salt.
        payload = rng.integers(0, 256, (PAIRS, 32), dtype=np.uint8)
        records = np.empty((PAIRS, 37), dtype=np.uint8)
        records[:, 0] = owner
        records[:, 1:5] = indices
        records[:, 5:] = payload
        wallets.append((payload, digest(0, records)))
    return wallets


def build(order, wallets, digest):
    forest = []
    caps = []
    for _, leaves in wallets:
        if order == 1:
            leaves = leaves.reshape(-1, STRIDE, 32).transpose(1, 0, 2).reshape(PAIRS, 32)
        levels = []
        for _ in range(LOCAL):
            levels.append(leaves)
            leaves = digest(1, leaves.reshape(-1, 64))
        forest.append(levels)
        caps.append(leaves)
    uploads = [memoryview(cap).nbytes for cap in caps]
    require(uploads == [CAP_BYTES] * OWNERS, 'wallet upload cap')
    packed = np.stack(caps, axis=1).reshape(len(caps[0]), 32 * OWNERS)
    top = [digest(2, packed)]
    while len(top[-1]) > 1:
        top.append(digest(3, top[-1].reshape(-1, 64)))
    return forest, top, top[-1][0].tobytes(), uploads


def challenge(seed):
    selected = set()
    counter = 0
    while len(selected) < QUERIES:
        block = hashlib.sha256(b'SR1-layout-query' + seed + U32.pack(counter)).digest()
        for word in struct.unpack('<8I', block):
            selected.add(word % PAIRS)
            if len(selected) == QUERIES:
                break
        counter += 1
    return sorted(selected)


def emit_path(wire, levels, active):
    for level in levels:
        siblings = sorted({p ^ 1 for p in active} - active)
        if siblings:
            wire.extend(level[siblings].tobytes())
        active = {p >> 1 for p in active}
    return active


def serialize(order, bank, wallets, queries, successor):
    forest, top, root, _ = bank
    logical = set(queries)
    if successor:
        logical.update((q + STRIDE) % PAIRS for q in queries)
    def physical(i):
        if order:
            quotient, residue = divmod(i, STRIDE)
            return residue * (PAIRS // STRIDE) + quotient
        return i
    ordered = sorted(logical, key=physical)
    positions = {physical(i) for i in ordered}
    wire = bytearray(MAGIC + bytes([order, int(successor)]) + root)
    cap_positions = {i >> LOCAL for i in positions}
    for (payload, _), levels in zip(wallets, forest):
        wire.extend(payload[ordered].tobytes())
        require(emit_path(wire, levels, positions) == cap_positions, 'local traversal')
    require(emit_path(wire, top[:-1], cap_positions) == {0}, 'top traversal')
    return bytes(wire), len(ordered)


def verify(wire, root, order, queries, successor):
    # Independent byte reader and parent reconstruction using hashlib only.
    require(wire[:6] == MAGIC + bytes([order, int(successor)]) and wire[6:38] == root, 'opening header')
    require(len(queries) == QUERIES and len(set(queries)) == QUERIES and all(0 <= q < PAIRS for q in queries), 'challenge set')
    cursor = 38
    def take(n):
        nonlocal cursor
        value = wire[cursor:cursor+n]
        require(len(value) == n, 'truncated opening')
        cursor += n
        return value
    def h(tag, data):
        return hashlib.sha256(bytes([tag]) + data).digest()
    def climb(nodes, tag):
        parents = {}
        for p in sorted({i // 2 for i in nodes}):
            a, b = 2*p, 2*p+1
            left = nodes[a] if a in nodes else take(32)
            right = nodes[b] if b in nodes else take(32)
            parents[p] = h(tag, left + right)
        return parents
    required = set()
    for q in queries:
        for t in (q, q + PAIRS):
            required.add(t % PAIRS)
            if successor:
                required.add(((t + STRIDE) % DOMAIN) % PAIRS)
    positions = {}
    for i in required:
        p = i if order == 0 else ((i & 63) << 14) | (i >> 6)
        positions[p] = i
    require(len(positions) == len(required), 'index collision')
    group_hashes = {}
    for owner in range(OWNERS):
        nodes = {}
        for p in sorted(positions):
            preimage = bytes([owner]) + U32.pack(positions[p]) + take(32)
            nodes[p] = h(0, preimage)
        for _ in range(LOCAL):
            nodes = climb(nodes, 1)
        for p, value in nodes.items():
            group_hashes.setdefault(p, bytearray()).extend(value)
    nodes = {p: h(2, data) for p, data in group_hashes.items()}
    for _ in range((PAIRS >> LOCAL).bit_length() - 1):
        nodes = climb(nodes, 3)
    require(nodes == {0: root} and cursor == len(wire), 'root or trailing bytes')


def controls(wire, root, order, queries, successor):
    def flip(position):
        buf = bytearray(wire)
        buf[position] ^= 1
        return bytes(buf)
    other_queries = list(queries)
    other_queries[0] = next(i for i in range(PAIRS) if i not in queries and (i - STRIDE) % PAIRS not in queries)
    cases = [(flip(6), root, order, queries), (flip(38), root, order, queries), (flip(-1), root, order, queries), (wire[:-1], root, order, queries), (wire+b'\x00', root, order, queries), (wire, bytes(32), order, queries), (wire, root, order, other_queries), (flip(4), root, 1-order, queries)]
    for candidate, expected, layout, q in cases:
        try:
            verify(candidate, expected, layout, q, successor)
        except ValueError:
            continue
        raise AssertionError('control accepted')
    return len(cases)


def run(directory):
    digest = native_hasher(directory)
    wallets = make_wallets(digest)
    banks = [build(order, wallets, digest) for order in (0, 1)]
    roots = [bank[2] for bank in banks]
    require(roots[0] != roots[1], 'identical roots')
    # Bind matched sampling to both completed commitments. This comparison
    # transcript is local to the experiment and defines no SR-1 challenge.
    seed = hashlib.sha256(b'SR1-layout-panel-v1' + b''.join(roots)).digest()
    cpus = os.sched_getaffinity(0)
    core = min(cpus)
    os.sched_setaffinity(0, {core})
    try:
        # Explicit wrap and overlapping-successor checks outside timing panels.
        boundary = sorted(set(range(QUERIES-4)) | {PAIRS-65, PAIRS-64, PAIRS-2, PAIRS-1})
        rejected = 0
        for order, bank in enumerate(banks):
            for successor in (False, True):
                wire, _ = serialize(order, bank, wallets, boundary, successor)
                verify(wire, roots[order], order, boundary, successor)
                rejected += controls(wire, roots[order], order, boundary, successor)
        rows = []
        for k in range(PANELS):
            queries = challenge(seed + U32.pack(k))
            for successor in (False, True):
                row = {'panel': k, 'successor': successor}
                counts = []
                for order in (k % 2, 1 - k % 2):
                    wire, count = serialize(order, banks[order], wallets, queries, successor)
                    counts.append(count)
                    verify(wire, roots[order], order, queries, successor)
                    samples = []
                    for _ in range(3):
                        start = time.thread_time_ns()
                        verify(wire, roots[order], order, queries, successor)
                        samples.append(time.thread_time_ns()-start)
                    name = ('natural', 'residue_first')[order]
                    row[name] = {'opening_B': len(wire), 'authentication_B': len(wire)-38-count*32*OWNERS, 'verify_thread_ns': samples, 'median_verify_ms': statistics.median(samples)/1e6, 'wire_sha256': hashlib.sha256(wire).hexdigest()}
                require(counts[0] == counts[1], 'unmatched opening sets')
                row['opened_pairs_per_wallet'] = counts[0]
                row['saved_B'] = row['natural']['opening_B'] - row['residue_first']['opening_B']
                rows.append(row)
    finally:
        os.sched_setaffinity(0, cpus)
    summary = {}
    for flag, label in ((False, 'pair_only'), (True, 'pair_and_successor')):
        cells = [r for r in rows if r['successor'] == flag]
        savings = [r['saved_B'] for r in cells]
        summary[label] = {'median_saved_B': statistics.median(savings), 'range_saved_B': [min(savings), max(savings)], 'residue_first_smaller_panels': sum(v > 0 for v in savings), 'median_opening_B': {name: statistics.median(r[name]['opening_B'] for r in cells) for name in ('natural','residue_first')}}
    print(json.dumps({'status':'PASS','domain_rows':DOMAIN,'owners':OWNERS,'queries':QUERIES,'root_upload_B_per_wallet':[bank[3][0] for bank in banks],'roots_hex':[r.hex() for r in roots],'core':core,'rejected_controls':rejected,'summary':summary,'panels':rows,'scope':'Synthetic public rows. Wire includes header, root, all pair payloads, salts and sibling digests. Upload counts initial raw wallet roots. Timing covers warm Python verification. AIR, FRI folding, privacy, networking and retry safety are outside this measurement.'}))


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as directory:
        run(Path(directory))
