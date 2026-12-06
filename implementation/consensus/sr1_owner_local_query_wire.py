"""Measure the Merkle wire for shared and owner-local recovery queries.

All rows and salts are public fixtures. Each leaf carries two eight-byte rows
and one 32-byte salt. Eight leaves make a wallet cut. Above the cuts, group
size g orders the roots by (owner // g, cut index, owner % g). Odd nodes are
promoted. The verifier receives its query positions and trusted root separately.
The wire includes a format identifier, layout byte, root, payloads and paths.
This experiment implements neither DEEP/FRI nor the private recovery relation.
"""
import ctypes
import hashlib
import json
import os
import platform
import ssl
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from pathlib import Path

import numpy as np

OWNERS = 12
PAIRS = 1 << 20
CUT_SIZE = 8
CUTS = PAIRS // CUT_SIZE
QUERIES = 81
GROUPS = (1, 4, 12)
MAGIC = b'SQW1'
HERE = Path(__file__).resolve()
DATASET = HERE.parents[2] / 'benchmarks' / 'sr1_owner_local_query_wire.json'

C_SOURCE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <openssl/sha.h>

static void digest(const uint8_t *data, size_t n, uint8_t *out) {
    SHA256_CTX ctx;
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, data, n);
    SHA256_Final(out, &ctx);
}
static void le32(uint8_t *p, uint32_t v) {
    for (unsigned j = 0; j < 4; ++j) p[j] = (uint8_t)(v >> (8*j));
}
static void parent(uint8_t tag, const uint8_t *left, const uint8_t *right, uint8_t *out) {
    uint8_t buf[65];
    buf[0] = tag;
    memcpy(buf + 1, left, 32);
    memcpy(buf + 33, right, 32);
    digest(buf, sizeof(buf), out);
}
void wallet_cuts(uint32_t owner, uint32_t count, uint32_t pairs, uint8_t *out) {
    for (uint32_t cut = 0; cut < count; ++cut) {
        uint8_t nodes[8][32];
        for (uint32_t j = 0; j < 8; ++j) {
            uint32_t pos = cut*8 + j;
            uint8_t leaf[49] = {0}, salt_input[9] = {3};
            le32(leaf + 1, pos); le32(leaf + 5, owner);
            le32(leaf + 9, pairs + pos); le32(leaf + 13, owner);
            memcpy(salt_input + 1, leaf + 1, 8);
            digest(salt_input, sizeof(salt_input), leaf + 17);
            digest(leaf, sizeof(leaf), nodes[j]);
        }
        for (unsigned width = 8; width > 1; width /= 2)
            for (unsigned i = 0; i < width/2; ++i)
                parent(1, nodes[2*i], nodes[2*i+1], nodes[i]);
        memcpy(out + (size_t)32*cut, nodes[0], 32);
    }
}
void upper_level(uint32_t n, const uint8_t *in, uint8_t *out) {
    for (uint32_t i = 0; i < n/2; ++i)
        parent(2, in + (size_t)64*i, in + (size_t)64*i + 32, out + (size_t)32*i);
    if (n & 1) memcpy(out + (size_t)32*(n/2), in + (size_t)32*(n-1), 32);
}
'''


def h(data):
    return hashlib.sha256(data).digest()


def fixture(owner, pos):
    rows = struct.pack('<IIII', pos, owner, PAIRS + pos, owner)
    return rows + h(b'\x03' + rows[:8])


def cut_index(owner, cut, group):
    return (owner // group * CUTS + cut) * group + owner % group


def bind_root(group, node):
    return h(MAGIC + struct.pack('<BIII', group, OWNERS, PAIRS, CUT_SIZE) + node)


def build_native(tmp):
    source = tmp / 'tree.c'
    so = tmp / 'tree.so'
    source.write_text(C_SOURCE, encoding='ascii')
    subprocess.run(['cc', '-std=c99', '-O3', '-fPIC', '-shared', '-Wno-deprecated-declarations', str(source), '-lcrypto', '-o', str(so)], check=True)
    lib = ctypes.CDLL(str(so))
    u32, ptr = ctypes.c_uint32, ctypes.c_void_p
    lib.wallet_cuts.argtypes = [u32, u32, u32, ptr]
    lib.upper_level.argtypes = [u32, ptr, ptr]
    lib.wallet_cuts.restype = lib.upper_level.restype = None
    cuts = np.empty((OWNERS, CUTS, 32), dtype=np.uint8)
    for owner in range(OWNERS):
        lib.wallet_cuts(owner, CUTS, PAIRS, cuts[owner].ctypes.data)
    all_levels = {}
    for group in GROUPS:
        ordered = cuts.reshape(OWNERS // group, group, CUTS, 32).transpose(0, 2, 1, 3)
        level = np.ascontiguousarray(ordered).reshape(-1, 32)
        levels = [level]
        while len(level) > 1:
            nxt = np.empty(((len(level) + 1) // 2, 32), dtype=np.uint8)
            lib.upper_level(len(level), level.ctypes.data, nxt.ctypes.data)
            levels.append(nxt)
            level = nxt
        all_levels[group] = levels
    return cuts, all_levels


def query_set(panel, shared_count, owner_roots):
    context = MAGIC + struct.pack('<I', panel)

    def extend(seed, selected, size):
        counter = 0
        while len(selected) < size:
            word = h(seed + struct.pack('<I', counter))[:4]
            selected.add(int.from_bytes(word, 'little') % PAIRS)
            counter += 1

    common = set()
    extend(h(b'common' + context + b''.join(owner_roots)), common, shared_count)
    keys = []
    for owner, root in enumerate(owner_roots):
        positions = common.copy()
        extend(h(b'owner' + context + bytes([owner]) + root), positions, QUERIES)
        keys.extend((owner, pos) for pos in sorted(positions))
    return keys


def local_tree(owner, cut):
    layer = [h(b'\x00' + fixture(owner, cut * CUT_SIZE + j)) for j in range(CUT_SIZE)]
    levels = [layer]
    while len(layer) > 1:
        layer = [h(b'\x01' + layer[i] + layer[i+1]) for i in range(0, len(layer), 2)]
        levels.append(layer)
    return levels


def fold(known, width, tag, sibling):
    depth = 0
    while width > 1:
        parents = {}
        for parent in sorted({idx // 2 for idx in known}):
            left = 2 * parent
            right = left + 1
            a = known[left] if left in known else sibling(depth, left)
            if right == width:
                parents[parent] = a
            else:
                b = known[right] if right in known else sibling(depth, right)
                parents[parent] = h(tag + a + b)
        known = parents
        width = (width + 1) // 2
        depth += 1
    return known[0]


def reconstruct(group, keys, read_payload, low_sibling, upper_sibling):
    by_cut = defaultdict(dict)
    for owner, pos in keys:
        cut, slot = divmod(pos, CUT_SIZE)
        by_cut[owner, cut][slot] = h(b'\x00' + read_payload(owner, pos))
    upper = {}
    for (owner, cut), leaves in sorted(by_cut.items()):
        def sibling(level, idx):
            return low_sibling(owner, cut, level, idx)
        upper[cut_index(owner, cut, group)] = fold(leaves, CUT_SIZE, b'\x01', sibling)
    node = fold(upper, OWNERS * CUTS, b'\x02', upper_sibling)
    return bind_root(group, node)


def encode(group, keys, root, levels):
    rows, low, upper = bytearray(), bytearray(), bytearray()
    trees = {}

    def payload(owner, pos):
        value = fixture(owner, pos)
        rows.extend(value)
        return value

    def wallet_path(owner, cut, depth, idx):
        key = owner, cut
        if key not in trees:
            trees[key] = local_tree(owner, cut)
        value = trees[key][depth][idx]
        low.extend(value)
        return value

    def upper_path(depth, idx):
        value = levels[depth][idx].tobytes()
        upper.extend(value)
        return value

    if reconstruct(group, keys, payload, wallet_path, upper_path) != root:
        raise ValueError('Python opening differs from native commitment')
    header = MAGIC + bytes([group]) + root
    wire = b''.join((header, rows, low, upper))
    sizes = dict(header_B=len(header), pair_rows_B=len(keys)*16, salts_B=len(keys)*32,
                 wallet_paths_B=len(low), upper_paths_B=len(upper))
    if sum(sizes.values()) != len(wire):
        raise ValueError('wire accounting mismatch')
    return wire, sizes


def verify(group, keys, root, wire):
    offset = 0

    def take(n):
        nonlocal offset
        end = offset + n
        if end > len(wire):
            raise ValueError('short opening')
        value = wire[offset:end]
        offset = end
        return value

    try:
        if take(5) != MAGIC + bytes([group]) or take(32) != root:
            return False
        actual = reconstruct(group, keys, lambda *_: take(48), lambda *_: take(32), lambda *_: take(32))
        return offset == len(wire) and actual == root
    except ValueError:
        return False


def flipped(data, idx):
    changed = bytearray(data)
    changed[idx] ^= 1
    return bytes(changed)


def run():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as tmp:
        cuts, levels = build_native(Path(tmp))
    roots = {g: bind_root(g, levels[g][-1][0].tobytes()) for g in GROUPS}
    owner_layer = levels[1][CUTS.bit_length() - 1]
    assert len(owner_layer) == OWNERS and len(set(roots.values())) == len(GROUPS)
    owner_roots = [x.tobytes() for x in owner_layer]
    for g in GROUPS:
        for o in range(OWNERS):
            for c in (0, 17, CUTS-1):
                assert levels[g][0][cut_index(o, c, g)].tobytes() == local_tree(o, c)[-1][0]

    cases = []
    for shared in (0, 20, 40, 60, QUERIES):
        for panel in range(5):
            keys = query_set(panel, shared, owner_roots)
            assert len(set(keys)) == len(keys) == OWNERS * QUERIES
            positions = [set(p for who, p in keys if who == o) for o in range(OWNERS)]
            common_count = len(set.intersection(*positions))
            assert common_count >= shared
            query_hash = h(b''.join(struct.pack('<II', o, p) for o, p in keys)).hex()
            case = dict(panel=panel, forced_shared=shared, observed_shared=common_count,
                        distinct_positions=len(set.union(*positions)), query_sha256=query_hash, layouts=[])
            prepared = {}
            for g in GROUPS:
                wire, sizes = encode(g, keys, roots[g], levels[g])
                assert verify(g, keys, roots[g], wire)
                low_start = sizes['header_B'] + sizes['pair_rows_B'] + sizes['salts_B']
                assert sizes['wallet_paths_B'] and sizes['upper_paths_B']
                controls = (flipped(wire, 37), flipped(wire, 53), flipped(wire, low_start),
                            flipped(wire, len(wire)-1), wire[:-1], wire+b'\x00')
                assert all(not verify(g, keys, roots[g], bad) for bad in controls)
                assert not verify(g, keys, flipped(roots[g], 0), wire)
                other_keys = query_set(panel + 100, shared, owner_roots)
                assert not verify(g, other_keys, roots[g], wire)
                prepared[g] = (wire, sizes, [])
            for rep in range(6):
                order = (panel + rep) % len(GROUPS)
                for g in GROUPS[order:] + GROUPS[:order]:
                    wire, _, samples = prepared[g]
                    start = time.thread_time_ns()
                    accepted = verify(g, keys, roots[g], wire)
                    elapsed = time.thread_time_ns() - start
                    assert accepted
                    samples.append(elapsed)
            for g in GROUPS:
                wire, sizes, samples = prepared[g]
                case['layouts'].append(dict(owners_per_group=g, opening_B=len(wire), **sizes,
                    wire_sha256=h(wire).hex(), verify_thread_ns=samples,
                    median_verify_ms=statistics.median(samples)/1e6))
            assert len({r['wallet_paths_B'] for r in case['layouts']}) == 1
            cases.append(case)

    summary = []
    for shared in (0, 20, 40, 60, QUERIES):
        matched = [case for case in cases if case['forced_shared'] == shared]
        medians = {g: statistics.median(next(r['opening_B'] for r in c['layouts']
                   if r['owners_per_group'] == g) for c in matched) for g in GROUPS}
        summary.append(dict(forced_shared=shared, median_opening_B=medians,
                            smallest_groups=[g for g in GROUPS if medians[g] == min(medians.values())]))
    result = dict(status='PASS', source_sha256=h(HERE.read_bytes()).hex(), cpu_affinity=cpu,
        machine=platform.machine(), python=sys.version, openssl=ssl.OPENSSL_VERSION,
        compiler=subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
        owners=OWNERS, pairs_per_owner=PAIRS, queries_per_owner=QUERIES, pairs_per_cut=CUT_SIZE,
        raw_cut_upload_B_per_wallet=cuts[0].nbytes, raw_cut_upload_B_total=cuts.nbytes,
        owner_major_root_only_B_total=len(b''.join(owner_roots)), roots={g:r.hex() for g,r in roots.items()},
        cases=cases, summary=summary,
        scope='Public synthetic pair openings. Positions and trusted root supplied out of band. Timings cover warm Python wire verification. All builders use raw cut roots. Group 1 also permits wallets to submit just their complete root. Query schedules are fixtures. AIR, FRI soundness, privacy under restore, transport overhead and complete recovery size are unmeasured.')
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, encoding='utf-8', delete=False) as f:
        json.dump(result, f, indent=2, allow_nan=False)
        f.write('\n')
        path = f.name
    os.replace(path, DATASET)
    print(json.dumps(dict(status='PASS', dataset='benchmarks/' + DATASET.name, summary=summary)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('verification requires Python assertions enabled')
    run()
