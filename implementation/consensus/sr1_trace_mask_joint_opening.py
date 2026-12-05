"""Benchmark the trace and extension-mask opening section of SIT-BIP-0501 R7.9.

The caller supplies the commitments and query groups. Each group opens the four
points x, ix, -x, -ix in that order. The joint tree changes the commitment API.
The experiment stops before composition, FRI, grinding and seed authentication.
"""

import hashlib
import json
import os
import platform
import statistics
import struct
import sys
import tempfile
import time
from functools import lru_cache
from pathlib import Path

import numpy as np


P = 2013265921
GENERATOR = 31
TRACE_N = 1 << 15
DOMAIN_N = 1 << 19
GROUPS = DOMAIN_N // 4
TRACE_MASK_N = 8192
DEGREE_BOUND = 49152
EXT = 10
QUERIES = 121
TRACE_BYTES = 4 * 4
MASK_BYTES = 4 * EXT * 4
ROW_BYTES = TRACE_BYTES + MASK_BYTES
LAYOUTS = {'separate': ('trace', 'mask'), 'joint': ('pair',)}
PREFIX = b'Sitoshi/SR1/opening-bench/v1/'
TAGS = {kind: PREFIX + kind.encode() for kind in ('trace', 'mask', 'pair')}
DATASET = Path(__file__).resolve().parents[2] / 'benchmarks/sr1_trace_mask_joint_opening.json'


def check(ok, message):
    if not ok:
        raise ValueError(message)


@lru_cache(maxsize=None)
def powers(base, count):
    result = np.empty(count, dtype=np.int64)
    value = 1
    for j in range(count):
        result[j] = value
        value = value * base % P
    return result


@lru_cache(maxsize=None)
def bit_reverse(n):
    indices = np.arange(n, dtype=np.int64)
    result = np.zeros_like(indices)
    for bit in range(n.bit_length() - 1):
        result = (result << 1) | ((indices >> bit) & 1)
    return result


def transform(values, inverse=False):
    n = len(values)
    check(n > 0 and n & (n - 1) == 0 and (P - 1) % n == 0, 'transform size')
    out = values[bit_reverse(n)].copy()
    width = 2
    while width <= n:
        half = width // 2
        step = pow(GENERATOR, (P - 1) // width, P)
        if inverse:
            step = pow(step, -1, P)
        blocks = out.reshape(-1, width)
        left = blocks[:, :half].copy()
        right = blocks[:, half:] * powers(step, half) % P
        blocks[:, :half] = (left + right) % P
        blocks[:, half:] = (left - right) % P
        width *= 2
    if inverse:
        out = out * pow(n, -1, P) % P
    return out


def evaluate_coset(coefficients):
    padded = np.zeros(DOMAIN_N, dtype=np.int64)
    n = len(coefficients)
    padded[:n] = coefficients * powers(GENERATOR, n) % P
    values = transform(padded)
    omega = pow(GENERATOR, (P - 1) // DOMAIN_N, P)
    for index in (317, 3 * GROUPS + 317):
        x = GENERATOR * pow(omega, index, P) % P
        expected = 0
        for a in reversed(coefficients):
            expected = (expected * x + int(a)) % P
        check(int(values[index]) == expected, 'direct polynomial evaluation')
    return values.reshape(4, GROUPS).T


def make_oracles():
    rng = np.random.Generator(np.random.PCG64(127003))
    trace = rng.integers(0, 2, TRACE_N, dtype=np.int64)
    coeff = transform(trace, inverse=True)
    r = rng.integers(0, P, TRACE_MASK_N, dtype=np.int64)
    masked = np.zeros(TRACE_N + TRACE_MASK_N, dtype=np.int64)
    masked[:TRACE_N] = coeff
    masked[:TRACE_MASK_N] = (masked[:TRACE_MASK_N] - r) % P
    masked[TRACE_N:] = r
    reduced = masked[:TRACE_N].copy()
    reduced[:TRACE_MASK_N] = (reduced[:TRACE_MASK_N] + masked[TRACE_N:]) % P
    check(np.array_equal(transform(reduced), trace), 'trace-subgroup recovery')
    trace_wire = np.ascontiguousarray(evaluate_coset(masked), dtype='<u4').tobytes()
    mask = np.empty((GROUPS, 4, EXT), dtype='<u4')
    for coordinate in range(EXT):
        polynomial = rng.integers(0, P, DEGREE_BOUND, dtype=np.int64)
        mask[:, :, coordinate] = evaluate_coset(polynomial)
    return trace_wire, mask.tobytes()


def field_row(data, index, width):
    return data[index * width:(index + 1) * width]


def leaf_hash(kind, row):
    return hashlib.sha256(TAGS[kind] + b'/leaf/' + row).digest()


def parent_hash(kind, left, right):
    return hashlib.sha256(TAGS[kind] + b'/node/' + left + right).digest()


def build_trees(trace, mask):
    leaves = {kind: [] for kind in TAGS}
    for i in range(GROUPS):
        t = field_row(trace, i, TRACE_BYTES)
        m = field_row(mask, i, MASK_BYTES)
        leaves['trace'].append(leaf_hash('trace', t))
        leaves['mask'].append(leaf_hash('mask', m))
        leaves['pair'].append(leaf_hash('pair', t + m))
    trees = {}
    for kind, layer in leaves.items():
        levels = [layer]
        while len(layer) > 1:
            layer = [parent_hash(kind, layer[i], layer[i + 1]) for i in range(0, len(layer), 2)]
            levels.append(layer)
        trees[kind] = levels
    return trees


def schedule(seed):
    # Shared external schedule for paired timings. GROUPS divides 2^32 exactly.
    buf = hashlib.shake_256(PREFIX + b'query/' + struct.pack('<I', seed)).digest(4 * QUERIES)
    return [word[0] % GROUPS for word in struct.iter_unpack('<I', buf)]


def group_set(queries):
    check(len(queries) == QUERIES and all(0 <= q < GROUPS for q in queries), 'query range')
    return sorted(set(queries))


def siblings(levels, groups):
    active = set(groups)
    output = bytearray()
    for level in levels[:-1]:
        for index in sorted(active):
            if index ^ 1 not in active:
                output.extend(level[index ^ 1])
        active = {index // 2 for index in active}
    return output


def encode(layout, trees, trace, mask, queries):
    groups = group_set(queries)
    wire = bytearray()
    for group in groups:
        wire.extend(field_row(trace, group, TRACE_BYTES))
        wire.extend(field_row(mask, group, MASK_BYTES))
    for kind in LAYOUTS[layout]:
        wire.extend(siblings(trees[kind], groups))
    return bytes(wire)


def verify(layout, roots, queries, wire):
    groups = group_set(queries)
    boundary = len(groups) * ROW_BYTES
    check(len(wire) >= boundary, 'short rows')
    rows = wire[:boundary]
    check(np.all(np.frombuffer(rows, dtype='<u4') < P), 'noncanonical field coordinate')
    cursor = boundary
    kinds = LAYOUTS[layout]
    check(len(roots) == len(kinds), 'root count')
    hash_calls = 0
    for kind, expected in zip(kinds, roots):
        nodes = {}
        for j, index in enumerate(groups):
            row = field_row(rows, j, ROW_BYTES)
            if kind == 'trace':
                row = row[:TRACE_BYTES]
            elif kind == 'mask':
                row = row[TRACE_BYTES:]
            nodes[index] = leaf_hash(kind, row)
        hash_calls += len(nodes)
        for _ in range(GROUPS.bit_length() - 1):
            parents = {}
            for parent in sorted({index // 2 for index in nodes}):
                children = []
                for index in (2 * parent, 2 * parent + 1):
                    digest = nodes.get(index)
                    if digest is None:
                        check(cursor + 32 <= len(wire), 'short authentication path')
                        digest = wire[cursor:cursor + 32]
                        cursor += 32
                    children.append(digest)
                parents[parent] = parent_hash(kind, children[0], children[1])
            hash_calls += len(parents)
            nodes = parents
        check(nodes[0] == expected, 'commitment mismatch')
    check(cursor == len(wire), 'trailing bytes')
    return rows, hash_calls


def must_reject(layout, roots, queries, wire, reason):
    try:
        verify(layout, roots, queries, wire)
    except ValueError as error:
        check(str(error) == reason, 'unexpected rejection: ' + str(error))
        return
    raise RuntimeError('accepted control: ' + reason)


def controls(layout, roots, queries, wire):
    changed = bytearray(wire)
    offset = TRACE_BYTES
    original = struct.unpack_from('<I', changed, offset)[0]
    struct.pack_into('<I', changed, offset, (original + 1) % P)
    must_reject(layout, roots, queries, bytes(changed), 'commitment mismatch')
    struct.pack_into('<I', changed, offset, P)
    must_reject(layout, roots, queries, bytes(changed), 'noncanonical field coordinate')
    must_reject(layout, roots, queries, wire[:-1], 'short authentication path')
    must_reject(layout, roots, queries, wire + b'\x00', 'trailing bytes')
    must_reject(layout, roots, queries, wire[:-1] + bytes([wire[-1] ^ 1]), 'commitment mismatch')
    must_reject(layout, [bytes(32)] + roots[1:], queries, wire, 'commitment mismatch')


def panel(seed, trees, trace, mask):
    queries = schedule(seed)
    groups = group_set(queries)
    roots = {layout: [trees[k][-1][0] for k in kinds] for layout, kinds in LAYOUTS.items()}
    wires = {layout: encode(layout, trees, trace, mask, queries) for layout in LAYOUTS}
    expected = b''.join(field_row(trace, g, TRACE_BYTES) + field_row(mask, g, MASK_BYTES) for g in groups)
    records = {}
    for layout, wire in wires.items():
        rows, calls = verify(layout, roots[layout], queries, wire)
        check(rows == expected, 'authenticated rows differ from oracle')
        controls(layout, roots[layout], queries, wire)
        branch_bytes = len(wire) - len(rows)
        check(branch_bytes % 32 == 0, 'digest alignment')
        records[layout] = {'opening_bytes': len(wire), 'commitment_bytes': 32 * len(roots[layout]),
                           'opened_value_bytes': len(rows), 'merkle_sibling_bytes': branch_bytes,
                           'verifier_sha256_calls': calls, 'opening_sha256': hashlib.sha256(wire).hexdigest(),
                           'verify_thread_ns': []}
    for rep in range(9):
        order = list(LAYOUTS)
        if (seed + rep) % 2:
            order.reverse()
        for layout in order:
            start = time.thread_time_ns()
            rows, calls = verify(layout, roots[layout], queries, wires[layout])
            elapsed = time.thread_time_ns() - start
            check(rows == expected and calls == records[layout]['verifier_sha256_calls'], 'timed replay')
            records[layout]['verify_thread_ns'].append(elapsed)
    for record in records.values():
        record['median_verify_thread_ns'] = statistics.median(record['verify_thread_ns'])
    a, b = records['separate'], records['joint']
    saving = a['opening_bytes'] - b['opening_bytes']
    check(saving == b['merkle_sibling_bytes'] and a['verifier_sha256_calls'] == 2 * b['verifier_sha256_calls'], 'paired tree accounting')
    differences = [x - y for x, y in zip(a['verify_thread_ns'], b['verify_thread_ns'])]
    return {'seed': seed, 'queries': queries, 'distinct_groups': len(groups), 'layouts': records,
            'opening_bytes_saved': saving, 'median_paired_verify_ns_saved': statistics.median(differences)}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    check(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
    omega = pow(GENERATOR, (P - 1) // DOMAIN_N, P)
    check(pow(omega, DOMAIN_N // 2, P) == P - 1 and pow(GENERATOR, DOMAIN_N, P) != 1, 'coset domain')
    trace, mask = make_oracles()
    trees = build_trees(trace, mask)
    for queries in ([0] * QUERIES, ([0, 1, GROUPS - 1] * QUERIES)[:QUERIES]):
        count = len(set(queries))
        for layout, kinds in LAYOUTS.items():
            wire = encode(layout, trees, trace, mask, queries)
            rows, _ = verify(layout, [trees[k][-1][0] for k in kinds], queries, wire)
            check(len(rows) == count * ROW_BYTES, 'duplicate or adjacent queries')
    panels = [panel(seed, trees, trace, mask) for seed in range(3701, 3705)]
    data = {'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery', 'schema': 1,
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'machine': platform.machine(), 'python': sys.version, 'numpy': np.__version__, 'pinned_cpu': cpu,
            'prime': P, 'coset_shift': GENERATOR, 'trace_length': TRACE_N, 'domain_length': DOMAIN_N,
            'trace_mask_coefficients': TRACE_MASK_N, 'extension_mask_coefficients': DEGREE_BOUND,
            'base_coordinates_per_extension_element': EXT, 'oracle_rng_seed': 127003,
            'roots': {k: v[-1][0].hex() for k, v in trees.items()}, 'panels': panels,
            'scope': 'First-oracle openings with externally supplied roots and matched queries. Deterministic public masks exercise serialization. CPU samples cover the Python verifier including parsing, canonicality checks and root reconstruction. The joint root binds both columns at one commitment phase. Compatibility with the full Fiat-Shamir schedule, privacy, seed linkage and total recovery-proof size remain open.'}
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, encoding='utf-8', delete=False) as f:
        temp = Path(f.name)
        try:
            json.dump(data, f, indent=2, allow_nan=False)
            f.write('\n')
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            temp.unlink(missing_ok=True)
            raise
    try:
        check(json.loads(temp.read_text(encoding='utf-8')) == data, 'dataset round trip')
        os.replace(temp, DATASET)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': 'benchmarks/' + DATASET.name,
                      'columns': ['seed', 'distinct_groups', 'separate_opening_B', 'joint_opening_B', 'saved_B', 'median_paired_verify_ns_saved'],
                      'rows': [[p['seed'], p['distinct_groups'], p['layouts']['separate']['opening_bytes'],
                                p['layouts']['joint']['opening_bytes'], p['opening_bytes_saved'],
                                p['median_paired_verify_ns_saved']] for p in panels]}))


if __name__ == '__main__':
    main()
