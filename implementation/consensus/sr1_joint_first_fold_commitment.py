"""Paired SR-1 transport experiment with an independently decoding verifier.

Both formats group trace leaves in first-fold coset order. Each joint leaf
binds the root of four trace-row leaves and the digest of four FRI values.
An opening can reveal one trace row and still supply the complete FRI coset.
Later layers, field encoding, public challenges and query positions are fixed
across formats. Public sparse mask polynomials exercise the coset arithmetic.
This experiment measures neither wallet AIR satisfaction nor ZK security.
"""
import hashlib
import json
import os
import platform
import random
import statistics
import struct
import sys
import tempfile
import time
from pathlib import Path

import numpy as np

P = 2013265921
GEN = 31
N = 1 << 19
H = 1 << 15
Q = 121
FOLDS = 7
WIDTH = 10
ONE = (1,) + (0,) * (WIDTH - 1)
ZERO = (0,) * WIDTH
U64 = np.uint64
TARGET = 30720


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(buf):
    return hashlib.sha256(buf).digest()


def node(left, right):
    return digest(b'N' + left + right)


def fri_leaf(layer, quad):
    return digest(b'F' + bytes([layer]) + quad)


def tree(leaves):
    levels = [leaves]
    while len(leaves) > 1:
        require(len(leaves) % 2 == 0, 'tree size')
        leaves = [node(leaves[i], leaves[i + 1]) for i in range(0, len(leaves), 2)]
        levels.append(leaves)
    return levels


def parents(keys):
    return sorted({k // 2 for k in keys})


def emit_path(out, levels, keys, depth):
    keys = set(keys)
    for height in range(depth):
        above = parents(keys)
        for p in above:
            for child in (2 * p, 2 * p + 1):
                if child not in keys:
                    out.extend(levels[height][child])
        keys = set(above)


def lift(reader, nodes, depth):
    for _ in range(depth):
        above = {}
        for p in parents(nodes):
            left, right = 2 * p, 2 * p + 1
            a = nodes[left] if left in nodes else reader.take(32)
            b = nodes[right] if right in nodes else reader.take(32)
            above[p] = node(a, b)
        nodes = above
    return nodes


def mul(a, b):
    # BabyBear extension with u^10 = 31. The generator checks in main
    # establish the binomial irreducibility criterion for factors 2 and 5.
    c = [0] * WIDTH
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            k = i + j
            c[k % WIDTH] += x * y * (GEN if k >= WIDTH else 1)
    return tuple(v % P for v in c)


def plus(a, b):
    return tuple((x + y) % P for x, y in zip(a, b))


def vpowers(x, exponent):
    result = np.ones_like(x)
    while exponent:
        if exponent & 1:
            result = result * x % P
        x = x * x % P
        exponent >>= 1
    return result


def coset_order(size, shift):
    step = pow(GEN, (P - 1) // size, P)
    x = np.empty(size, dtype=U64)
    x[0] = shift
    half = 1
    while half < size:
        x[half:2 * half] = x[:half] * step % P
        step = step * step % P
        half *= 2
    return x.reshape(4, -1).T.copy().reshape(-1)


class Trace:
    def __init__(self, count):
        rng = random.Random(5011322 + count)
        cols = 16 * count
        def vector():
            return [rng.randrange(P) for _ in range(cols)]
        self.a, self.b, self.c, self.d = (np.array(vector(), dtype=U64) for _ in range(4))
        self.weights = np.array([vector() for _ in range(WIDTH)], dtype=U64).T.copy()

    def rows(self, x):
        x = x[:, None]
        z = (vpowers(x, H) + P - 1) % P
        mask = (self.c + vpowers(x, 967) * self.d) % P
        return ((self.a + x * self.b % P + z * mask % P) % P).astype('<u4')

    def project(self, row):
        products = row.astype(U64)[:, None] * self.weights % P
        return tuple(int(v) for v in products.sum(axis=0) % P)

    def polynomial(self):
        # Independent coefficient expansion of the projected masked trace.
        return {0: self.project((self.a + P - self.c) % P),
                1: self.project(self.b), 967: self.project((P - self.d) % P),
                H: self.project(self.c), H + 967: self.project(self.d)}


def evaluate(poly, x):
    values = np.zeros((len(x), WIDTH), dtype=U64)
    for exponent, coeff in poly.items():
        term = vpowers(x, exponent)[:, None] * np.array(coeff, dtype=U64) % P
        values = (values + term) % P
    return values.astype('<u4')


def challenges(count):
    # Common public coins isolate the effect of the encoding. This fixture
    # does not instantiate a Fiat-Shamir argument for a wallet statement.
    rng = random.Random(1322000 + count)
    result = []
    for _ in range(FOLDS):
        beta = tuple(rng.randrange(P) for _ in range(WIDTH))
        result.append((ONE, beta, mul(beta, beta), mul(mul(beta, beta), beta)))
    return result


def fold_coefficients(poly, powers):
    result = {}
    for exponent, coeff in poly.items():
        q, r = divmod(exponent, 4)
        result[q] = plus(result.get(q, ZERO), mul(coeff, powers[r]))
    return result


def fold_opening(quad, x, fourth_root, powers):
    # Invert the four-point evaluation at x*w^k before evaluating at beta.
    # The prover instead folds monomial coefficients directly.
    acc = ZERO
    inv_x = pow(x, -1, P)
    scale = pow(4, -1, P)
    for j in range(4):
        weights = [scale * pow(fourth_root, (-j * k) % 4, P) % P for k in range(4)]
        c = tuple(sum(weights[k] * quad[k][m] for k in range(4)) % P for m in range(WIDTH))
        acc = plus(acc, mul(c, powers[j]))
        scale = scale * inv_x % P
    return acc


class Fixture:
    def __init__(self, count):
        self.count = count
        self.trace = Trace(count)
        self.x = coset_order(N, GEN)
        leaves = []
        for start in range(0, N, 1024):
            rows = self.trace.rows(self.x[start:start + 1024])
            leaves.extend(digest(b'T' + row.tobytes()) for row in rows)
        self.trace_tree = tree(leaves)
        self.oracles, self.trees = [], []
        poly = self.trace.polynomial()
        size, shift = N, GEN
        for layer, powers in enumerate(challenges(count)):
            require(pow(shift, size, P) != 1, 'fold domain intersects unshifted subgroup')
            x = self.x if layer == 0 else coset_order(size, shift)
            quads = evaluate(poly, x).reshape(-1, 4, WIDTH)
            self.oracles.append(quads)
            self.trees.append(tree([fri_leaf(layer, q.tobytes()) for q in quads]))
            poly = fold_coefficients(poly, powers)
            shift = pow(shift, 4, P)
            size //= 4
        require(max(poly) == 2 and pow(shift, size, P) != 1, 'terminal geometry')
        self.terminal = np.array([poly.get(i, ZERO) for i in range(3)], dtype='<u4').tobytes()
        self.joint = tree([digest(b'J' + r + f) for r, f in zip(self.trace_tree[2], self.trees[0][0])])

    def roots(self, joint):
        first = [self.joint[-1][0]] if joint else [self.trace_tree[-1][0], self.trees[0][-1][0]]
        return first + [t[-1][0] for t in self.trees[1:]]


def queries(count, panel):
    return sorted(random.Random(5010000 + 100 * count + panel).sample(range(N), Q))


def physical(i):
    slot, group = divmod(i, N // 4)
    return 4 * group + slot


def encode(fix, panel, joint):
    out = bytearray(struct.pack('<4sBBB', b'SFJ1', fix.count, panel, joint))
    out.extend(b''.join(fix.roots(joint)))
    idx = queries(fix.count, panel)
    keys = sorted(physical(i) for i in idx)
    out.extend(fix.trace.rows(fix.x[keys]).tobytes())
    emit_path(out, fix.trace_tree, keys, 2 if joint else len(fix.trace_tree) - 1)
    for layer, (quads, levels) in enumerate(zip(fix.oracles, fix.trees)):
        groups = sorted({i % len(quads) for i in idx})
        for g in groups:
            out.extend(quads[g].tobytes())
        auth = fix.joint if layer == 0 and joint else levels
        emit_path(out, auth, groups, len(auth) - 1)
        idx = groups
    out.extend(fix.terminal)
    return bytes(out)


class Reader:
    def __init__(self, wire):
        self.wire, self.pos = wire, 0

    def take(self, length):
        end = self.pos + length
        require(end <= len(self.wire), 'truncated')
        data = self.wire[self.pos:end]
        self.pos = end
        return data


def words(raw):
    values = np.frombuffer(raw, dtype='<u4')
    require(bool(np.all(values < P)), 'noncanonical field word')
    return values


def verify(wire, count, panel, joint, trusted):
    rd = Reader(wire)
    require(struct.unpack('<4sBBB', rd.take(7)) == (b'SFJ1', count, panel, joint), 'header')
    roots = [rd.take(32) for _ in range(7 if joint else 8)]
    require(roots == trusted, 'commitment mismatch')
    trace = Trace(count)
    indices = queries(count, panel)
    slots = {physical(i): i for i in indices}
    row_nodes, expected = {}, {}
    for key in sorted(slots):
        raw = rd.take(64 * count)
        expected[slots[key]] = trace.project(words(raw))
        row_nodes[key] = digest(b'T' + raw)
    top = lift(rd, row_nodes, 2 if joint else 19)
    if not joint:
        require(top == {0: roots[0]}, 'trace authentication')
    size, shift = N, GEN
    fourth_root = pow(GEN, (P - 1) // 4, P)
    for layer, powers in enumerate(challenges(count)):
        group_count = size // 4
        groups = sorted({i % group_count for i in expected})
        next_expected, leaves = {}, {}
        step = pow(GEN, (P - 1) // size, P)
        for group in groups:
            raw = rd.take(4 * WIDTH * 4)
            quad = [tuple(map(int, row)) for row in words(raw).reshape(4, WIDTH)]
            h = fri_leaf(layer, raw)
            if layer == 0 and joint:
                h = digest(b'J' + top[group] + h)
            leaves[group] = h
            for slot in range(4):
                index = group + slot * group_count
                if index in expected:
                    require(quad[slot] == expected[index], 'trace projection or inherited fold')
            x = shift * pow(step, group, P) % P
            next_expected[group] = fold_opening(quad, x, fourth_root, powers)
        root_index = layer if joint else layer + 1
        require(lift(rd, leaves, group_count.bit_length() - 1) == {0: roots[root_index]}, 'FRI authentication')
        expected = next_expected
        size, shift = group_count, pow(shift, 4, P)
    coeff = words(rd.take(3 * WIDTH * 4)).reshape(3, WIDTH).tolist()
    step = pow(GEN, (P - 1) // size, P)
    for index, value in expected.items():
        x = shift * pow(step, index, P) % P
        require(tuple((a + x * (b + x * c)) % P for a, b, c in zip(*coeff)) == value, 'terminal polynomial')
    require(rd.pos == len(wire), 'trailing bytes')


def negative_controls(wire, count, panel, joint, roots):
    row_start = 7 + 32 * len(roots)
    def flip(offset):
        return wire[:offset] + bytes([wire[offset] ^ 1]) + wire[offset + 1:]
    controls = {'commitment': flip(7), 'row': flip(row_start),
                'noncanonical_row': wire[:row_start] + struct.pack('<I', P) + wire[row_start + 4:],
                'authentication': flip(row_start + Q * 64 * count),
                'last_layer': flip(len(wire) - 121), 'terminal': flip(len(wire) - 120),
                'truncated': wire[:-1], 'trailing': wire + b'\0'}
    for name, invalid in controls.items():
        try:
            verify(invalid, count, panel, joint, roots)
        except ValueError:
            continue
        raise AssertionError('accepted control ' + name)
    return list(controls)


def upper_siblings(indices):
    keys = {i % (N // 4) for i in indices}
    missing = 0
    for _ in range((N // 4).bit_length() - 1):
        above = {k // 2 for k in keys}
        missing += 2 * len(above) - len(keys)
        keys = above
    return missing


def measure(count):
    fix = Fixture(count)
    panels = []
    for panel in range(3):
        wires = [encode(fix, panel, mode) for mode in (False, True)]
        roots = [fix.roots(mode) for mode in (False, True)]
        cpu_ns = [[], []]
        for trial in range(5):
            for mode in ((0, 1) if trial % 2 == 0 else (1, 0)):
                start = time.thread_time_ns()
                verify(wires[mode], count, panel, bool(mode), roots[mode])
                elapsed = time.thread_time_ns() - start
                if trial:
                    cpu_ns[mode].append(elapsed)
        controls = [negative_controls(wires[m], count, panel, bool(m), roots[m]) for m in (0, 1)]
        sizes = list(map(len, wires))
        siblings = upper_siblings(queries(count, panel))
        require(sizes[0] - sizes[1] == 32 * (siblings + 1), 'unexplained byte difference')
        panels.append({'count': count, 'panel': panel, 'separate_bytes': sizes[0], 'joint_bytes': sizes[1],
                       'saved_bytes': sizes[0] - sizes[1], 'elided_sibling_hashes': siblings,
                       'elided_roots': 1, 'bytes_per_statement': [v / count for v in sizes],
                       'within_fixture_budget': [v <= TARGET * count for v in sizes],
                       'thread_cpu_ns': cpu_ns, 'median_verify_ms': [statistics.median(t) / 1e6 for t in cpu_ns],
                       'wire_sha256': [digest(w).hex() for w in wires], 'controls_rejected': controls})
    return panels


def main():
    require(all(pow(GEN, (P - 1) // q, P) != 1 for q in (2, 3, 5)), 'field generator')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    panels = [p for n in (8, 10, 11) for p in measure(n)]
    result = {'status': 'PASS', 'format_order': ['separate', 'joint'], 'domain': N, 'trace_length': H,
              'shift': GEN, 'queries': Q, 'folds': FOLDS, 'extension_wire_bytes': 40,
              'scope': 'Public sparse masked polynomial transport. Excludes wallet AIR, quotient and DEEP openings, transaction framing and Fiat-Shamir soundness.',
              'source_sha256': digest(Path(__file__).read_bytes()).hex(), 'python': sys.version,
              'numpy': np.__version__, 'machine': platform.machine(), 'cpu_affinity': cpu, 'panels': panels}
    dest = Path('benchmarks/sr1_joint_first_fold_commitment.json')
    dest.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=dest.parent, delete=False) as tmp:
        json.dump(result, tmp, indent=2, allow_nan=False)
        tmp.write('\n')
    os.replace(tmp.name, dest)
    print(json.dumps({'status': 'PASS', 'dataset': str(dest), 'panels': [
        {k: p[k] for k in ('count', 'panel', 'separate_bytes', 'joint_bytes', 'saved_bytes', 'median_verify_ms')}
        for p in panels]}))


if __name__ == '__main__':
    main()
