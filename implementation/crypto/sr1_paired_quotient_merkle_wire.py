"""Measure two wire encodings for the SR-1 split Booleanity quotient.

Both use the same public trace root, the same radix-4 geometry and separate
fold challenges per share. Each encoding derives its own paths from its actual
roots and terminal coefficients. Only the quotient shares undergo FRI here.
The trace is a public-seed synthetic fixture. This measures transport, not ZK,
Fiat-Shamir soundness, a complete recovery proof or a Bitcoin transaction.
"""
import hashlib
import json
import os
import platform
import random
import statistics
import struct
import time


P = 2013265921
GEN = 31
INV4 = pow(4, P - 2, P)
IOTA = pow(GEN, (P - 1) // 4, P)
TAG = b'Sitoshi/sr1/paired-quotient-wire/v1/'


def digest(data):
    return hashlib.sha256(data).digest()


def words(values):
    return struct.pack('<' + str(len(values)) + 'I', *values)


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def root_of(size):
    require(size > 0 and size & (size - 1) == 0 and (P - 1) % size == 0, 'domain size')
    return pow(GEN, (P - 1) // size, P)


def fft(values, inverse=False):
    out = list(values)
    size = len(out)
    j = 0
    for i in range(1, size):
        bit = size >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            out[i], out[j] = out[j], out[i]
    span = 2
    while span <= size:
        step = root_of(span)
        if inverse:
            step = pow(step, P - 2, P)
        half = span // 2
        for start in range(0, size, span):
            factor = 1
            for idx in range(start, start + half):
                left = out[idx]
                right = out[idx + half] * factor % P
                out[idx] = (left + right) % P
                out[idx + half] = (left - right) % P
                factor = factor * step % P
        span *= 2
    if inverse:
        scale = pow(size, P - 2, P)
        out = [v * scale % P for v in out]
    return out


def scale_coefficients(coeffs, scale):
    power = 1
    result = []
    for value in coeffs:
        result.append(value * power % P)
        power = power * scale % P
    return result


def coset_table(coeffs, size):
    require(len(coeffs) <= size, 'coefficient capacity')
    return fft(scale_coefficients(coeffs, GEN) + [0] * (size - len(coeffs)))


def fixture(n, h, size):
    rng = random.Random(81731 + n)
    bits = [rng.randrange(2) for _ in range(n)]
    trace_poly = fft(bits, inverse=True) + [0] * h
    for j in range(h):
        mask = rng.randrange(P)
        trace_poly[j] = (trace_poly[j] - mask) % P
        trace_poly[n + j] = mask
    trace = coset_table(trace_poly, size)
    degree = n + 2 * h - 2
    left = coset_table([rng.randrange(P) for _ in range(degree + 1)], size)
    # x^n repeats every size/n points on this coset.
    omega = root_of(size)
    inv_z = []
    for i in range(size // n):
        x = GEN * pow(omega, i, P) % P
        z = (pow(x, n, P) - 1) % P
        require(z != 0, 'trace and opening domains intersect')
        inv_z.append(pow(z, P - 2, P))
    right = [(v * (v - 1) * inv_z[i % len(inv_z)] - left[i]) % P for i, v in enumerate(trace)]
    return {'T': trace, 'A': left, 'B': right}


def fold4(y, ratio):
    a, b, c, d = y
    odd = (b - d) * IOTA % P
    c0 = a + b + c + d
    c1 = a - c - odd
    c2 = a - b + c - d
    c3 = a - c + odd
    return (((c3 * ratio + c2) % P * ratio + c1) % P * ratio + c0) * INV4 % P


def packet(table, index):
    width = len(table) // 4
    return [table[index + j * width] for j in range(4)]


def fold_table(table, offset, alpha):
    inverse_step = pow(root_of(len(table)), P - 2, P)
    ratio = alpha * pow(offset, P - 2, P) % P
    folded = []
    for i in range(len(table) // 4):
        folded.append(fold4(packet(table, i), ratio))
        ratio = ratio * inverse_step % P
    return folded


def terminal_coeffs(table, offset, degree):
    coeffs = scale_coefficients(fft(table, inverse=True), pow(offset, P - 2, P))
    require(all(v == 0 for v in coeffs[degree + 1:]), 'terminal degree')
    return coeffs[:degree + 1]


def evaluate(coeffs, x):
    value = 0
    for coeff in reversed(coeffs):
        value = (value * x + coeff) % P
    return value


def groups(paired, layer):
    shares = ['AB'] if paired else ['A', 'B']
    return (['T'] if layer == 0 else []) + shares


def leaf_hash(layer, columns, values):
    return digest(b'\x00' + bytes([layer]) + columns.encode('ascii') + b'\x00' + words(values))


def parent(left, right):
    return digest(b'\x01' + left + right)


def make_tree(tables, columns, layer):
    width = len(tables[columns[0]]) // 4
    leaves = []
    for i in range(width):
        values = [v for col in columns for v in packet(tables[col], i)]
        leaves.append(leaf_hash(layer, columns, values))
    levels = [leaves]
    while len(levels[-1]) > 1:
        prev = levels[-1]
        levels.append([parent(prev[i], prev[i + 1]) for i in range(0, len(prev), 2)])
    return levels


def siblings(active):
    return [i ^ 1 for i in sorted(active) if (i ^ 1) not in active]


def auth_bytes(tree, positions):
    result = bytearray()
    active = set(positions)
    for level in tree[:-1]:
        for sibling in siblings(active):
            result.extend(level[sibling])
        active = {i // 2 for i in active}
    return result


class Reader:
    def __init__(self, wire):
        self.wire = wire
        self.pos = 0

    def take(self, count):
        end = self.pos + count
        require(end <= len(self.wire), 'truncated proof')
        data = self.wire[self.pos:end]
        self.pos = end
        return data

    def fields(self, count):
        values = struct.unpack('<' + str(count) + 'I', self.take(4 * count))
        require(all(v < P for v in values), 'noncanonical field')
        return values


def check_path(reader, active, width, expected):
    while width > 1:
        parents = {i // 2 for i in active}
        for sibling in siblings(active):
            active[sibling] = reader.take(32)
        active = {i: parent(active[2 * i], active[2 * i + 1]) for i in parents}
        width //= 2
    require(active[0] == expected, 'Merkle root')


def draw(seed, label, bound):
    limit = (1 << 256) - (1 << 256) % bound
    attempt = 0
    while True:
        value = int.from_bytes(digest(seed + label + words([attempt])), 'little')
        if value < limit:
            return value % bound
        attempt += 1


def paths(seed, width, count):
    require(0 < count <= width, 'query count')
    result = set()
    counter = 0
    while len(result) < count:
        result.add(draw(seed, b'query' + words([counter]), width))
        counter += 1
    return result


def initial(params, paired, trace_root):
    return digest(TAG + words([*params, int(paired)]) + trace_root)


def round_state(state, layer, root_bytes):
    state = digest(state + b'round' + words([layer]) + root_bytes)
    return state, {col: draw(state, col.encode('ascii'), P) for col in 'AB'}


def prove(params, base, paired):
    n, h, size, count = params
    tables = base
    degree = n + 2 * h - 2
    span, offset = size, GEN
    header = bytearray()
    saved = []
    while span > 64:
        layer = len(saved)
        layout = groups(paired, layer)
        trees = {cols: make_tree(tables, cols, layer) for cols in layout}
        if layer == 0:
            trace_root = trees['T'][-1][0]
            state = initial(params, paired, trace_root)
        root_bytes = b''.join(trees[cols][-1][0] for cols in layout if cols != 'T')
        header.extend(root_bytes)
        state, alpha = round_state(state, layer, root_bytes)
        saved.append((tables, trees, span))
        tables = {col: fold_table(tables[col], offset, alpha[col]) for col in 'AB'}
        span //= 4
        degree //= 4
        offset = pow(offset, 4, P)
    terminal = b''.join(words(terminal_coeffs(tables[col], offset, degree)) for col in 'AB')
    active = paths(digest(state + b'end' + terminal), size // 4, count)
    wire = header + terminal
    field_bytes = merkle_bytes = 0
    for layer, (tables, trees, span) in enumerate(saved):
        active = {i % (span // 4) for i in active}
        for cols in groups(paired, layer):
            for i in sorted(active):
                for col in cols:
                    if paired and layer == 0 and col == 'B':
                        continue
                    data = words(packet(tables[col], i))
                    wire.extend(data)
                    field_bytes += len(data)
            branch = auth_bytes(trees[cols], active)
            wire.extend(branch)
            merkle_bytes += len(branch)
    parts = {'round_roots': len(header), 'terminal_fields': len(terminal), 'opened_fields': field_bytes, 'merkle_siblings': merkle_bytes}
    require(sum(parts.values()) == len(wire), 'wire accounting')
    return bytes(wire), trace_root, parts


def verify(params, trace_root, paired, wire):
    n, h, size, count = params
    reader = Reader(wire)
    state = initial(params, paired, trace_root)
    degree = n + 2 * h - 2
    rounds = []
    span = size
    while span > 64:
        layer = len(rounds)
        layout = groups(paired, layer)
        roots = {cols: trace_root if cols == 'T' else reader.take(32) for cols in layout}
        state, alpha = round_state(state, layer, b''.join(roots[cols] for cols in layout if cols != 'T'))
        rounds.append((roots, alpha, span))
        span //= 4
        degree //= 4
    terminal_size = span
    terminal = {col: reader.fields(degree + 1) for col in 'AB'}
    terminal_wire = words(terminal['A'] + terminal['B'])
    active = paths(digest(state + b'end' + terminal_wire), size // 4, count)
    expected = {}
    offset = GEN
    for layer, (roots, alpha, span) in enumerate(rounds):
        width = span // 4
        active = {i % width for i in active}
        opened = {i: {} for i in active}
        omega = root_of(span)
        for cols in groups(paired, layer):
            leaves = {}
            for i in sorted(active):
                row = opened[i]
                for col in cols:
                    if paired and layer == 0 and col == 'B':
                        recovered = []
                        for j, t in enumerate(row['T']):
                            x = offset * pow(omega, i + j * width, P) % P
                            z = (pow(x, n, P) - 1) % P
                            require(z != 0, 'zero divisor')
                            recovered.append((t * (t - 1) * pow(z, P - 2, P) - row['A'][j]) % P)
                        row[col] = recovered
                    else:
                        row[col] = reader.fields(4)
                leaves[i] = leaf_hash(layer, cols, [v for col in cols for v in row[col]])
            check_path(reader, leaves, width, roots[cols])
        if layer == 0 and not paired:
            for i, row in opened.items():
                for j, t in enumerate(row['T']):
                    x = offset * pow(omega, i + j * width, P) % P
                    z = (pow(x, n, P) - 1) % P
                    require(((row['A'][j] + row['B'][j]) * z - t * (t - 1)) % P == 0, 'quotient relation')
        for (idx, col), value in expected.items():
            require(opened[idx % width][col][idx // width] == value, 'fold link')
        expected = {}
        for i, row in opened.items():
            x = offset * pow(omega, i, P) % P
            inverse_x = pow(x, P - 2, P)
            for col in 'AB':
                expected[i, col] = fold4(row[col], alpha[col] * inverse_x % P)
        offset = pow(offset, 4, P)
    for (i, col), value in expected.items():
        x = offset * pow(root_of(terminal_size), i, P) % P
        require(evaluate(terminal[col], x) == value, 'terminal evaluation')
    require(reader.pos == len(wire), 'trailing bytes')


def expect_rejection(params, root, paired, wire, reason=None):
    try:
        verify(params, root, paired, wire)
    except ValueError as exc:
        if reason is not None:
            require(str(exc) == reason, 'unexpected rejection: ' + str(exc))
        return
    raise AssertionError('invalid fixture accepted')


def flip(data, offset):
    out = bytearray(data)
    out[offset] ^= 1
    return bytes(out)


def run(params):
    n, h, size, count = params
    base = fixture(n, h, size)
    variants = [prove(params, base, paired) for paired in (False, True)]
    require(variants[0][1] == variants[1][1], 'trace root changed')
    timings = [[], []]
    for mode, (wire, root, parts) in enumerate(variants):
        verify(params, root, bool(mode), wire)
        for changed in (wire[:-1], wire + b'\x00', flip(wire, 0), flip(wire, -1), flip(wire, parts['round_roots'])):
            expect_rejection(params, root, bool(mode), changed)
        expect_rejection(params, flip(root, 0), bool(mode), wire)
        off = parts['round_roots']
        expect_rejection(params, root, bool(mode), wire[:off] + words([P]) + wire[off + 4:], 'noncanonical field')
    for pair in range(5):
        for mode in ((0, 1) if pair % 2 == 0 else (1, 0)):
            wire, root, _ = variants[mode]
            start = time.thread_time_ns()
            verify(params, root, bool(mode), wire)
            timings[mode].append(time.thread_time_ns() - start)
    bad_recommitted = False
    if n == 1024:
        # Adding a constant leaves the degree checks intact. Only quotient
        # consistency distinguishes this fully recommitted proof from a valid one.
        bad = dict(base, B=[(v + 1) % P for v in base['B']])
        for paired in (False, True):
            wire, root, _ = prove(params, bad, paired)
            expect_rejection(params, root, paired, wire, 'Merkle root' if paired else 'quotient relation')
        bad_recommitted = True
    report = {}
    for mode, name in enumerate(('separate', 'paired')):
        wire, _, parts = variants[mode]
        report[name] = {'proof_bytes': len(wire), 'parts': parts, 'wire_sha256': digest(wire).hex(), 'verify_cpu_ns': timings[mode], 'median_verify_ms': statistics.median(timings[mode]) / 1e6}
    saved = len(variants[0][0]) - len(variants[1][0])
    require(saved > 0, 'paired encoding did not reduce total serialized bytes')
    return {'rows': n, 'mask_coefficients': h, 'domain_points': size, 'query_paths': count, 'trace_root': variants[0][1].hex(), 'encodings': report, 'saved_bytes': saved, 'median_paired_cpu_delta_ns': statistics.median(b - a for a, b in zip(*timings)), 'recommitted_wrong_sum_checked': bad_recommitted}


if __name__ == '__main__':
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    # Independent coefficient-domain check of the four-point fold convention.
    coeff = [13, 27, 1, 8, 29, 41, 0, 3, 7]
    alpha = 173
    folded = fold_table(coset_table(coeff, 64), GEN, alpha)
    reference = [evaluate(coeff[i:i + 4], alpha) for i in range(0, len(coeff), 4)]
    for i, value in enumerate(folded):
        require(value == evaluate(reference, pow(GEN, 4, P) * pow(root_of(16), i, P) % P), 'coefficient fold oracle')
    rows = [run((1024, 64, 8192, 16)), run((32768, 2048, 262144, 68))]
    print(json.dumps({'status': 'PASS', 'cpu': cpu, 'machine': platform.machine(), 'python': platform.python_version(), 'rows': rows, 'scope': 'Actual serialized split-quotient proofs against an externally supplied 32-byte trace root. Public fixture masks. Timings include parsing, hash paths, query generation, quotient checks and both terminal evaluations. Encodings have their own Fiat-Shamir paths. Excludes trace low-degree proof, spend binding, privacy and quantum soundness.'}, sort_keys=True))
