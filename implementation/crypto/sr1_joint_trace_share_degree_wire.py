"""Measure joint authentication of three FRI columns in an SR-1 Booleanity fixture.

Run with Python 3 on Linux. All witness data is synthetic and public. The two
formats share the base trace root and base quotient-pair root. Split mode keeps
those groups in later rounds. Joint mode commits all three columns together
from round one onward. Each column has its own fold challenge in both formats.
"""
import hashlib
import json
import os
import platform
import statistics
import struct
import sys
import time

P = 2013265921
GEN = 31
I4 = pow(GEN, (P - 1) // 4, P)
INV_I4 = pow(I4, -1, P)
INV4 = pow(4, -1, P)
CONTEXT = hashlib.sha256(b'SR1 public Booleanity benchmark statement').digest()


def check(ok, message):
    if not ok:
        raise ValueError(message)


def h(data):
    return hashlib.sha256(data).digest()


def words(values):
    return struct.pack('<' + str(len(values)) + 'I', *values)


def root_of_unity(size):
    return pow(GEN, (P - 1) // size, P)


def fft(values, root):
    a = list(values)
    n = len(a)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            a[i], a[j] = a[j], a[i]
    width = 2
    while width <= n:
        half = width // 2
        step = pow(root, n // width, P)
        for start in range(0, n, width):
            factor = 1
            for k in range(start, start + half):
                u = a[k]
                v = factor * a[k + half] % P
                a[k] = (u + v) % P
                a[k + half] = (u - v) % P
                factor = factor * step % P
        width *= 2
    return a


def scale(values, start, ratio):
    result = []
    for value in values:
        result.append(value * start % P)
        start = start * ratio % P
    return result


def coefficients(values, offset):
    n = len(values)
    transformed = fft(values, pow(root_of_unity(n), -1, P))
    return scale(transformed, pow(n, -1, P), pow(offset, -1, P))


def evaluate_domain(poly, size):
    return fft(scale(poly, 1, GEN) + [0] * (size - len(poly)), root_of_unity(size))


def evaluate(poly, x):
    total = 0
    for value in reversed(poly):
        total = (total * x + value) % P
    return total


def public_words(label, n):
    raw = hashlib.shake_256(label).digest(4 * n)
    return [v % P for (v,) in struct.iter_unpack('<I', raw)]


def fixture(n, masks, extra_degree=False):
    size = 8 * n
    bits = [v & 1 for v in hashlib.shake_256(b'trace').digest(n)]
    trace_poly = coefficients(bits, 1) + [0] * masks
    for j, value in enumerate(public_words(b'public trace mask', masks)):
        trace_poly[j] = (trace_poly[j] - value) % P
        trace_poly[n + j] = value
    trace = evaluate_domain(trace_poly, size)
    # T(T-1) vanishes on the n trace rows. Its quotient has degree <= n+2*masks-2.
    share_poly = public_words(b'public quotient share', n + 2 * masks - 1)
    if extra_degree:
        share_poly.append(1)
    left = evaluate_domain(share_poly, size)
    w = root_of_unity(size)
    inverses = [pow((pow(GEN * pow(w, j, P) % P, n, P) - 1) % P, -1, P) for j in range(size // n)]
    right = [(v * (v - 1) * inverses[j % len(inverses)] - left[j]) % P for j, v in enumerate(trace)]
    return [trace, left, right]


def plan(n, masks):
    sizes = []
    size = n * 8
    while size > 64:
        sizes.append(size)
        size //= 4
    divisor = 4 ** len(sizes)
    counts = (n + masks, n + 2 * masks - 1, n + 2 * masks - 1)
    terminal = [(count + divisor - 1) // divisor for count in counts]
    # Align each degree bound BEFORE the first fold. One coefficient above the
    # limit then lands beyond the serialized terminal even for a nonaligned cap.
    shifts = [length * divisor - count for length, count in zip(terminal, counts)]
    check(all(length < size for length in terminal), 'terminal degree exceeds domain')
    return sizes, terminal, shifts


def groups(mode, layer):
    return ((0,), (1, 2)) if mode == 0 or layer == 0 else ((0, 1, 2),)


def orbit(column, j, quarter):
    return [column[j + k * quarter] for k in range(4)]


def leaf(group, values):
    return h(b'L' + bytes(group) + words([v for c in group for v in values[c]]))


def tree(columns, group):
    q = len(columns[0]) // 4
    level = [leaf(group, {c: orbit(columns[c], j, q) for c in group}) for j in range(q)]
    levels = [level]
    while len(level) > 1:
        level = [h(b'N' + level[i] + level[i + 1]) for i in range(0, len(level), 2)]
        levels.append(level)
    return levels


def fold4(y, t):
    even_sum = y[0] + y[2]
    odd_sum = y[1] + y[3]
    even_diff = y[0] - y[2]
    odd_diff = (y[1] - y[3]) * INV_I4 % P
    return ((even_sum + odd_sum) + t * ((even_diff + odd_diff) + t * ((even_sum - odd_sum) + t * (even_diff - odd_diff)))) * INV4 % P


def fold_column(column, offset, alpha, shift):
    size = len(column)
    w = root_of_unity(size)
    if shift:
        column = scale(column, pow(offset, shift, P), pow(w, shift, P))
    q = size // 4
    t = alpha * pow(offset, -1, P) % P
    step = pow(w, -1, P)
    result = []
    for j in range(q):
        result.append(fold4(orbit(column, j, q), t))
        t = t * step % P
    return result


def header(mode, n, masks, paths):
    return b'SJ01' + bytes([mode]) + words([n, masks, paths])


def challenges(state, roots):
    state = h(b'R' + state + b''.join(roots))
    alphas = [int.from_bytes(h(b'C' + state + bytes([c])), 'little') % P for c in range(3)]
    return state, alphas


def initial_queries(state, terminals, q, paths):
    check(0 < paths <= q and q & (q - 1) == 0, 'invalid query geometry')
    seed = h(b'Q' + state + terminals)
    indices = set()
    counter = 0
    while len(indices) < paths:
        digest = h(seed + words([counter]))
        indices.add(int.from_bytes(digest[:8], 'little') % q)
        counter += 1
    return sorted(indices)


def build(mode, n, masks, paths, columns, truncate_control=False):
    sizes, lengths, shifts = plan(n, masks)
    preamble = header(mode, n, masks, paths)
    state = h(preamble + CONTEXT)
    wire = bytearray(preamble)
    layers = []
    offset = GEN
    for layer, size in enumerate(sizes):
        trees = [tree(columns, group) for group in groups(mode, layer)]
        roots = [levels[-1][0] for levels in trees]
        if layer == 0:
            base_roots = tuple(roots)
        wire.extend(b''.join(roots))
        state, alphas = challenges(state, roots)
        layers.append((columns, trees))
        columns = [fold_column(col, offset, alphas[c], shifts[c] if layer == 0 else 0) for c, col in enumerate(columns)]
        offset = pow(offset, 4, P)
    terminal = bytearray()
    for col, length in zip(columns, lengths):
        poly = coefficients(col, offset)
        if not truncate_control:
            check(not any(poly[length:]), 'honest terminal exceeds bound')
        terminal.extend(words(poly[:length]))
    wire.extend(terminal)
    positions = initial_queries(state, terminal, sizes[0] // 4, paths)
    sibling_bytes = 0
    field_bytes = 0
    for layer, (cols, trees) in enumerate(layers):
        q = sizes[layer] // 4
        positions = sorted({j % q for j in positions})
        for j in positions:
            for c in range(2 if layer == 0 else 3):
                wire.extend(words(orbit(cols[c], j, q)))
                field_bytes += 16
        for levels in trees:
            current = set(positions)
            for level in levels[:-1]:
                for j in sorted(current):
                    if (j ^ 1) not in current:
                        wire.extend(level[j ^ 1])
                        sibling_bytes += 32
                current = {j // 2 for j in current}
    parts = dict(header=len(preamble), roots=32 * sum(len(t) for _, t in layers), terminal=len(terminal), fields=field_bytes, siblings=sibling_bytes)
    check(sum(parts.values()) == len(wire), 'wire accounting')
    return bytes(wire), base_roots, parts


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, count):
        end = self.pos + count
        check(end <= len(self.data), 'short proof')
        data = self.data[self.pos:end]
        self.pos = end
        return data

    def fields(self, count):
        values = [v for (v,) in struct.iter_unpack('<I', self.take(count * 4))]
        check(all(v < P for v in values), 'noncanonical field word')
        return values


def authenticate(reader, frontier, width, expected):
    while width > 1:
        parents = {}
        for p in sorted({j // 2 for j in frontier}):
            left = frontier.get(2 * p)
            right = frontier.get(2 * p + 1)
            parents[p] = h(b'N' + (reader.take(32) if left is None else left) + (reader.take(32) if right is None else right))
        frontier = parents
        width //= 2
    check(frontier[0] == expected, 'Merkle opening')


def verify(wire, mode, n, masks, paths, base_roots, context=CONTEXT):
    sizes, lengths, shifts = plan(n, masks)
    reader = Reader(wire)
    preamble = header(mode, n, masks, paths)
    check(reader.take(len(preamble)) == preamble, 'profile')
    state = h(preamble + context)
    rounds = []
    for layer in range(len(sizes)):
        roots = [reader.take(32) for _ in groups(mode, layer)]
        if layer == 0:
            check(tuple(roots) == base_roots, 'base commitments')
        state, alphas = challenges(state, roots)
        rounds.append((roots, alphas))
    start = reader.pos
    polys = [reader.fields(length) for length in lengths]
    positions = initial_queries(state, wire[start:reader.pos], sizes[0] // 4, paths)
    expected = {}
    offset = GEN
    for layer, size in enumerate(sizes):
        q = size // 4
        w = root_of_unity(size)
        positions = sorted({j % q for j in positions})
        openings = {}
        following = {}
        roots, alphas = rounds[layer]
        for j in positions:
            x = offset * pow(w, j, P) % P
            xs = [x * pow(I4, k, P) % P for k in range(4)]
            values = [reader.fields(4) for _ in range(2 if layer == 0 else 3)]
            if layer == 0:
                right = []
                for point, trace, left in zip(xs, values[0], values[1]):
                    right.append((trace * (trace - 1) * pow((pow(point, n, P) - 1) % P, -1, P) - left) % P)
                values.append(right)
            openings[j] = values
            for k in range(4):
                index = j + k * q
                if index in expected:
                    check(expected[index] == tuple(col[k] for col in values), 'fold link')
            folded = []
            for c in range(3):
                shifted = [v * pow(point, shifts[c], P) % P for point, v in zip(xs, values[c])] if layer == 0 else values[c]
                # Direct inverse DFT, independent of the prover's fold4 implementation.
                coeff = [sum(shifted[k] * pow(I4, (-k * t) % 4, P) for k in range(4)) * INV4 % P for t in range(4)]
                folded.append(evaluate(coeff, alphas[c] * pow(x, -1, P) % P))
            following[j] = tuple(folded)
        for group, claimed in zip(groups(mode, layer), roots):
            authenticate(reader, {j: leaf(group, openings[j]) for j in positions}, q, claimed)
        expected = following
        offset = pow(offset, 4, P)
    w = root_of_unity(sizes[-1] // 4)
    for j, wanted in expected.items():
        x = offset * pow(w, j, P) % P
        check(tuple(evaluate(poly, x) for poly in polys) == wanted, 'terminal evaluation')
    check(reader.pos == len(wire), 'trailing proof data')


def must_reject(call, reason=None):
    try:
        call()
    except ValueError as exc:
        if reason is not None:
            check(str(exc) == reason, 'unexpected rejection: ' + str(exc))
        return
    raise AssertionError('negative control accepted')


def run(n, masks, paths, small):
    columns = fixture(n, masks)
    enc = [build(mode, n, masks, paths, columns) for mode in range(2)]
    check(enc[0][1] == enc[1][1], 'base commitments differ')
    times = [[], []]
    for mode, (wire, roots, _) in enumerate(enc):
        verify(wire, mode, n, masks, paths, roots)
        must_reject(lambda: verify(wire + bytes(1), mode, n, masks, paths, roots), 'trailing proof data')
        must_reject(lambda: verify(wire, mode, n, masks, paths, (bytes(32), roots[1])), 'base commitments')
        must_reject(lambda: verify(wire, mode, n, masks, paths, roots, h(b'other fixture')))
    for pair in range(6):
        for mode in ((0, 1) if pair % 2 == 0 else (1, 0)):
            wire, roots, _ = enc[mode]
            begin = time.thread_time_ns()
            verify(wire, mode, n, masks, paths, roots)
            times[mode].append(time.thread_time_ns() - begin)
    if small:
        bad_columns = fixture(n, masks, extra_degree=True)
        for mode in range(2):
            bad, bad_roots, _ = build(mode, n, masks, paths, bad_columns, truncate_control=True)
            check(bad_roots[0] == enc[0][1][0], 'degree control changed trace')
            must_reject(lambda: verify(bad, mode, n, masks, paths, bad_roots), 'terminal evaluation')
    results = {}
    for mode, name in enumerate(('split', 'joint')):
        wire, roots, parts = enc[mode]
        results[name] = dict(wire_bytes=len(wire), parts=parts, sha256=h(wire).hex(), thread_ns=times[mode], median_ms=statistics.median(times[mode]) / 1e6)
    return dict(trace_rows=n, mask_coefficients=masks, query_paths=paths, base_roots=[r.hex() for r in enc[0][1]], encodings=results, bytes_saved=len(enc[0][0]) - len(enc[1][0]), median_paired_ns_saved=statistics.median(a - b for a, b in zip(*times)), degree_control_checked=small)


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    rows = [run(1024, 64, 16, True), run(32768, 2048, 68, False)]
    print(json.dumps(dict(status='PASS', cpu=cpu, machine=platform.machine(), python=sys.version.split()[0], rows=rows, scope='Serialized Booleanity component including all three low-degree tests. Both base roots are carried and checked. The formats derive their own query positions. Public fixture masks. No full HMAC relation, wallet linkage, zero-knowledge proof or quantum soundness estimate.'), sort_keys=True))


if __name__ == '__main__':
    main()
