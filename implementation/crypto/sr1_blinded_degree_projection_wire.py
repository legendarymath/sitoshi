"""Serialized SR-1 Booleanity experiment. Run with Python 3 and NumPy.

Let Z=X^n-1, deg(T)<=d=n+h-1 and Q=T(T-1)/Z. Commit the values of
T,A,B together, where A is uniform through degree K=n+2h-1 and B=Q-A.
This deliberately gives the quotient shares one more coefficient than Q needs.
After commitment draw u,v,w and run one radix-four FRI on
C=(u+v*X^h)*T+(1+w)*A+B. The raw T term matters when interpreting
X^h*T on a finite evaluation domain. The leading-term bound is exact at
the terminal because K+1 is divisible by the product of all fold arities.

For fixed challenges with w nonzero, C=(u+v*X^h)*T+Q+w*A. Translation
of A absorbs any change of the honest T-dependent polynomial through K.
Where two traces agree, their quotient values and the translated shares
also agree. This concerns field messages conditional on the base openings.
Commitment hiding, adaptive queries, grinding and QROM security are open.
A single base-field projection has only base-field challenge entropy.
The joint base root changes the interface for a separate HMAC relation.
"""
import hashlib
import json
import os
import platform
import statistics
import struct
import sys
import time

import numpy as np

P = 2013265921
G = 31
I = pow(G, (P - 1) // 4, P)
INV4 = pow(4, -1, P)
SMALL = (1024, 64, 16)
LIVE = (32768, 2048, 68)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(b):
    return hashlib.sha256(b).digest()


def header(cfg):
    return struct.pack('<4sIII', b'SDP1', *cfg)


def draw(state, label, bound, counter=0):
    limit = (1 << 64) - ((1 << 64) % bound)
    while True:
        data = digest(state + label + struct.pack('<I', counter))
        value = int.from_bytes(data[:8], 'little')
        counter += 1
        if value < limit:
            return value % bound, counter


def challenges(state):
    return (draw(state, b'u', P)[0], 1 + draw(state, b'v', P - 1)[0],
            1 + draw(state, b'w', P - 1)[0])


def queries(state, width, count):
    positions = set()
    counter = 0
    while len(positions) < count:
        value, counter = draw(state, b'query', width, counter)
        positions.add(value)
    return sorted(positions)


def powers(base, length):
    out = np.empty(length, dtype=np.int64)
    out[0] = 1
    step = 1
    factor = base % P
    while step < length:
        take = min(step, length - step)
        out[step:step + take] = out[:take] * factor % P
        factor = factor * factor % P
        step *= 2
    return out


def fft(values, inverse=False):
    size = len(values)
    indices = np.arange(size, dtype=np.int64)
    rev = np.zeros(size, dtype=np.int64)
    for _ in range(size.bit_length() - 1):
        rev = 2 * rev + (indices & 1)
        indices >>= 1
    out = values[rev].copy()
    width = 2
    while width <= size:
        root = pow(G, (P - 1) // width, P)
        if inverse:
            root = pow(root, -1, P)
        block = out.reshape(-1, width)
        half = width // 2
        left = block[:, :half].copy()
        right = block[:, half:] * powers(root, half) % P
        block[:, :half] = (left + right) % P
        block[:, half:] = (left - right) % P
        width *= 2
    return out * pow(size, -1, P) % P if inverse else out


def evaluate(coeff, size):
    arr = np.zeros(size, dtype=np.int64)
    arr[:len(coeff)] = coeff * powers(G, len(coeff)) % P
    return fft(arr)


def geometry(cfg):
    n, h, _ = cfg
    coeffs = n + 2 * h
    rounds = 0
    while coeffs % 4 == 0:
        coeffs //= 4
        rounds += 1
    return 8 * n, rounds, coeffs


def pack(values):
    return np.asarray(values, dtype='<u4').tobytes()


def group(values):
    return values.reshape(4, -1).T


def make_tree(rows):
    raw = np.ascontiguousarray(rows, dtype='<u4')
    levels = [[digest(b'L' + row.tobytes()) for row in raw]]
    while len(levels[-1]) > 1:
        prev = levels[-1]
        levels.append([digest(b'N' + prev[i] + prev[i + 1]) for i in range(0, len(prev), 2)])
    return levels


def frontier(level, positions):
    active = set(positions)
    siblings = []
    for _ in range(level):
        siblings.append(sorted((i ^ 1) for i in active if (i ^ 1) not in active))
        active = {i // 2 for i in active}
    return siblings


def open_tree(tree, positions):
    paths = frontier(len(tree) - 1, positions)
    return b''.join(tree[level][i] for level, layer in enumerate(paths) for i in layer)


def fold_table(values, size, shift, beta):
    blocks = group(values)
    root = pow(G, (P - 1) // size, P)
    t = powers(pow(root, -1, P), size // 4) * (beta * pow(shift, -1, P) % P) % P
    out = np.zeros(len(t), dtype=np.int64)
    for k in reversed(range(4)):
        coeff = np.zeros(len(t), dtype=np.int64)
        for j in range(4):
            coeff = (coeff + blocks[:, j] * pow(I, (-j * k) % 4, P)) % P
        out = (out * t % P + coeff) % P
    return out * INV4 % P


def fold_opening(values, x, beta):
    # Independent scalar Lagrange weights for the four-point fiber.
    total = 0
    for j, value in enumerate(values):
        t = beta * pow(x * pow(I, j, P) % P, -1, P) % P
        weight = (1 + t + t * t + t * t * t) % P
        total += value * weight
    return total * INV4 % P


def fixture(cfg, bad):
    n, h, _ = cfg
    size, _, _ = geometry(cfg)
    rng = np.random.default_rng(90631 + n)
    bits = rng.integers(0, 2, n, dtype=np.int64)
    plain = fft(bits, inverse=True)
    check(np.array_equal(fft(plain), bits), 'trace interpolation')
    mask = rng.integers(P, size=h + int(bad == 'degree'), dtype=np.int64)
    if bad == 'degree':
        mask[-1] = 1
    coeff = np.zeros(n + len(mask), dtype=np.int64)
    coeff[:n] = plain
    coeff[:len(mask)] = (coeff[:len(mask)] - mask) % P
    coeff[n:] = mask
    trace = evaluate(coeff, size)
    root = pow(G, (P - 1) // size, P)
    period = size // n
    zinvs = [pow((pow(G * pow(root, j, P) % P, n, P) - 1) % P, -1, P) for j in range(period)]
    quotient = trace * (trace - 1) % P * np.tile(zinvs, n) % P
    share = evaluate(rng.integers(P, size=n + 2 * h, dtype=np.int64), size)
    other = (quotient - share + int(bad == 'sum')) % P
    return trace, share, other


def prove(cfg, bad=''):
    n, h, count = cfg
    size, rounds, terminal_count = geometry(cfg)
    trace, share, other = fixture(cfg, bad)
    base = np.stack((group(trace), group(share), group(other)), axis=2)
    tree = make_tree(base)
    roots = [tree[-1][0]]
    tables = [(base, tree)]
    state = digest(b'SR1/projection/v1' + header(cfg) + roots[0])
    u, v, w = challenges(state)
    root = pow(G, (P - 1) // size, P)
    xh = powers(pow(root, h, P), size) * pow(G, h, P) % P
    mixed = ((u + v * xh % P) % P * trace % P + (1 + w) * share % P + other) % P
    layer_size, shift = size, G
    for r in range(rounds):
        beta = draw(state, b'fold', P)[0]
        mixed = fold_table(mixed, layer_size, shift, beta)
        shift = pow(shift, 4, P)
        layer_size //= 4
        if r + 1 < rounds:
            table = group(mixed)
            tree = make_tree(table)
            roots.append(tree[-1][0])
            tables.append((table, tree))
            state = digest(state + b'R' + roots[-1])
    coeff = fft(mixed, inverse=True) * powers(pow(shift, -1, P), layer_size) % P
    if not bad:
        check(not np.any(coeff[terminal_count:]), 'honest terminal degree')
    terminal = pack(coeff[:terminal_count])
    pos = queries(digest(state + b'T' + terminal), size // 4, count)
    chunks = [header(cfg), b''.join(roots), terminal]
    field_bytes = path_bytes = 0
    for r, (table, tree) in enumerate(tables):
        if r:
            pos = sorted({i % len(table) for i in pos})
        fields = pack(table[pos, :, :2] if r == 0 else table[pos])
        auth = open_tree(tree, pos)
        chunks.extend((fields, auth))
        field_bytes += len(fields)
        path_bytes += len(auth)
    return b''.join(chunks), dict(header=len(chunks[0]), roots=len(chunks[1]), terminal=len(terminal), opened_fields=field_bytes, merkle_siblings=path_bytes)


class Reader:
    def __init__(self, wire):
        self.wire = wire
        self.pos = 0

    def take(self, length):
        end = self.pos + length
        check(end <= len(self.wire), 'truncated')
        out = self.wire[self.pos:end]
        self.pos = end
        return out

    def words(self, count):
        vals = struct.unpack('<' + str(count) + 'I', self.take(4 * count))
        check(all(v < P for v in vals), 'field encoding')
        return vals


def authenticate(reader, leaves, width, root):
    nodes = leaves
    while width > 1:
        missing = sorted({i ^ 1 for i in nodes} - nodes.keys())
        for i in missing:
            nodes[i] = reader.take(32)
        nodes = {i // 2: digest(b'N' + nodes[i] + nodes[i + 1]) for i in nodes if i % 2 == 0}
        width //= 2
    check(nodes[0] == root, 'authentication')


def verify(wire, cfg):
    n, h, count = cfg
    size, rounds, terminal_count = geometry(cfg)
    reader = Reader(wire)
    check(reader.take(len(header(cfg))) == header(cfg), 'profile')
    roots = [reader.take(32) for _ in range(rounds)]
    state = digest(b'SR1/projection/v1' + header(cfg) + roots[0])
    u, v, w = challenges(state)
    betas = []
    for r in range(rounds):
        if r:
            state = digest(state + b'R' + roots[r])
        betas.append(draw(state, b'fold', P)[0])
    terminal = reader.words(terminal_count)
    terminal_wire = struct.pack('<' + str(terminal_count) + 'I', *terminal)
    pos = queries(digest(state + b'T' + terminal_wire), size // 4, count)
    shift, previous = G, {}
    for r in range(rounds):
        width = size // 4
        if r:
            pos = sorted({i % width for i in previous})
        generator = pow(G, (P - 1) // size, P)
        leaves, following = {}, {}
        for i in pos:
            x = shift * pow(generator, i, P) % P
            if r == 0:
                opened = reader.words(8)
                triples, vals = [], []
                for j in range(4):
                    t, a = opened[2 * j:2 * j + 2]
                    point = x * pow(I, j, P) % P
                    q = t * (t - 1) * pow((pow(point, n, P) - 1) % P, -1, P) % P
                    triples.extend((t, a, (q - a) % P))
                    vals.append(((u + v * pow(point, h, P)) * t + q + w * a) % P)
                encoded = struct.pack('<12I', *triples)
            else:
                vals = reader.words(4)
                encoded = struct.pack('<4I', *vals)
                for j, value in enumerate(vals):
                    idx = i + j * width
                    if idx in previous:
                        check(value == previous[idx], 'fold consistency')
            leaves[i] = digest(b'L' + encoded)
            following[i] = fold_opening(vals, x, betas[r])
        authenticate(reader, leaves, width, roots[r])
        previous, shift, size = following, pow(shift, 4, P), width
    generator = pow(G, (P - 1) // size, P)
    for i, expected in previous.items():
        point = shift * pow(generator, i, P) % P
        value = 0
        for coeff in reversed(terminal):
            value = (value * point + coeff) % P
        check(value == expected, 'terminal consistency')
    check(reader.pos == len(wire), 'trailing data')


def field_translation_control():
    # T0 is zero on H and T1 is one on H. Both open to zero on one selected fiber.
    n, h, _ = SMALL
    size, _, _ = geometry(SMALL)
    root = pow(G, (P - 1) // size, P)
    x0 = G * pow(root, 7, P) % P
    inv = pow((pow(x0, n, P) - 1) % P, -1, P)
    u, v, w = challenges(digest(b'fixed field-view control'))
    winv = pow(w, -1, P)
    translated = []
    different = 0
    for i in range(size):
        x = G * pow(root, i, P) % P
        z = (pow(x, n, P) - 1) % P
        t1 = (1 - z * inv) % P
        q1 = t1 * (t1 - 1) * pow(z, -1, P) % P
        delta = ((u + v * pow(x, h, P)) * t1 + q1) % P
        a0 = (x + 3) % P
        a1 = (a0 - delta * winv) % P
        translated.append(a1)
        different += a0 != a1
        check((delta + w * a1) % P == w * a0 % P, 'projected codeword changed')
        if i % (size // 4) == 7:
            check(t1 == q1 == 0 and a1 == a0, 'base field view changed')
    check(different > 0, 'trivial translation')
    check(not np.any(fft(np.array(translated, dtype=np.int64), inverse=True)[n + 2 * h:]), 'share degree')
    return dict(domain_points=size, identical_base_fiber_points=4, share_values_changed=different)


def rejection(wire, expected_reason):
    try:
        verify(wire, SMALL)
    except ValueError as exc:
        check(str(exc) == expected_reason, 'unexpected rejection: ' + str(exc))
        return str(exc)
    raise ValueError('invalid fixture accepted')


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    controls = {'field_translation': field_translation_control()}
    rows = []
    for cfg in (SMALL, LIVE):
        wire, parts = prove(cfg)
        check(sum(parts.values()) == len(wire), 'byte accounting')
        verify(wire, cfg)
        samples = []
        for _ in range(6):
            start = time.thread_time_ns()
            verify(wire, cfg)
            samples.append(time.thread_time_ns() - start)
        rows.append(dict(trace_rows=cfg[0], mask_coefficients=cfg[1], query_paths=cfg[2], wire_bytes=len(wire), parts=parts, wire_sha256=digest(wire).hex(), thread_ns=samples, median_verify_ms=statistics.median(samples) / 1e6))
        if cfg == SMALL:
            controls['wrong_sum'] = rejection(prove(cfg, 'sum')[0], 'authentication')
            controls['degree_over_by_one'] = rejection(prove(cfg, 'degree')[0], 'terminal consistency')
            controls['trailing'] = rejection(wire + bytes(1), 'trailing data')
            controls['truncated'] = rejection(wire[:-1], 'truncated')
    print(json.dumps(dict(status='PASS', rows=rows, controls=controls, pinned_cpu=cpu, machine=platform.machine(), python=sys.version.split()[0], numpy=np.__version__, source_sha256=digest(open(__file__, 'rb').read()).hex(), scope='Public fixture randomness. Serialized Booleanity component with one joint base commitment. Verification includes parsing, Fiat-Shamir, base relation, authentication, folds and terminal evaluations. Turn 1214 used a different commitment interface. Complete HMAC, funded-wallet linkage, adaptive privacy and quantum soundness remain open.'), sort_keys=True))


if __name__ == '__main__':
    main()
