"""Compare two fixed-base R1CS encodings of the BIP-32 account public key.

The public inputs are both affine coordinates. BIP-32 uses the compressed
point, including its parity, when deriving the public suffix. All fixtures
are public. The binary object measured here contains constraints, not a proof.
"""
import hashlib
import json
import os
import platform
import statistics
import struct
import tempfile
import time
from functools import lru_cache
from pathlib import Path

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
ONE = {0: 1}
ZERO = {}
MAGIC = b'SR1W1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def affine_add(a, b):
    if a is None or b is None:
        return b if a is None else a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    slope = (3*x*x * pow(2*y, -1, P) if x == u else (v-y) * pow(u-x, -1, P)) % P
    nx = (slope*slope - x - u) % P
    return nx, (slope*(x-nx) - y) % P


def scalar_mul(k, point=G):
    acc = None
    while k:
        if k & 1:
            acc = affine_add(acc, point)
        point = affine_add(point, point)
        k >>= 1
    return acc


def coefficients(values):
    # Multilinear coefficients on the Boolean cube in little-endian bit order.
    result = list(values)
    step = 1
    while step < len(result):
        for j in range(len(result)):
            if j & step:
                result[j] = (result[j] - result[j ^ step]) % P
        step *= 2
    return result


@lru_cache(None)
def setup(width):
    half_g = scalar_mul((N + 1)//2)
    base = half_g
    windows = []
    for offset in range(0, 256, width):
        size = min(width, 256-offset)
        count = 1 << size
        # Window d represents (2*d - (count-1)) * 2**offset * G/2.
        x, y = scalar_mul(count-1, base)
        point = (x, -y % P)
        step = affine_add(base, base)
        points = []
        for _ in range(count):
            require(point is not None, 'unexpected infinite table point')
            points.append(point)
            point = affine_add(point, step)
        for a, b in zip(points, reversed(points)):
            require(a[0] == b[0] and (a[1]+b[1]) % P == 0, 'table reflection')
        encodings = []
        for table in (points, points[:count//2]):
            encodings.append(tuple(coefficients(column) for column in zip(*table)))
        windows.append((offset, size, encodings))
        for _ in range(size):
            base = affine_add(base, base)
    # Cancels the constant term from every centered digit, including the short top window.
    return scalar_mul(2**256-1, half_g), windows


def scale(k, a):
    k %= P
    return {i: k*v % P for i, v in a.items()} if k else ZERO


def plus(*terms):
    out = {}
    for term in terms:
        for i, value in term.items():
            out[i] = (out.get(i, 0) + value) % P
    return {i: value for i, value in out.items() if value}


def minus(a, b):
    return plus(a, scale(-1, b))


class Circuit:
    def __init__(self, public):
        self.values = [1, *public]
        self.rows = []

    def alloc(self, value):
        index = len(self.values)
        self.values.append(value % P)
        return {index: 1}

    def value(self, expr):
        return sum(self.values[i]*k for i, k in expr.items()) % P

    def mul(self, a, b):
        if not a or a.keys() == ONE.keys():
            return scale(a.get(0, 0), b)
        if not b or b.keys() == ONE.keys():
            return scale(b.get(0, 0), a)
        out = self.alloc(self.value(a)*self.value(b))
        self.rows.append((a, b, out))
        return out

    def equal(self, a, b):
        self.rows.append((minus(a, b), ONE, ZERO))


def lookup(c, digits, coeff):
    products = [ONE]
    for bit in digits:
        products.extend([c.mul(term, bit) for term in products])
    return tuple(plus(*(scale(k, term) for k, term in zip(column, products))) for column in coeff)


def mixed_add(c, acc, point):
    # Complete homogeneous addition for a=0, b=7, specialized to Z2=1.
    # Renes-Costello-Batina Algorithm 1. No division or exceptional-case witness.
    x, y, z = acc
    u, v = point
    xx = c.mul(x, u)
    yy = c.mul(y, v)
    xy = minus(c.mul(plus(x, y), plus(u, v)), plus(xx, yy))
    xz = plus(x, c.mul(z, u))
    yz = plus(y, c.mul(z, v))
    lo = minus(yy, scale(21, z))
    hi = plus(yy, scale(21, z))
    a = scale(3, xx)
    b = scale(21, xz)
    return (minus(c.mul(xy, lo), c.mul(yz, b)),
            plus(c.mul(lo, hi), c.mul(a, b)),
            plus(c.mul(xy, a), c.mul(yz, hi)))


def build(k, public, width, folded):
    c = Circuit(public)
    bits = [c.alloc((k >> i) & 1) for i in range(256)]
    for bit in bits:
        c.rows.append((bit, minus(bit, ONE), ZERO))
    # Scan low to high. A more significant unequal bit overrides 'less'.
    less = ZERO
    for i, bit in enumerate(bits):
        clear = minus(ONE, bit)
        less = plus(clear, c.mul(bit, less)) if (N >> i) & 1 else c.mul(clear, less)
    range_row = len(c.rows)
    c.equal(less, ONE)
    (ox, oy), windows = setup(width)
    acc = (scale(ox, ONE), scale(oy, ONE), ONE)
    lookup_rows = 0
    for offset, size, encodings in windows:
        digit = bits[offset:offset+size]
        begin = len(c.rows)
        if folded:
            sign = digit[-1]
            # When sign=1, complement all low bits to index the reflected point.
            low = [minus(plus(bit, sign), scale(2, c.mul(bit, sign))) for bit in digit[:-1]]
            x, y = lookup(c, low, encodings[1])
            y = minus(y, scale(2, c.mul(y, sign)))
        else:
            x, y = lookup(c, digit, encodings[0])
        lookup_rows += len(c.rows)-begin
        acc = mixed_add(c, acc, (x, y))
    x, y, z = acc
    zv = c.value(z)
    inverse = c.alloc(pow(zv, -1, P) if zv else 0)
    c.rows.append((z, inverse, ONE))
    # The affine condition excludes scalar zero. Both public coordinates bind.
    c.rows.extend([(z, {1: 1}, x), (z, {2: 1}, y)])
    return c, range_row, lookup_rows


def encode(c):
    out = bytearray(MAGIC + struct.pack('<II', len(c.values), len(c.rows)))
    for row in c.rows:
        for expr in row:
            out.extend(struct.pack('<H', len(expr)))
            for i, k in sorted(expr.items()):
                out.extend(struct.pack('<I', i))
                out.extend(k.to_bytes(32, 'little'))
    return bytes(out)


def decode(wire):
    require(wire.startswith(MAGIC), 'header')
    count, nrows = struct.unpack_from('<II', wire, len(MAGIC))
    pos = len(MAGIC) + 8
    rows = []
    for _ in range(nrows):
        row = []
        for _ in range(3):
            size, = struct.unpack_from('<H', wire, pos)
            pos += 2
            terms = []
            for _ in range(size):
                i, = struct.unpack_from('<I', wire, pos)
                block = wire[pos+4:pos+36]
                k = int.from_bytes(block, 'little')
                require(len(block) == 32 and i < count and 0 < k < P, 'noncanonical row')
                require(not terms or terms[-1][0] < i, 'index order')
                terms.append((i, k))
                pos += 36
            row.append(terms)
        rows.append(row)
    require(pos == len(wire), 'trailing bytes')
    return count, rows


def failures(parsed, values):
    count, rows = parsed
    require(len(values) == count and values[0] == 1, 'witness shape')
    bad = []
    for j, row in enumerate(rows):
        a, b, c = [sum(values[i]*k for i, k in terms) % P for terms in row]
        if (a*b-c) % P:
            bad.append(j)
    return bad


def check_addition():
    # Exercise complete addition independently of the scalar fixtures.
    minus_g = (G[0], -G[1] % P)
    for left, right in ((None, G), (G, G), (G, minus_g), (minus_g, minus_g)):
        c = Circuit(G)
        xyz = (0, 1, 0) if left is None else (*left, 1)
        x, y, z = [c.value(v) for v in mixed_add(c, tuple(c.alloc(i) for i in xyz), tuple(c.alloc(i) for i in right))]
        expected = affine_add(left, right)
        if expected is None:
            require(z == 0 and x == 0 and y != 0, 'projective infinity')
        else:
            require(z and (x-expected[0]*z) % P == 0 and (y-expected[1]*z) % P == 0, 'complete add')


def experiment(width, fixture):
    profiles = []
    replay = []
    reference_point = scalar_mul(fixture)
    for folded in (False, True):
        c, range_row, lookup_rows = build(fixture, reference_point, width, folded)
        wire = encode(c)
        parsed = decode(wire)
        require(not failures(parsed, c.values), 'fixture replay')
        for k in (1, 2, N-1, int('aa'*32, 16), int('55'*32, 16), 0, N, N+1, 2**256-1):
            public = scalar_mul(k) or G
            other, _, _ = build(k, public, width, folded)
            bad = failures(parsed, other.values)
            require((not bad) == (0 < k < N), 'boundary scalar')
            if k == N+1:
                require(bad == [range_row], 'aliased scalar must fail exactly the range gate')
        for index in (1, 2, 3):
            changed = c.values.copy()
            changed[index] = (-changed[index] % P if index == 2 else (changed[index]+1) % P)
            require(failures(parsed, changed), 'changed public key or private bit accepted')
        profiles.append({'lookup': 'reflected_half' if folded else 'full', 'rows': len(c.rows),
                         'lookup_rows': lookup_rows, 'wires_including_one': len(c.values),
                         'encoded_constraint_bytes': len(wire), 'row_sha256': hashlib.sha256(wire).hexdigest(),
                         'thread_cpu_ns': []})
        replay.append((parsed, c.values))
    for pair in range(8):
        for index in ((0, 1) if pair % 2 == 0 else (1, 0)):
            start = time.thread_time_ns()
            bad = failures(*replay[index])
            elapsed = time.thread_time_ns() - start
            require(not bad, 'timed replay')
            profiles[index]['thread_cpu_ns'].append(elapsed)
    for profile in profiles:
        profile['median_replay_ns'] = statistics.median(profile['thread_cpu_ns'])
    full, half = profiles
    return {'width_bits': width, 'profiles': profiles,
            'full_minus_half_rows': full['rows']-half['rows'],
            'full_minus_half_encoded_bytes': full['encoded_constraint_bytes']-half['encoded_constraint_bytes'],
            'median_paired_full_minus_half_ns': statistics.median(a-b for a, b in zip(full['thread_cpu_ns'], half['thread_cpu_ns']))}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(scalar_mul(N) is None and scalar_mul(N+1) == G, 'group order')
    check_addition()
    fixture = 1 + int.from_bytes(hashlib.sha256(b'SR1 account key reflected table fixture v1').digest(), 'big') % (N-1)
    results = [experiment(width, fixture) for width in (4, 5, 6)]
    report = {'schema': 1, 'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
              'fixture_scalar_hex': f'{fixture:064x}', 'profiles_by_width': results,
              'scope': 'Scalar-to-affine-account-key R1CS over the secp256k1 base field. Timings cover decoded-row witness replay. Constraint encoding is specific to this benchmark. HMAC linkage, proof generation, proof bytes, verifier latency and spend authorization remain open.',
              'cpu_affinity': sorted(os.sched_getaffinity(0)), 'machine': platform.machine(),
              'python': platform.python_version(), 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    dest = Path(__file__).resolve().parents[2] / 'benchmarks' / 'sr1_signed_window_account_key.json'
    with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=dest.parent, delete=False) as temp:
        name = temp.name
        json.dump(report, temp, indent=2, sort_keys=True)
        temp.write('\n')
    try:
        require(json.loads(Path(name).read_text(encoding='utf-8')) == report, 'dataset round trip')
        os.replace(name, dest)
    finally:
        Path(name).unlink(missing_ok=True)
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
