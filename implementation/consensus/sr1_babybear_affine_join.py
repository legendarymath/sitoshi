"""Compare two BabyBear R1CS encodings of a distinct-x secp256k1 affine join.

Inputs are canonical coordinates of two already authenticated curve points.
The relation checks a private slope and both output coordinates. Point membership,
lookup authentication, seed linkage and proof generation belong to the caller.
Run from any directory with CPython on Linux. The dataset is published atomically.
"""
import hashlib
import json
import os
import platform
import statistics
import tempfile
import time
from collections import Counter
from pathlib import Path

F = 2013265921
P = (1 << 256) - (1 << 32) - 977
B = 256
N = 32
CARRY = 1 << 15
G = (int('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798', 16),
     int('483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8', 16))
ZERO = {}
ONE = {0: 1}
PROFILES = ('normalized', 'fused')


def const(x):
    return {0: x % F} if x % F else {}


def mix(terms):
    result = {}
    for factor, form in terms:
        for wire, coefficient in form.items():
            result[wire] = result.get(wire, 0) + factor * coefficient
    return {i: v % F for i, v in result.items() if v % F}


def diff(a, b):
    return mix(((1, a), (-1, b)))


def digits(x, count=N, radix=B):
    return [(x // radix**i) % radix for i in range(count)]


class Circuit:
    def __init__(self):
        self.values = [1]
        self.rows = []
        self.hooks = {}

    def wire(self, value, label=None):
        idx = len(self.values)
        self.values.append(value % F)
        if label is not None:
            self.hooks.setdefault(label, idx)
        return {idx: 1}

    def value(self, form):
        return sum(self.values[i] * c for i, c in form.items()) % F

    def small(self, form):
        x = self.value(form)
        return x if x <= F // 2 else x - F

    def row(self, label, a, b, out):
        self.rows.append((label, a, b, out))

    def pack(self, form, label):
        wire = self.wire(self.value(form))
        self.row(label, form, ONE, wire)
        return wire

    def bit(self, value, tag):
        if value not in (0, 1):
            raise ValueError('bit outside witness range')
        a = self.wire(value, tag)
        self.row(tag, a, diff(a, ONE), ZERO)
        return a

    def bits(self, value, count, tag):
        if not 0 <= value < 1 << count:
            raise ValueError(f'{tag} outside {count}-bit range')
        return [self.bit((value >> i) & 1, tag) for i in range(count)]

    def signed(self, value, width, tag):
        bias = 1 << (width - 1)
        bits = self.bits(value + bias, width, tag)
        return self.pack(mix([(1 << i, b) for i, b in enumerate(bits)] + [(-bias, ONE)]), tag + '.pack')

    def bytes_from(self, bits, tag):
        return [self.pack(mix((1 << j, b) for j, b in enumerate(bits[i:i+8])), tag)
                for i in range(0, len(bits), 8)]

    def word(self, value, tag):
        bits = self.bits(value, 256, tag + '.bit')
        # Scan most significant first. A set bit at a zero of P needs an
        # earlier missing one. At least one missing one makes equality fail.
        missing = ZERO
        for i in reversed(range(256)):
            if (P >> i) & 1:
                missing = mix(((1, missing), (1, ONE), (-1, bits[i])))
            else:
                count = self.value(missing)
                inv = pow(count, -1, F) if count else 0
                w = self.wire(self.value(bits[i]) * inv)
                self.row('canonical.prefix', missing, w, bits[i])
        count = self.value(missing)
        self.row('canonical.strict', missing, self.wire(pow(count, -1, F) if count else 0), ONE)
        return self.bytes_from(bits, 'word.pack')

    def failure(self):
        for tag, a, b, out in self.rows:
            if (self.value(a) * self.value(b) - self.value(out)) % F:
                return tag
        return None

    def census(self):
        counts = Counter()
        nonzeros = 0
        for _, a, b, out in self.rows:
            linear = all(i == 0 for i in a) or all(i == 0 for i in b)
            counts['linear' if linear else 'multiplication'] += 1
            nonzeros += len(a) + len(b) + len(out)
        return dict(counts, total=len(self.rows), wires=len(self.values)-1, nonzero_coefficients=nonzeros)


def combine(terms):
    return [mix((sign, word[i]) for sign, word in terms) for i in range(N)]


def distinct_x(c, x1, x2):
    squares = []
    for a, b in zip(x1, x2):
        delta = diff(a, b)
        out = c.wire(c.small(delta)**2)
        c.row('distinct.square', delta, delta, out)
        squares.append(out)
    total = mix((1, x) for x in squares)
    value = c.value(total)
    c.row('distinct.nonzero', total, c.wire(pow(value, -1, F) if value else 0), ONE)


def normalized_sum(c, a, sign, b):
    # Enforce a + sign*b = out + k*P with k in {0,sign}. Pack three
    # bytes per linear column. Every integer residual is smaller than F.
    raw = combine(((1, a), (sign, b)))
    integer = sum(c.small(e) << (8*i) for i, e in enumerate(raw))
    k, residue = divmod(integer, P)
    out = c.word(residue, 'intermediate')
    flag = c.bit(k * sign, 'linear.quotient')
    columns = [mix(((1, r), (-1, o), (-sign*p, flag))) for r, o, p in zip(raw, out, digits(P))]
    carry = ZERO
    for i in range(0, N, 3):
        chunk = columns[i:i+3]
        radix = B**len(chunk)
        val = mix([(B**j, e) for j, e in enumerate(chunk)] + [(1, carry)])
        nxt = c.signed(c.small(val)//radix, 2, 'linear.carry') if i+3 < N else ZERO
        c.row('linear.identity', val, ONE, mix(((radix, nxt),)))
        carry = nxt
    return out


def eval_at(coeffs, z):
    return mix((pow(z, j, F), coeff) for j, coeff in enumerate(coeffs))


def modular_product(c, a, b, rhs):
    # a*b-rhs=k*P. A signed two's-complement high digit represents k.
    # At 63 distinct points enforce the entire degree-at-most-62 identity
    # A(z)B(z)-R(z)-K(z)P(z)=(256-z)Carry(z). Bounded columns then
    # lift coefficient equalities from BabyBear to the integers.
    av, bv, rv = ([c.small(e) for e in word] for word in (a, b, rhs))
    def integer(ds):
        return sum(v << (8*i) for i, v in enumerate(ds))
    k = (integer(av)*integer(bv) - integer(rv)) // P
    if not -(1 << 256) <= k < (1 << 256):
        raise ValueError('signed quotient overflow')
    q = c.bytes_from(c.bits(k % (1 << 256), 256, 'product.quotient.bit'), 'product.quotient.pack')
    q[-1] = mix(((1, q[-1]), (-B, c.bit(int(k < 0), 'product.quotient.sign'))))
    qv, pv = [c.small(x) for x in q], digits(P)
    carry = 0
    carries = []
    for t in range(2*N-2):
        col = sum(av[i]*bv[t-i] - qv[i]*pv[t-i]
                  for i in range(max(0, t-N+1), min(N, t+1)))
        carry = (col + carry - (rv[t] if t < N else 0)) // B
        carries.append(c.signed(carry, 16, 'product.carry.bit'))
    for z in range(2*N-1):
        pz = sum(v * pow(z, i, F) for i, v in enumerate(pv)) % F
        out = mix(((1, eval_at(rhs, z)), (pz, eval_at(q, z)), (B-z, eval_at(carries, z))))
        c.row('product.identity', eval_at(a, z), eval_at(b, z), out)


def circuit(profile, left, right, dest, slope):
    c = Circuit()
    x1, y1, x2, y2, x3, y3, s = [c.word(v, name) for v, name in
        zip((*left, *right, *dest, slope), ('x1', 'y1', 'x2', 'y2', 'x3', 'y3', 'slope'))]
    distinct_x(c, x1, x2)
    if profile == 'normalized':
        dx21 = normalized_sum(c, x2, -1, x1)
        dy21 = normalized_sum(c, y2, -1, y1)
        dx13 = normalized_sum(c, x1, -1, x3)
        sy13 = normalized_sum(c, y1, 1, y3)
    elif profile == 'fused':
        dx21, dy21 = combine(((1, x2), (-1, x1))), combine(((1, y2), (-1, y1)))
        dx13, sy13 = combine(((1, x1), (-1, x3))), combine(((1, y1), (1, y3)))
    else:
        raise ValueError(profile)
    modular_product(c, s, dx21, dy21)
    modular_product(c, s, s, combine(((1, x1), (1, x2), (1, x3))))
    modular_product(c, s, dx13, sy13)
    return c


def point_add(a, b):
    if a is None or b is None:
        return b if a is None else a
    x, y = a
    u, v = b
    if x == u and (y+v) % P == 0:
        return None
    s = (3*x*x*pow(2*y, -1, P) if a == b else (v-y)*pow(u-x, -1, P)) % P
    dest_x = (s*s-x-u) % P
    return dest_x, (s*(x-dest_x)-y) % P


def scalar_mul(n):
    acc, base = None, G
    while n:
        if n & 1:
            acc = point_add(acc, base)
        base = point_add(base, base)
        n >>= 1
    return acc


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def run():
    # The three bounds cover product columns, packed linear columns and
    # distinctness respectively. They hold for every range-constrained wire.
    bounds = {'product_column': 2*N*B*(B-1) + 3*(B-1) + (1+B)*CARRY,
              'linear_column': 4*(B**3-1) + 2*(1+B**3),
              'distinct_square_sum': N*(B-1)**2}
    require(max(bounds.values()) < F and 2*N-1 < F, 'integer lift or interpolation bound')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'one-core affinity')
    corpus = []
    for case in range(6):
        keys = [1 + int.from_bytes(hashlib.sha256(f'SR1-join/{case}/{j}'.encode()).digest(), 'big') % (1 << 250)
                for j in range(2)]
        left, right = map(scalar_mul, keys)
        dest = scalar_mul(sum(keys))
        # Swap each pair too, exercising both signs of each input difference.
        for a, b in ((left, right), (right, left)):
            slope = (b[1]-a[1])*pow(b[0]-a[0], -1, P) % P
            corpus.append((a, b, dest, slope))
    controls = []
    for value in (0, P-1, P, P+1, (1 << 256)-1):
        c = Circuit()
        c.word(value, 'boundary')
        require((c.failure() is None) == (value < P), 'coordinate range boundary')
    controls.append('canonical_coordinate_boundaries')
    counts = {}
    timings = {p: [] for p in PROFILES}
    for case, args in enumerate(corpus):
        paired = {p: circuit(p, *args) for p in PROFILES}
        for p, c in paired.items():
            census = c.census()
            require(counts.setdefault(p, census) == census, 'witness-dependent circuit counts')
            require(c.failure() is None, f'{p} rejected reference fixture {case}')
        for rep in range(3):
            for p in (PROFILES if (case+rep)%2 == 0 else PROFILES[::-1]):
                start = time.thread_time_ns()
                failure = paired[p].failure()
                elapsed = time.thread_time_ns()-start
                require(failure is None, 'replay failed')
                timings[p].append(elapsed)
        if case == 0:
            for p, c in paired.items():
                for label in ('slope.bit', 'product.quotient.bit', 'product.carry.bit'):
                    i = c.hooks[label]
                    c.values[i] ^= 1
                    require(c.failure() is not None, f'unbound {label}')
                    c.values[i] ^= 1
            controls.extend(('slope_bit', 'quotient_bit', 'carry_bit'))
    a, b, dest, s = corpus[0]
    for p in PROFILES:
        wrong = ((dest[0]+1) % P, dest[1])
        require(circuit(p, a, b, wrong, s).failure() is not None, 'regenerated wrong output')
        fake = ((-2*a[0]) % P, (-a[1]) % P)
        exceptional = circuit(p, a, a, fake, 0)
        require(exceptional.failure() == 'distinct.nonzero', 'equal-x guard')
        exceptional.rows = [row for row in exceptional.rows if row[0] != 'distinct.nonzero']
        require(exceptional.failure() is None, 'equal-point control did not isolate guard')
    controls.extend(('regenerated_wrong_output', 'equal_point_isolated_guard'))
    return {'schema': 1, 'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'python': platform.python_version(), 'machine': platform.machine(), 'pinned_cpu': cpu,
            'field': F, 'integer_residual_absolute_bounds': bounds, 'ordered_fixtures': len(corpus),
            'fixture_sha256': hashlib.sha256(json.dumps(corpus, separators=(',', ':')).encode()).hexdigest(),
            'constraint_counts': counts, 'normalized_minus_fused_rows': {
                k: counts['normalized'][k]-counts['fused'][k] for k in ('multiplication', 'linear', 'total')},
            'thread_cpu_ns': timings, 'median_paired_thread_ns_saved': statistics.median(
                a-b for a, b in zip(timings['normalized'], timings['fused'])), 'controls': controls,
            'scope': 'One distinct-x affine join on supplied curve points. Counts include canonical words, distinctness, quotient bits and signed carries. CPU covers generic CPython R1CS replay with witnesses already built. The experiment does not measure a private proof or Bitcoin block validation.'}


if __name__ == '__main__':
    result = run()
    output = Path(__file__).resolve().parents[2] / 'benchmarks' / 'sr1_babybear_affine_join.json'
    with tempfile.NamedTemporaryFile('w', dir=output.parent, delete=False, encoding='utf-8') as tmp:
        temp_path = Path(tmp.name)
        try:
            json.dump(result, tmp, indent=2, allow_nan=False)
            tmp.write('\n')
            tmp.flush()
            os.fsync(tmp.fileno())
        except BaseException:
            temp_path.unlink(missing_ok=True)
            raise
    try:
        os.replace(temp_path, output)
    finally:
        temp_path.unlink(missing_ok=True)
    print(json.dumps(result, sort_keys=True))
