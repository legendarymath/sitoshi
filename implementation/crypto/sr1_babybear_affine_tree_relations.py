"""Clear-witness BabyBear constraint replay for a public-leaf secp256k1 tree.

Each nonexceptional affine join uses three signed integer identities. A single
bounded quotient per identity absorbs reduction modulo the curve prime. Two
backends check identical limb/carry witnesses. Only the schoolbook backend
needs an extra witness for individual limb products. This is a component
benchmark. The leaf lookup, HMAC circuit and proof system are outside it.
"""
import copy
import hashlib
import json
import os
import platform
import statistics
import time
from collections import Counter
from pathlib import Path

F = 2013265921
P = 2**256 - 2**32 - 977
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
W = 12
B = 1 << W
M = (256 + W - 1) // W
COLS = 2 * M - 1
BIAS = 1 << 18
PROFILES = ('schoolbook', 'evaluations')


def require(test, label):
    if not test:
        raise ValueError(label)


def digits(value, width, count):
    return [(value >> (i * width)) & ((1 << width) - 1) for i in range(count)]


PD = digits(P, W, M)
P2D = digits(P * P, W, COLS)


def convolution(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def evaluate(coeff, point):
    value = 0
    for term in reversed(coeff):
        value = (value * point + term) % F
    return value


class Rows:
    def __init__(self):
        self.count = Counter()

    def mul(self, label, a, b, c):
        self.count['mul/' + label] += 1
        require((a * b - c) % F == 0, label)

    def linear(self, label, residual):
        self.count['linear/' + label] += 1
        require(residual % F == 0, label)

    def word(self, bits, width):
        require(len(bits) == width, 'bit wire shape')
        for bit in bits:
            self.mul('boolean', bit, bit - 1, 0)
        return sum(bit << i for i, bit in enumerate(bits))


def gap_trace(bits):
    # A gap at a 1-bit of P survives exactly when every higher 0-bit
    # of P is also zero in x. The final sum is nonzero iff x < P.
    trace = []
    gap = 0
    for i, bit in enumerate(bits):
        if (P >> i) & 1:
            gap += 1 - bit
        else:
            gap *= 1 - bit
            trace.append(gap)
    return trace, gap


def coord_witness(x):
    bits = digits(x, 1, 256)
    trace, gap = gap_trace(bits)
    return bits, trace, pow(gap, -1, F) if gap else 0


def read_coord(witness, rows):
    bits, trace, inverse = witness
    rows.word(bits, 256)
    require(len(trace) == 256 - P.bit_count(), 'range trace shape')
    gap = 0
    pos = 0
    for i, bit in enumerate(bits):
        if (P >> i) & 1:
            gap += 1 - bit
        else:
            rows.mul('range_prefix', gap, 1 - bit, trace[pos])
            gap = trace[pos]
            pos += 1
    rows.mul('coordinate_range', gap, inverse, 1)
    # These limbs are fixed linear expressions in shared Boolean wires.
    return [sum(b << j for j, b in enumerate(bits[i:i + W])) for i in range(0, 256, W)]


def point_add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u:
        if (y + v) % P == 0:
            return None
        slope = 3 * x * x * pow(2 * y, -1, P) % P
    else:
        slope = (v - y) * pow((u - x) % P, -1, P) % P
    z = (slope * slope - x - u) % P
    return z, (slope * (x - z) - y) % P


def scalar_point(k):
    out = None
    base = G
    while k:
        if k & 1:
            out = point_add(out, base)
        base = point_add(base, base)
        k >>= 1
    return out


def coefficient_forms(left, right, out, slope):
    x, y = left
    u, v = right
    z, t = out
    return [(slope, [b-a for a, b in zip(x, u)], [a-b for a, b in zip(y, v)]),
            (slope, slope, [-a-b-c for a, b, c in zip(x, u, z)]),
            (slope, [a-b for a, b in zip(x, z)], [-a-b for a, b in zip(y, t)])]


def relation_witness(form, square):
    a, b, c = form
    av, bv, cv = (sum(v << (W*i) for i, v in enumerate(s)) for s in form)
    q, rem = divmod(av * bv + cv, P)
    require(rem == 0 and 0 <= q + P < 2**257, 'integer quotient')
    qbits = digits(q + P, 1, 257)
    qlimbs = digits(q + P, W, M)
    lhs = convolution(a, b)
    pq = convolution(PD, qlimbs)
    carry = 0
    carries = []
    for i in range(COLS):
        value = lhs[i] + (c[i] if i < M else 0) - pq[i] + P2D[i] + carry
        carry, low = divmod(value, B)
        require(low == 0 and -BIAS <= carry < BIAS, 'honest carry bound')
        if i + 1 < COLS:
            carries.append(digits(carry + BIAS, 1, 19))
    require(carry == 0, 'terminal carry')
    products = [(a[i] * b[j]) % F for i in range(M) for j in range(i if square else 0, M)]
    return {'quotient': qbits, 'carry': carries, 'products': products}


def check_relation(form, square, witness, rows, profile):
    a, b, c = form
    qbits = witness['quotient']
    rows.word(qbits, 257)
    q = [sum(v << j for j, v in enumerate(qbits[i:i+W])) for i in range(0, 257, W)]
    require(len(witness['carry']) == COLS - 1, 'carry shape')
    carry = [0] + [rows.word(v, 19) - BIAS for v in witness['carry']] + [0]
    # Only public constants multiply the quotient in this convolution.
    rhs = convolution(PD, q)
    for i in range(COLS):
        rhs[i] += B * carry[i+1] - carry[i] - P2D[i] - (c[i] if i < M else 0)
    if profile == 'evaluations':
        # Distinct public points determine a polynomial of degree <= COLS-1.
        for t in range(COLS):
            rows.mul('evaluation', evaluate(a, t), evaluate(b, t), evaluate(rhs, t))
    else:
        products = witness['products']
        expected = M * (M + 1) // 2 if square else M * M
        require(len(products) == expected, 'product wire shape')
        sums = [0] * COLS
        pos = 0
        for i in range(M):
            for j in range(i if square else 0, M):
                prod = products[pos]
                rows.mul('limb_product', a[i], b[j], prod)
                sums[i+j] += (2 if square and i != j else 1) * prod
                pos += 1
        for actual, target in zip(sums, rhs):
            rows.linear('column', actual - target)


def guard_witness(left, right):
    for i, (a, b) in enumerate(zip(left, right)):
        if a != b:
            invs = [0] * M
            vals = [0] * M
            invs[i] = pow((a-b) % F, -1, F)
            vals[i] = 1
            return invs, vals
    return [0] * M, [0] * M


def check_guard(left, right, guard, rows):
    invs, vals = guard
    require(len(invs) == len(vals) == M, 'guard shape')
    for a, b, inv, val in zip(left, right, invs, vals):
        rows.mul('unequal_x', a-b, inv, val)
    rows.linear('unequal_x_sum', sum(vals) - 1)


def make_tree():
    # Distinct synthetic leaves derived independently of the witness. The
    # fixture has four-bit nonzero digits and an ordinary affine join at every node.
    scalars = [(1 + hashlib.sha256(bytes([i])).digest()[0] % 15) << (4*i) for i in range(64)]
    leaves = [scalar_point(k) for k in scalars]
    root = scalar_point(sum(scalars) % ORDER)
    layer = leaves[:]
    levels = []
    while len(layer) > 1:
        nxt, joins = [], []
        for left, right in zip(layer[::2], layer[1::2]):
            x, y = left
            u, v = right
            require(x != u, 'fixture exceptional join')
            s = (v-y) * pow((u-x) % P, -1, P) % P
            out = point_add(left, right)
            ld, rd, od = [[digits(n, W, M) for n in pt] for pt in (left, right, out)]
            forms = coefficient_forms(ld, rd, od, digits(s, W, M))
            joins.append({'out': [coord_witness(n) for n in out], 'slope': coord_witness(s),
                          'guard': guard_witness(ld[0], rd[0]),
                          'relations': [relation_witness(f, i == 1) for i, f in enumerate(forms)]})
            nxt.append(out)
        levels.append(joins)
        layer = nxt
    require(layer == [root], 'independent scalar-to-root check')
    return leaves, root, levels


def replay(leaves, root, levels, profile):
    require(profile in PROFILES and len(leaves) == 64 and len(levels) == 6, 'profile or shape')
    rows = Rows()
    # Public leaves are trusted inputs to this component. The fixture builds
    # them as valid curve points. A private lookup circuit must bind them.
    layer = [[digits(n, W, M) for n in pt] for pt in leaves]
    for joins in levels:
        require(2 * len(joins) == len(layer), 'level shape')
        nxt = []
        for j, item in enumerate(joins):
            left, right = layer[2*j:2*j+2]
            require(len(item['out']) == 2 and len(item['relations']) == 3, 'join shape')
            out = [read_coord(v, rows) for v in item['out']]
            slope = read_coord(item['slope'], rows)
            check_guard(left[0], right[0], item['guard'], rows)
            forms = coefficient_forms(left, right, out, slope)
            for i, (form, witness) in enumerate(zip(forms, item['relations'])):
                check_relation(form, i == 1, witness, rows, profile)
            nxt.append(out)
        layer = nxt
    for got, public in zip(layer[0], root):
        for a, b in zip(got, digits(public, W, M)):
            rows.linear('public_root', a - b)
    return rows.count


def expect_reject(label, fn, expected):
    try:
        fn()
    except ValueError as err:
        require(str(err) in expected, label + ' wrong rejection: ' + str(err))
        return label
    raise AssertionError(label + ' accepted')


def controls(leaves, root, levels):
    rejected = []
    tiny = copy.deepcopy(levels[0][0])
    left, right = [[digits(n, W, M) for n in pt] for pt in leaves[:2]]
    out = [read_coord(v, Rows()) for v in tiny['out']]
    s = read_coord(tiny['slope'], Rows())
    form = coefficient_forms(left, right, out, s)[0]
    for profile in PROFILES:
        for key, idx in [('quotient', 0), ('carry', 1)]:
            w = copy.deepcopy(tiny['relations'][0])
            if key == 'carry':
                w[key][idx][0] ^= 1
            else:
                w[key][idx] ^= 1
            rejected.append(expect_reject(profile + '_' + key,
                lambda: check_relation(form, False, w, Rows(), profile), {'column', 'evaluation'}))
        rejected.append(expect_reject(profile + '_wrong_public_root',
            lambda: replay(leaves, (root[0] ^ 1, root[1]), levels, profile), {'public_root'}))
    w = copy.deepcopy(tiny['relations'][0])
    w['products'][0] ^= 1
    rejected.append(expect_reject('changed_schoolbook_wire',
        lambda: check_relation(form, False, w, Rows(), 'schoolbook'), {'limb_product'}))
    bad = coord_witness(P-1)
    bad[0][0] = 2
    rejected.append(expect_reject('nonboolean_coordinate', lambda: read_coord(bad, Rows()), {'boolean'}))
    for n in (P, P+1, 2**256-1):
        rejected.append(expect_reject('range_' + str(n-P), lambda: read_coord(coord_witness(n), Rows()), {'coordinate_range'}))
    for n in (0, 1, P-2, P-1):
        require(read_coord(coord_witness(n), Rows()) == digits(n, W, M), 'valid range boundary')
    rejected.append(expect_reject('identical_x', lambda: check_guard(left[0], left[0],
        guard_witness(left[0], left[0]), Rows()), {'unequal_x_sum'}))
    return rejected


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    # Bounds cover all range-checked witnesses, including false witnesses.
    # Product digits are signed differences or unsigned limbs. Linear terms
    # have at most three limbs. P^2 uses ordinary public radix digits.
    coeff_bound = 2*M*(B-1)**2 + 4*(B-1)
    residual_bound = coeff_bound + (B+1)*BIAS
    require(residual_bound < F and coeff_bound <= (B-1)*(BIAS-1), 'field lift bounds')
    require(P*P < B**COLS and 257 <= W*M and COLS < F, 'polynomial dimensions')
    leaves, root, levels = make_tree()
    rejected = controls(leaves, root, levels)
    samples = {p: [] for p in PROFILES}
    counts = {p: replay(leaves, root, levels, p) for p in PROFILES}
    for rep in range(5):
        for profile in (PROFILES if rep % 2 == 0 else PROFILES[::-1]):
            start = time.thread_time_ns()
            observed = replay(leaves, root, levels, profile)
            samples[profile].append(time.thread_time_ns() - start)
            require(observed == counts[profile], 'row-count drift')
    def total(profile, prefix):
        return sum(n for k, n in counts[profile].items() if k.startswith(prefix + '/'))
    saved = total('schoolbook', 'mul') - total('evaluations', 'mul')
    expected = 63 * (2*M*M + M*(M+1)//2 - 3*COLS)
    require(saved == expected and saved > 0, 'backend differential')
    print(json.dumps({'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
          'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
          'cpu': cpu, 'machine': platform.machine(), 'python': platform.python_version(),
          'leaves': len(leaves), 'joins_per_level': [len(x) for x in levels],
          'public_root_xy': [f'{v:064x}' for v in root], 'max_abs_integer_column_residual': residual_bound,
          'babybear_modulus': F, 'multiplication_rows_saved': saved, 'rejected_controls': rejected,
          'profiles': {p: {'row_counts': counts[p], 'multiplication_rows': total(p, 'mul'),
                            'linear_rows': total(p, 'linear'), 'thread_ns': samples[p],
                            'median_thread_ns': statistics.median(samples[p])} for p in PROFILES},
          'scope': 'Public valid leaf points through canonical public root. Counts expand products into scalar BabyBear constraints. Fixed linear expressions are inlined. Replay CPU includes Python row accounting. Private table lookup, scalar and HMAC linkage, proof serialization and proof verification are outside this experiment.'}, sort_keys=True))


if __name__ == '__main__':
    main()
