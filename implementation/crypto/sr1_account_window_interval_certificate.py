"""Compare fixed-base BIP-86 account-point lookup circuits. Standard library only.

Each node beginning at bit s represents 2**s * (bias + digit_block) * G.
The cost model charges secret-by-secret BabyBear products in a shared Boolean
monomial basis. Public linear maps, bit constraints, memory and point joins
are separate. The reported crossover is conditional on this lookup circuit.
"""

import hashlib
import hmac
import json
from fractions import Fraction

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
F = 2013265921


def check(condition, message):
    if not condition:
        raise ValueError(message)


def add(a, b):
    if a is None or b is None:
        return b if a is None else a
    x, y = a
    u, v = b
    if x == u:
        if (y + v) % P == 0:
            return None
        slope = 3 * x * x * pow(2 * y, -1, P) % P
    else:
        slope = (v - y) * pow(u - x, -1, P) % P
    z = (slope * slope - x - u) % P
    return z, (slope * (x - z) - y) % P


def mul(k):
    point = None
    for bit in bin(k)[2:]:
        point = add(point, point)
        if bit == '1':
            point = add(point, G)
    return point


def contains(residue, lo, hi, modulus):
    return (residue - lo) % modulus <= hi - lo


def difference_intervals(k, first, last):
    # For d=k*v+u, enumerate the image of k*v-u as at most three intervals.
    v0, u0 = divmod(first, k)
    v1, u1 = divmod(last, k)
    if v0 == v1:
        return [(k*v0-u1, k*v0-u0)]
    spans = [(k*v0-k+1, k*v0-u0), (k*v1-u1, k*v1)]
    if v0 + 1 < v1:
        spans.append((k*v0+1, k*(v1-1)))
    return spans


def equal_children(low_bias, bias, spans, modulus):
    # Child exponents in common units are low_bias+u and bias-low_bias+k*v.
    return any(contains(2*low_bias-bias, a, b, modulus) for a, b in spans)


def interval_controls():
    cases = 0
    for modulus in (17, 31, 67):
        for k in (2, 4, 8, 16):
            for first, last in ((0, 0), (1, k-1), (k-1, k), (1, modulus-1), (0, 2*modulus+3)):
                spans = difference_intervals(k, first, last)
                exact = {(k*(d//k)-d%k) % modulus for d in range(first, last+1)}
                for residue in range(modulus):
                    found = any(contains(residue, a, b, modulus) for a, b in spans)
                    check(found == (residue in exact), 'interval oracle disagrees with enumeration')
                cases += 1
    return cases


def schedule(width):
    starts = list(range(0, 256, width)) + [256]
    leaves, joins = [], []

    def visit(lo, hi, bias):
        start, end = starts[lo], starts[hi]
        size = 1 << (end-start)
        root = start == 0 and end == 256
        if not root:
            check(not contains(-bias, 0, size-1, N), f'infinite subtree at bits {start}..{end}')
        if hi-lo == 1:
            leaves.append((start, end-start, bias))
            return ('leaf', len(leaves)-1)
        mid = (lo+hi)//2
        k = 1 << (starts[mid]-start)
        high_size = size//k
        first, last = (1, N-1) if root else (0, size-1)
        spans = difference_intervals(k, first, last)
        k_inv = pow(k, -1, N)

        def split(low):
            high = (bias-low)*k_inv % N
            if contains(-low, 0, k-1, N) or contains(-high, 0, high_size-1, N):
                return None
            if equal_children(low, bias, spans, N):
                return None
            return high

        if root:
            # Put 2*low in the gap after the last complete high-digit band.
            # The exact signed-interval test below certifies this choice anew.
            last_high = (N-1)//k
            low = ((last_high-1)*k+2)//2
            high = split(low)
            check(high is not None, f'root bias failed for width {width}')
            check(equal_children(k//2, 0, spans, N), 'missed equality at d=k')
            check(split(0) is None, 'accepted a zero child')
        else:
            for counter in range(256):
                label = f'SR1/window-certificate/v1/{width}/{start}/{end}/{bias}/{counter}'
                low = int.from_bytes(hashlib.sha256(label.encode()).digest(), 'big') % N
                high = split(low)
                if high is not None:
                    break
            else:
                raise ValueError(f'no certified split at bits {start}..{end}')
        check((low+k*high-bias) % N == 0, 'child offsets change parent point')
        # Opposite children sum to infinity. The root domain excludes zero mod N,
        # and the entry check above excludes zero for every nonroot parent.
        left = visit(lo, mid, low)
        right = visit(mid, hi, high)
        joins.append((left, right))
        return ('join', len(joins)-1)

    top = visit(0, len(starts)-1, 0)
    return leaves, joins, top


def transform(rows, inverse):
    # Boolean-lattice Mobius transform, or its zeta inverse, over BabyBear.
    out = [row[:] for row in rows]
    step = 1
    while step < len(rows):
        for mask in range(len(rows)):
            if mask & step:
                a, b = out[mask], out[mask ^ step]
                if inverse:
                    out[mask] = [(x+y) % F for x, y in zip(a, b)]
                else:
                    out[mask] = [(x-y) % F for x, y in zip(a, b)]
        step *= 2
    return out


def coordinate_limbs(point):
    return [(coordinate >> shift) & 65535 for coordinate in point for shift in range(0, 256, 16)]


def lookup(start, bits, bias):
    stride = mul(1 << start)
    point = mul((bias << start) % N)
    table = []
    for _ in range(1 << bits):
        check(point is not None, 'infinite public table entry')
        table.append(point)
        point = add(point, stride)
    rows = [coordinate_limbs(p) for p in table]
    coefficients = transform(rows, inverse=False)
    check(transform(coefficients, inverse=True) == rows, 'public lookup reconstruction failed')
    # Each mask with two or more bits gets one product, shared by all 32 limbs.
    gates = [(m, m ^ (m & -m), m & -m) for m in range(1, len(rows)) if m & (m-1)]
    for digit in sorted({0, 1, len(rows)//3, len(rows)-1}):
        basis = [0]*len(rows)
        basis[0] = 1
        for i in range(bits):
            basis[1 << i] = (digit >> i) & 1
        for target, a, b in gates:
            basis[target] = basis[a]*basis[b] % F
        out = [sum(v*c for v, c in zip(basis, column)) % F for column in zip(*coefficients)]
        check(out == rows[digit], 'shared product circuit selected wrong coordinates')
    return table, len(gates)


def account_scalar(seed):
    digest = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    key = int.from_bytes(digest[:32], 'big')
    check(0 < key < N, 'invalid fixture master')
    for child in (86, 0, 0):
        payload = b'\x00' + key.to_bytes(32, 'big') + (child + (1 << 31)).to_bytes(4, 'big')
        digest = hmac.digest(digest[32:], payload, 'sha512')
        tweak = int.from_bytes(digest[:32], 'big')
        check(tweak < N, 'invalid fixture child tweak')
        key = (key + tweak) % N
        check(key != 0, 'invalid fixture child scalar')
    return key


def inspect(width, expected):
    leaves, joins, top = schedule(width)
    tables = []
    products = 0
    for start, bits, bias in leaves:
        table, cost = lookup(start, bits, bias)
        tables.append(table)
        products += cost
    for d, expected_point in expected.items():
        points = {('leaf', i): tables[i][(d >> s) & ((1 << bits)-1)]
                  for i, (s, bits, _) in enumerate(leaves)}
        for i, (left, right) in enumerate(joins):
            a, b = points[left], points[right]
            check(a[0] != b[0], 'exceptional affine join on fixture')
            points['join', i] = add(a, b)
        check(points[top] == expected_point, 'account point differs from scalar ladder')
    # Serialize actual fixed-width affine coordinates. These are public constants.
    raw = b''.join(x.to_bytes(32, 'big') + y.to_bytes(32, 'big') for t in tables for x, y in t)
    return {'width': width, 'windows': len(leaves), 'affine_joins': len(joins),
            'shared_secret_lookup_products': products, 'public_xy_table_bytes': len(raw),
            'table_sha256': hashlib.sha256(raw).hexdigest(), 'checked_scalars': len(expected)}


def main():
    controls = interval_controls()
    check(mul(N) is None and mul(N-1) == (G[0], P-G[1]), 'group reference check failed')
    scalars = {1, 2, N//2, N-2, N-1}
    for w in range(4, 9):
        windows = (256+w-1)//w
        k = 1 << ((windows//2)*w)
        for anchor in (k, ((N-1)//k)*k):
            scalars.update(d for d in (anchor-1, anchor, anchor+1) if 0 < d < N)
    for i in range(8):
        seed = hashlib.sha512(f'SR1 public BIP86 fixture {i}'.encode()).digest()
        scalars.add(account_scalar(seed))
    expected = {d: mul(d) for d in sorted(scalars)}
    rows = [inspect(w, expected) for w in range(4, 9)]
    base = rows[0]
    check((base['windows'], base['affine_joins']) == (64, 63), 'four-bit baseline mismatch')
    for row in rows[1:]:
        saved = base['affine_joins'] - row['affine_joins']
        extra = row['shared_secret_lookup_products'] - base['shared_secret_lookup_products']
        check(saved > 0 and extra > 0, 'unexpected tradeoff direction')
        row['joins_saved_vs_four_bits'] = saved
        row['extra_lookup_products'] = extra
        row['break_even_products_per_join'] = str(Fraction(extra, saved))
        row['minimum_integer_join_cost_for_strict_win'] = extra//saved + 1
    print(json.dumps({'status': 'PASS', 'interval_oracle_cases': controls, 'rows': rows,
                      'scope': 'Common per-join price; lookup circuit products and serialized public tables. Recovery witness bytes, compiled join cost and prover latency are unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
