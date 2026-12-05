"""Compare unsigned and signed fixed-base coordinate lookups for SR-1.

Run with python3. All scalars here are public test fixtures. This is a circuit
cost model and reference evaluator, not a constant-time wallet implementation.
"""
import hashlib
import json


P = (1 << 256) - (1 << 32) - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
F = 2013265921
M = (1 << 256) - 1
LIMBS = 16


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
        slope = (v - y) * pow((u - x) % P, -1, P) % P
    z = (slope * slope - x - u) % P
    return z, (slope * (x - z) - y) % P


def mul(k, point):
    result = None
    while k:
        if k & 1:
            result = add(result, point)
        point = add(point, point)
        k >>= 1
    return result


def limbs(value):
    return tuple((value >> (16 * i)) & 65535 for i in range(LIMBS))


def unpack(words):
    assert all(0 <= v <= 65535 for v in words)
    return sum(v << (16 * i) for i, v in enumerate(words))


def coefficients(values, bits):
    # Boolean multilinear interpolation, with one vector of public coefficients
    # per square-free monomial. All coordinate limbs share the same monomials.
    rows = list(values)
    for bit in range(bits):
        flag = 1 << bit
        for mask in range(len(rows)):
            if mask & flag:
                rows[mask] = tuple((a - b) % F for a, b in zip(rows[mask], rows[mask ^ flag]))
    return rows


def lookup(digit, width, coeff):
    bits = width - 1
    negative = 1 - (digit >> bits)
    # Magnitude = 2*index + 1. Complement the low bits on negative digits.
    selectors = []
    for i in range(bits):
        bit = (digit >> i) & 1
        selectors.append(bit + negative - 2 * bit * negative)
    monomials = [1] * (1 << bits)
    products = bits
    for mask in range(1, len(monomials)):
        low = mask & -mask
        bit = selectors[low.bit_length() - 1]
        if mask == low:
            monomials[mask] = bit
        else:
            monomials[mask] = monomials[mask ^ low] * bit
            products += 1
    # Zero terms can be skipped in this public evaluator. The product count
    # above includes the full fixed graph for every digit.
    active = [row for row, use in zip(coeff, monomials) if use]
    values = [sum(column) % F for column in zip(*active)]
    y = [(a + negative * delta) % F for a, delta in zip(values[LIMBS:2 * LIMBS], values[2 * LIMBS:])]
    if bits:
        products += LIMBS  # With no index bits, every delta is public constant.
    return (unpack(values[:LIMBS]), unpack(y)), products


def make_table(step, width, digest):
    half = 1 << (width - 1)
    stride = add(step, step)
    point = step
    values = []
    for _ in range(half):
        x, y = point
        digest.update(x.to_bytes(32, 'big') + y.to_bytes(32, 'big'))
        positive = limbs(y)
        negative = limbs((-y) % P)
        values.append(limbs(x) + positive + tuple((b - a) % F for a, b in zip(positive, negative)))
        point = add(point, stride)
    coeff = coefficients(values, width - 1)
    # Independent digit-order oracle starts at -(2^width - 1)*step and
    # advances by 2*step. It does not use sign selection or interpolation.
    x, y = mul((1 << width) - 1, step)
    expected = (x, (-y) % P)
    decoded = []
    counts = set()
    for digit in range(2 * half):
        recovered, products = lookup(digit, width, coeff)
        assert recovered == expected, (width, digit)
        counts.add(products)
        decoded.append(recovered)
        expected = add(expected, stride)
    assert len(counts) == 1
    return decoded, counts.pop()


def split_tree(widths, start, end, spans):
    if end - start == 1:
        return start
    mid = (start + end) // 2
    left = split_tree(widths, start, mid, spans)
    right = split_tree(widths, mid, end, spans)
    if (start, end) != (0, len(widths)):
        span = sum(widths[start:end])
        # After removing the common power of two, the left coefficient is
        # odd and the right is even. Their sum and difference are nonzero
        # integers of magnitude <= 2^span-1. Neither vanishes modulo N.
        assert (1 << span) - 1 < N
        spans.append(span)
    return left, right


def evaluate(node, leaves):
    if isinstance(node, int):
        return leaves[node]
    left, right = (evaluate(child, leaves) for child in node)
    assert left is not None and right is not None and left[0] != right[0]
    return add(left, right)


def inspect(width, half_g, correction):
    starts = list(range(0, 256, width))
    widths = [min(width, 256 - start) for start in starts]
    digest = hashlib.sha256()
    tables = []
    signed_products = 0
    step = half_g
    for local_width in widths:
        table, cost = make_table(step, local_width, digest)
        tables.append(table)
        signed_products += cost
        for _ in range(local_width):
            step = add(step, step)
    proper_spans = []
    root = split_tree(widths, 0, len(widths), proper_spans)
    low_bits = sum(widths[:len(widths) // 2])
    flip_high = M ^ ((1 << low_bits) - 1)
    # With H=G/2, the raw root is (2*s-M)*H. A root difference
    # replaces s by s XOR flip_high. On [0,M], 2*r-M is odd and
    # lies in [-M,M], so its only multiples of N are -N and +N.
    assert N < M < 2 * N and N & 1 and M & 1
    candidates = {(M - N) // 2, (M + N) // 2}
    valid = lambda s: 0 < s < N
    inverse_at = {s for s in candidates if valid(s)}
    double_at = {s ^ flip_high for s in candidates if valid(s ^ flip_high)}
    # Raw root equals correction iff s = M mod N. It is opposite the
    # correction iff s = 0 mod N, outside the account scalar domain.
    correction_double = M % N
    special = inverse_at | double_at | {correction_double}
    fixtures = {1, 2, N - 2, N - 1}
    for s in special:
        fixtures.update(t for t in (s - 1, s, s + 1) if valid(t))
    for i in range(24):
        seed = hashlib.sha256(('sr1-signed-window/%d' % i).encode()).digest()
        fixtures.add(1 + int.from_bytes(seed, 'big') % (N - 1))
    for scalar in sorted(fixtures):
        leaves = [table[(scalar >> start) & ((1 << w) - 1)] for table, start, w in zip(tables, starts, widths)]
        left, right = (evaluate(child, leaves) for child in root)
        same_x = left[0] == right[0]
        assert (same_x and left == right) == (scalar in double_at)
        assert (same_x and left != right) == (scalar in inverse_at)
        raw = add(left, right)
        assert (raw is None) == (scalar in inverse_at)
        assert (raw == correction) == (scalar == correction_double)
        assert add(raw, correction) == mul(scalar, G)
    unsigned_products = sum((1 << w) - 1 - w for w in widths)
    full_entries = sum(map(len, tables))
    return dict(width=width, windows=len(widths), signed_lookup_products=signed_products,
                t1284_lookup_products=unsigned_products,
                lookup_products_saved=unsigned_products - signed_products,
                raw_unsigned_public_xy_bytes=64 * full_entries,
                raw_signed_public_xy_bytes=64 * (full_entries // 2),
                signed_public_xy_sha256=digest.hexdigest(), exhaustive_digits_checked=full_entries,
                ordinary_interior_joins=len(widths) - 2, exceptional_capable_final_operations=2,
                max_proper_join_span_bits=max(proper_spans), scalar_fixtures=len(fixtures),
                root_inverse_at=sorted(hex(s) for s in inverse_at),
                root_double_at=sorted(hex(s) for s in double_at),
                correction_double_at=hex(correction_double))


def main():
    half_g = mul((N + 1) // 2, G)
    assert add(half_g, half_g) == G
    correction = mul(M % N, half_g)
    rows = [inspect(w, half_g, correction) for w in range(4, 9)]
    assert [r['t1284_lookup_products'] for r in rows] == [704, 1326, 2405, 4331, 7904]
    assert rows[0]['lookup_products_saved'] < 0 < rows[-1]['lookup_products_saved']
    print(json.dumps(dict(status='PASS', rows=rows,
        comparison='At equal width, a strict win requires the two final operations together to cost less than one ordinary join plus the lookup products saved.',
        scope='Counts secret-secret BabyBear lookup products with Boolean scalar bits supplied. Public bytes encode raw affine points. AIR costs of exceptional cases, compiled constants, proof bytes and latency are unmeasured.'), sort_keys=True))


if __name__ == '__main__':
    main()
