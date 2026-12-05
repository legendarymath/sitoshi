"""Certify a fixed affine addition tree for canonical secp256k1 account scalars.

A node covering w consecutive hex digits from position i represents
(offset + 16**i * u)G, where 0 <= u < 16**w. Child offsets sum to the
parent offset modulo the group order. Only the root restricts u to a
canonical nonzero scalar. All arithmetic here uses public constants or
synthetic fixtures. Run with ordinary Python 3.8+.
"""
import hashlib
import json
from pathlib import Path


N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
DOMAIN = b'Sitoshi/SR1/affine-account-table/v1\x00'
ROOT = (0, 64)


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def residues(target, low, high, modulus):
    return range(low + (target - low) % modulus, high + 1, modulus)


def exceptional_blocks(order, scale, radix, left, right):
    """Return every packed block a + radix*b with equal or inverse children."""
    inverse_scale = pow(scale, -1, order)
    high = radix * radix - 1
    opposite = list(residues(-(left + right) * inverse_scale, 0, high, order))
    equal = []
    # a - radix*b ranges over a contiguous interval, with unique decoding.
    for delta in residues((right - left) * inverse_scale,
                          -radix * (radix - 1), radix - 1, order):
        a = delta % radix
        b = (a - delta) // radix
        equal.append(a + radix * b)
    return sorted(equal), opposite


def check_enumerator():
    cases = 0
    for order in (7, 17):
        for radix in (2, 4, 8):
            for scale in (1, 3, 5):
                for left in range(order):
                    for right in range(order):
                        same, opposite = [], []
                        for u in range(radix * radix):
                            a, b = u % radix, u // radix
                            x = (left + scale * a) % order
                            y = (right + scale * radix * b) % order
                            if x == y:
                                same.append(u)
                            if (x + y) % order == 0:
                                opposite.append(u)
                        require(exceptional_blocks(order, scale, radix, left, right)
                                == (same, opposite), 'small-group enumeration mismatch')
                        cases += 1
    return cases


def make_offsets():
    offsets = {ROOT: 0}
    def split(start, width):
        if width == 1:
            return
        half = width // 2
        if (start, width) == ROOT:
            # At raw scalar N+1 the two children both equal (1/2)G.
            low = (N + 1) % (16 ** half)
            left = (pow(2, -1, N) - low) % N
        else:
            seed = DOMAIN + bytes((start, width))
            left = int.from_bytes(hashlib.sha256(seed).digest(), 'big') % N
        offsets[start, half] = left
        offsets[start + half, half] = (offsets[start, width] - left) % N
        split(start, half)
        split(start + half, half)
    split(*ROOT)
    return offsets


def certify(offsets):
    require(offsets[ROOT] == 0, 'nonzero output offset')
    raw_root = None
    joins = 0
    for (start, width), offset in sorted(offsets.items()):
        scale = 16 ** start
        is_root = (start, width) == ROOT
        low, high = (1, N - 1) if is_root else (0, 16 ** width - 1)
        zeros = residues(-offset * pow(scale, -1, N), low, high, N)
        require(not zeros, ('infinity', start, width, zeros.start))
        if width == 1:
            continue
        joins += 1
        half = width // 2
        left, right = offsets[start, half], offsets[start + half, half]
        require((left + right) % N == offset, ('offset sum', start, width))
        same, opposite = exceptional_blocks(N, scale, 16 ** half, left, right)
        if is_root:
            raw_root = (same, opposite)
        for kind, blocks in [('equal', same), ('opposite', opposite)]:
            for block in blocks:
                require(not low <= block <= high, (kind, start, width, block))
    require(len(offsets) == 127 and joins == 63, 'tree shape')
    require(raw_root == ([N + 1], [0, N]), ('raw root exceptional scalars', raw_root))
    return joins


def ec_add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u:
        if (y + v) % P == 0:
            return None
        slope = 3 * x * x * pow(2 * y, -1, P)
    else:
        slope = (v - y) * pow(u - x, -1, P)
    z = (slope * slope - x - u) % P
    return z, (slope * (x - z) - y) % P


def multiply(k, base):
    acc = None
    while k:
        if k & 1:
            acc = ec_add(acc, base)
        base = ec_add(base, base)
        k >>= 1
    return acc


def make_point_table(offsets):
    table = []
    digest = hashlib.sha256()
    step = G
    for i in range(64):
        point = multiply(offsets[i, 1], G)
        row = []
        for digit in range(16):
            require(point is not None, ('infinite table entry', i, digit))
            x, y = point
            require((y*y - x*x*x - 7) % P == 0, 'off-curve table entry')
            digest.update(bytes((2 + (y & 1),)) + x.to_bytes(32, 'big'))
            row.append(point)
            point = ec_add(point, step)
        table.append(row)
        step = multiply(16, step)
    return table, digest.hexdigest()


def evaluate(table, scalar):
    require(1 <= scalar < N, 'noncanonical account scalar')
    points = [row[(scalar >> (4 * i)) & 15] for i, row in enumerate(table)]
    while len(points) > 1:
        parents = []
        for left, right in zip(points[::2], points[1::2]):
            require(left[0] != right[0], 'exceptional affine join')
            parents.append(ec_add(left, right))
        points = parents
    return points[0]


def check_controls(offsets):
    # Move the root doubling to canonical scalar 1 while preserving its offset sum.
    half_order = pow(2, -1, N)
    left = (half_order - 1) % N
    equal, _ = exceptional_blocks(N, 1, 16 ** 32, left, -left % N)
    require(1 in equal, 'missed legal scalar with root doubling')
    # Move the first leaf to infinity and compensate at its sibling.
    bad = dict(offsets)
    bad[0, 1], bad[1, 1] = 0, offsets[0, 2]
    try:
        certify(bad)
    except ValueError as error:
        require(error.args[0] == ('infinity', 0, 1, 0), 'wrong leaf rejection')
    else:
        raise ValueError('accepted infinite leaf')


def main():
    toy_cases = check_enumerator()
    offsets = make_offsets()
    joins = certify(offsets)
    check_controls(offsets)
    table, table_hash = make_point_table(offsets)
    split = 1 << 128
    scalars = {1, 2, N - 2, N - 1, split - 1, split, split + 1,
               (N // split) * split - 1, (N // split) * split}
    for i in range(32):
        h = hashlib.sha256(DOMAIN + b'fixture' + bytes((i,))).digest()
        scalars.add(1 + int.from_bytes(h, 'big') % (N - 1))
    for scalar in sorted(scalars):
        require(evaluate(table, scalar) == multiply(scalar, G), 'account point mismatch')
    for scalar in (0, N, N + 1, (1 << 256) - 1):
        try:
            evaluate(table, scalar)
        except ValueError as error:
            require(error.args == ('noncanonical account scalar',), 'wrong input rejection')
        else:
            raise ValueError('accepted invalid secret scalar')
    print(json.dumps({'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
          'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
          'compressed_table_sha256_window_then_digit': table_hash,
          'covered_scalar_count': str(N - 1), 'ordinary_joins_per_scalar': joins,
          'nodes_checked_for_infinity': len(offsets), 'small_group_cases': toy_cases,
          'curve_replay_fixtures': len(scalars), 'raw_root_doubling': ['n+1'],
          'raw_root_inverse': ['0', 'n'], 'canonical_exception_count': 0,
          'scope': 'Public fixed table and affine denominators. The circuit must bind the table, enforce canonical scalar digits and constrain each curve equation. Seed authentication, transcript privacy, proof bytes and release approval remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
