"""Fixed eight-bit account-key circuit. Run with python3 and no dependencies.

Inputs are the existing 256 Boolean little-endian bits of a scalar in [1,N).
Both preconditions belong to the enclosing scalar circuit. For a public scalar e,
HammingDistance(bits,e) is a linear form in those bits with integer value 0..256.
Over BabyBear its zero indicator f has just two constraints: d*f=0, d*u=1-f.
For matching e, replace the low bit by its complement. For other inputs preserve
it. The new low bit and the final per-limb coordinate corrections are linear
forms in the flags: their coefficients depend only on public exceptional scalars.
No flag, distance, inverse witness or remapped point is a public output.

This measures the extra scalar-routing constraints. It does not price the curve
joins, implement a zero-knowledge transcript or establish full recovery cost.
"""
import hashlib
import json

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
F = 2013265921
B = 1 << 128
T = (1 << 256) - 1
HALF = (N + 1) // 2
TURN1287 = {
    'root_double': [0x5D576E7357A4501DDFE92F46681B20A0],
    'root_inverse': [0xA2A8918CA85BAFE22016D0B997E4DF5F],
    'correction_double': [0x14551231950B75FC4402DA1732FC9BEBE],
}


def exceptions(base, order):
    # k=a+base*b. Child exponents relative to G/2 are L=2a-(base-1)
    # and R=base*(2b-(base-1)). L=R iff a-base*b has this residue.
    total = base*base - 1
    half = (order + 1) // 2
    residue = (-(base-1)**2 * half) % order
    lo, hi = -base*(base-1), base-1
    first = -((residue-lo)//order)
    last = (hi-residue)//order
    doubles = []
    for j in range(first, last+1):
        diff = residue + j*order
        a = diff % base
        b = (a-diff)//base
        k = a + base*b
        if 0 <= b < base and 1 <= k < order:
            doubles.append(k)
    # L+R=2k-total. The correction exponent is total. Cancellation
    # against the correction requires k=0, outside the scalar domain.
    return {'root_double': sorted(doubles),
            'root_inverse': [k for k in [(total*half) % order] if k],
            'correction_double': [k for k in [total % order] if k]}


def check_small_orders():
    for base, order in [(8, 59), (16, 251), (16, 239), (32, 1019)]:
        direct = {name: [] for name in TURN1287}
        for k in range(1, order):
            b, a = divmod(k, base)
            left = 2*a-(base-1)
            right = base*(2*b-(base-1))
            for name, residual in [('root_double', left-right),
                                   ('root_inverse', left+right),
                                   ('correction_double', left+right-(base*base-1))]:
                if residual % order == 0:
                    direct[name].append(k)
        assert direct == exceptions(base, order)


def oracle(k):
    # Independent left-to-right Jacobian ladder with mixed addition of G.
    x, y, z = 0, 1, 0
    for bit in bin(k % N)[2:]:
        if z:
            s = 4*x*y*y % P
            m = 3*x*x % P
            nx = (m*m-2*s) % P
            x, y, z = nx, (m*(s-nx)-8*pow(y, 4, P)) % P, 2*y*z % P
        if bit == '1':
            if not z:
                x, y, z = G[0], G[1], 1
                continue
            h = (G[0]*z*z-x) % P
            r = (G[1]*z*z*z-y) % P
            # At an addition the doubled positive prefix is below N and
            # even. It cannot equal 1 or N-1 for an odd result below N.
            assert h
            hh = h*h % P
            v = x*hh % P
            nx = (r*r-h*hh-2*v) % P
            x, y, z = nx, (r*(v-nx)-y*h*hh) % P, z*h % P
    if not z:
        return None
    iz = pow(z, P-2, P)
    return x*iz*iz % P, y*pow(iz, 3, P) % P


def ordinary(left, right):
    x, y = left
    u, v = right
    dx = (u-x) % P
    assert dx, 'exception in the ordinary-addition path'
    m = (v-y)*pow(dx, P-2, P) % P
    out_x = (m*m-x-u) % P
    out_y = (m*(x-out_x)-y) % P
    assert (m*dx-v+y) % P == 0
    return out_x, out_y


def public_tables():
    tables = []
    for i in range(32):
        unit = HALF * (1 << (8*i)) % N
        two = oracle(2*unit)
        row = [oracle(unit)]
        for _ in range(127):
            row.append(ordinary(row[-1], two))
        assert row[-1] == oracle(255*unit)
        tables.append(row)
    return tables


def proper_join_certificate():
    # Divide out the common power of 256. Lower and upper child
    # exponents have opposite parity. Their sum and difference have
    # magnitude at most 256**span-1. Every proper span fits below N.
    for span in [2, 4, 8, 16]:
        cut = 256**(span//2)
        lower_max = cut-1
        upper_max = cut*(cut-1)
        assert cut % 2 == 0 and lower_max+upper_max == 256**span-1 < N
    assert all(0 < d < N for d in range(1, 256, 2))
    assert T % N != 0


def signed_path(k, tables, correction):
    leaves = []
    for i, row in enumerate(tables):
        digit = 2*((k >> (8*i)) & 255)-255
        x, y = row[(abs(digit)-1)//2]
        leaves.append((x, y if digit > 0 else (-y) % P))
    count = 0
    while len(leaves) > 1:
        count += len(leaves)//2
        leaves = [ordinary(leaves[i], leaves[i+1]) for i in range(0, len(leaves), 2)]
    return ordinary(leaves[0], correction), count+1


def constraints_hold(distance, flag, inverse):
    return (distance*flag) % F == 0 and (distance*inverse-1+flag) % F == 0


def route(k, special):
    bits = [(k >> i) & 1 for i in range(256)]
    flags = []
    for e in special:
        d = sum(1-bit if (e >> i) & 1 else bit for i, bit in enumerate(bits))
        assert 0 <= d <= 256 < F
        flag = int(d == 0)
        inv = pow(d, F-2, F)
        assert constraints_hold(d, flag, inv)
        assert not constraints_hold(d, 1-flag, inv)
        if d:
            assert not constraints_hold(d, flag, (inv+1) % F)
        flags.append(flag)
    low = (bits[0] + sum(f*(1-2*(e & 1)) for f, e in zip(flags, special))) % F
    assert low in (0, 1)
    return k-bits[0]+low, flags


def limbs(point):
    return [(coord >> (16*i)) & 65535 for coord in point for i in range(16)]


def main():
    check_small_orders()
    proper_join_certificate()
    derived = exceptions(B, N)
    assert derived == TURN1287
    special = sorted(k for values in derived.values() for k in values)
    assert len(set(special)) == len(special) == 3
    assert all(1 <= (k ^ 1) < N and (k ^ 1) not in special for k in special)
    tables = public_tables()
    correction = oracle(T*HALF)
    deltas = []
    for e in special:
        before, after = limbs(oracle(e ^ 1)), limbs(oracle(e))
        deltas.append([(b-a) % F for a, b in zip(before, after)])
    fixtures = {1, 2, N-2, N-1, B-1, B, B+1}
    for e in special:
        fixtures.update(range(e-2, e+3))
    for i in range(64):
        digest = hashlib.sha256(b'SR1/remap8/' + bytes([i])).digest()
        fixtures.add(1 + int.from_bytes(digest, 'big') % (N-1))
    hits = [0]*len(special)
    for k in sorted(fixtures):
        routed, flags = route(k, special)
        assert routed == (k ^ 1 if k in special else k)
        assert 1 <= routed < N and routed not in special
        point, joins = signed_path(routed, tables, correction)
        assert joins == 32 and point == oracle(routed)
        raw = limbs(point)
        out = [(v+sum(f*delta[j] for f, delta in zip(flags, deltas))) % F
               for j, v in enumerate(raw)]
        expected = limbs(oracle(k))
        assert out == expected and all(v < 65536 for v in out)
        if k in special:
            assert raw != expected
        hits = [a+b for a, b in zip(hits, flags)]
    assert hits == [1, 1, 1]
    print(json.dumps({'status': 'PASS', 'width': 8, 'exceptions': derived,
                      'scalar_fixtures': len(fixtures), 'private_flag_hits': hits,
                      'routing_products': 2*len(special), 'ordinary_joins': joins,
                      'turn1287_lookup_products': 4576,
                      'lookup_plus_routing_products': 4576+2*len(special),
                      'scope': 'Boolean valid scalar supplied. Coordinate repair uses public linear forms. Curve arithmetic, bit validation, prover time and proof bytes excluded.'}, sort_keys=True))


if __name__ == '__main__':
    main()
