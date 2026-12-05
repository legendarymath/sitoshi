"""Fixed-base account-point relation with an exceptional-case-free offset schedule.

At window i let W=16**i, l=k mod W, and A=(l+u[i])*G.
The selected public point is Q=(digit*W+u[i+1]-u[i])*G.
Addition telescopes to k*G. Set u[0..62]=16**i, u[63]=7*16**63+1,
and u[64]=0. At the last window equality of A and Q would require
k=2**256-2, outside the scalar range. Opposite points would require k=0
mod n. Z3 checks all windows directly, including the transition into u[63].

The verifier evaluates multiplication constraints over the secp256k1 base
field. Input bits, scalar bounds, table selection, and public output are
checked. This is a private-witness circuit replay, not a proof system.
"""
import hashlib
import hmac
import json
import os
import random
import statistics
import time
from pathlib import Path

import z3

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
WINDOWS = 64
U = [16**i for i in range(63)] + [7 * 16**63 + 1, 0]


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def add(a, b):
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
        slope = (v - y) * pow(u - x, -1, P) % P
    rx = (slope * slope - x - u) % P
    return rx, (slope * (x - rx) - y) % P


def multiply(k):
    k %= N
    out, step = None, G
    while k:
        if k & 1:
            out = add(out, step)
        step = add(step, step)
        k >>= 1
    return out


def prove_domain():
    for i in range(WINDOWS):
        w = 16**i
        lo, d, hi = z3.Ints('lo d hi')
        k = lo + w * (d + 16 * hi)
        a = lo + U[i]
        q = d * w + U[i+1] - U[i]
        s = z3.Solver()
        s.set(timeout=5000)
        s.add(lo >= 0, lo < w, d >= 0, d < 16, hi >= 0, k > 0, k < N)
        s.add(z3.Or(*[t % N == 0 for t in (a, q, a-q, a+q)]))
        result = s.check()
        require(result == z3.unsat, f'window {i}: {result}')
    # Positive controls for the same exceptional conditions at the last window.
    w = 16**63
    for k, equal in [(0, False), (N, False), (2**256-2, True)]:
        d, lo = divmod(k, w)
        a, q = lo + U[63], d*w - U[63]
        require((a-q if equal else a+q) % N == 0, 'exception control')


def make_tables():
    rows, coeffs = [], []
    for i in range(WINDOWS):
        step = multiply(16**i)
        point = multiply(U[i+1] - U[i])
        table = []
        for digit in range(16):
            require(point is not None, 'infinite table point')
            table.append(point)
            if digit < 15:
                point = add(point, step)
        rows.append(table)
        # Multilinear interpolation on the four digit bits, in subset order.
        coordinates = []
        for axis in range(2):
            col = [pt[axis] for pt in table]
            for bit in (1, 2, 4, 8):
                for mask in range(16):
                    if mask & bit:
                        col[mask] = (col[mask] - col[mask ^ bit]) % P
            coordinates.append(col)
        coeffs.append(coordinates)
    return rows, coeffs


def witness(k, tables, inverse_checks):
    bits = [(k >> i) & 1 for i in range(256)]
    values = list(bits)
    equal = 1
    for j in reversed(range(256)):
        if ((N-1) >> j) & 1:
            equal *= bits[j]
            values.append(equal)
    values.append(pow(k, -1, P))
    a = G
    for i, table in enumerate(tables):
        d = (k >> (4*i)) & 15
        for mask in range(1, 16):
            if mask.bit_count() > 1:
                values.append(int((d & mask) == mask))
        qx, qy = table[d]
        ax, ay = a
        inverse = pow((qx-ax) % P, -1, P)
        slope = (qy-ay)*inverse % P
        rx = (slope*slope-ax-qx) % P
        ry = (slope*(ax-rx)-ay) % P
        if inverse_checks:
            values.append(inverse)
        values.extend((slope, rx, ry))
        a = rx, ry
    return values


def verify(values, public_point, coeffs, inverse_checks):
    require(all(type(x) is int and 0 <= x < P for x in values), 'field encoding')
    it = iter(values)
    count = 0

    def read():
        try:
            return next(it)
        except StopIteration:
            raise ValueError('truncated witness') from None

    def mul(a, b, c):
        nonlocal count
        require((a*b-c) % P == 0, 'multiplication constraint')
        count += 1

    bits = [read() for _ in range(256)]
    for bit in bits:
        mul(bit, bit-1, 0)
    equal = 1
    for j in reversed(range(256)):
        if ((N-1) >> j) & 1:
            after = read()
            mul(equal, bits[j], after)
            equal = after
        else:
            mul(equal, bits[j], 0)
    packed = sum(v << j for j, v in enumerate(bits))
    mul(packed, read(), 1)
    a = G
    for i, (cx, cy) in enumerate(coeffs):
        terms = [1] + [0]*15
        for mask in range(1, 16):
            bit = mask & -mask
            digit_bit = bits[4*i + bit.bit_length()-1]
            if mask == bit:
                terms[mask] = digit_bit
            else:
                terms[mask] = read()
                mul(terms[mask ^ bit], digit_bit, terms[mask])
        qx = sum(v*c for v, c in zip(terms, cx)) % P
        qy = sum(v*c for v, c in zip(terms, cy)) % P
        ax, ay = a
        if inverse_checks:
            mul(qx-ax, read(), 1)
        slope, rx, ry = read(), read(), read()
        mul(slope, qx-ax, qy-ay)
        mul(slope, slope, ax+qx+rx)
        mul(slope, ax-rx, ay+ry)
        a = rx, ry
    require(next(it, None) is None, 'trailing witness')
    require(a == public_point, 'account key')
    return count


def bip86():
    phrase = ('abandon '*11 + 'about').encode()
    seed = hashlib.pbkdf2_hmac('sha512', phrase, b'mnemonic', 2048)
    master = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    k, chain = int.from_bytes(master[:32], 'big'), master[32:]
    require(0 < k < N, 'master scalar')
    account = None
    for depth, index in enumerate((2**31+86, 2**31, 2**31, 0, 0)):
        if index >= 2**31:
            data = b'\x00' + k.to_bytes(32, 'big')
        else:
            x, y = multiply(k)
            data = bytes([2+(y & 1)]) + x.to_bytes(32, 'big')
        mac = hmac.digest(chain, data + index.to_bytes(4, 'big'), 'sha512')
        tweak = int.from_bytes(mac[:32], 'big')
        require(tweak < N, 'invalid fixture tweak')
        k, chain = (k+tweak) % N, mac[32:]
        require(k != 0, 'invalid fixture child')
        if depth == 2:
            account = k
    expected = 'cc8a4bc64d897bddc5fbc2f670f7a8ba0b386779106cf1223c6fc5d7cd6fc115'
    require(f'{multiply(k)[0]:064x}' == expected, 'published BIP-86 receive key')
    return account, k, expected


def reject(fn):
    try:
        fn()
    except ValueError:
        return
    raise AssertionError('negative control accepted')


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    prove_domain()
    tables, coeffs = make_tables()
    account, receive, expected = bip86()
    w = 16**63
    rng = random.Random(0xB186)
    cases = {1, 2, 15, 16, 17, w-1, w, w+1, N-2, N-1, account, receive}
    cases.update(1 << j for j in range(0, 256, 4))
    cases.update(d*w + 1 for d in range(16))
    cases.update(rng.randrange(1, N) for _ in range(16))
    profiles = {}
    for k in sorted(cases):
        point = multiply(k)
        for guarded in (True, False):
            trace = witness(k, tables, guarded)
            counts = (verify(trace, point, coeffs, guarded), len(trace))
            require(profiles.setdefault(guarded, counts) == counts, 'variable shape')
    require(profiles[True][0]-profiles[False][0] == WINDOWS, 'row delta')
    require(profiles[True][1]-profiles[False][1] == WINDOWS, 'witness delta')
    point = multiply(account)
    traces = {g: witness(account, tables, g) for g in (True, False)}
    good = traces[False]
    for at in (0, 256, len(good)-4, len(good)-3, len(good)-2, len(good)-1):
        bad = good.copy()
        bad[at] = (bad[at]+1) % P
        reject(lambda: verify(bad, point, coeffs, False))
    reject(lambda: verify(good, (point[0], (-point[1]) % P), coeffs, False))
    reject(lambda: verify(good[:-1], point, coeffs, False))
    reject(lambda: verify(good+[0], point, coeffs, False))
    # Supply a self-consistent comparator witness for an out-of-range scalar.
    for invalid in (N, N+1, 2**256-2, 2**256-1, 0):
        bad = good.copy()
        bad[:256] = [(invalid >> j) & 1 for j in range(256)]
        pos, eq = 256, 1
        for j in reversed(range(256)):
            if ((N-1) >> j) & 1:
                eq *= bad[j]
                bad[pos] = eq
                pos += 1
        bad[pos] = pow(invalid, -1, P) if invalid % P else 0
        reject(lambda: verify(bad, point, coeffs, False))
    times = {True: [], False: []}
    for rep in range(12):
        for guarded in ((True, False) if rep % 2 == 0 else (False, True)):
            start = time.thread_time_ns()
            verify(traces[guarded], point, coeffs, guarded)
            times[guarded].append(time.thread_time_ns()-start)
    table_wire = b''.join(v.to_bytes(32, 'big') for table in tables for pt in table for v in pt)
    print(json.dumps({'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery', 'cpu': cpu, 'z3_version': z3.get_version_string(), 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'canonical_scalar_fixtures': len(cases), 'unsat_exception_queries': WINDOWS, 'exception_positive_controls': [str(x) for x in (0, N, 2**256-2)], 'bip86_receive_x': expected, 'public_table_bytes_xy': len(table_wire), 'public_table_sha256': hashlib.sha256(table_wire).hexdigest(), 'profiles': {('explicit_inverse' if g else 'offset_lemma'): {'multiplication_rows': profiles[g][0], 'private_field_elements': profiles[g][1], 'clear_replay_thread_ns': times[g]} for g in (True, False)}, 'paired_median_guarded_minus_offset_ns': statistics.median(a-b for a,b in zip(times[True], times[False])), 'scope': 'Matched four-bit fixed-base circuits over the secp256k1 base field. Table and output are public constants. The prover still computes slopes. Native BabyBear constraint counts, HMAC linkage, proof bytes, privacy and spend verification time are unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
