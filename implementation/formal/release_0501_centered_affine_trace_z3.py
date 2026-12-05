"""Check the fixed-base secp256k1 trace used by a candidate BIP-86 prover.

The circuit input is a canonical nonzero scalar represented by bounded limbs.
All scalar binding equations below are integer equations with bounded lifts.
The three equations for each affine addition are in the secp256k1 base field.
"""
import ctypes as ct
import ctypes.util
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
C = (N - 1) // 2
D = 2**255 - 1
SHIFT = 2**255 - C
R = 2**50
GOLD = 2**64 - 2**32 + 1
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
MARKER = '= BIP-86 recovery with a centered affine trace'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def prove():
    results = {}

    def check(name, expected, *claims):
        solver = z3.Solver()
        solver.set(timeout=15000)
        solver.add(*claims)
        outcome = str(solver.check())
        if outcome != expected:
            raise RuntimeError(f'{name}: {outcome}, expected {expected}')
        results[name] = outcome

    k, e, u, low = z3.Ints('k even_flag packed_digits low')
    # k = 2*q + 1 + e, so adjacent odd and even scalars share their low part.
    q = z3.Int('pair_index')
    domain = [k >= 1, k < N, e >= 0, e <= 1, k == 2*q + 1 + e,
              u == q + SHIFT//2, low == 2*u - D]
    assert N == 2*C + 1 and C % 2 == 0 and SHIFT % 2 == 0
    check('canonical_scalar_has_bounded_encoding', 'unsat', *domain,
          z3.Or(u < 0, u >= 2**255, low <= -C, low >= C,
                low + C + e != k, low % 2 != 1))
    other_u, other_e = z3.Ints('other_packed other_flag')
    check('binding_has_unique_encoding', 'unsat', *domain,
          other_e >= 0, other_e <= 1, 2*other_u + 1 + other_e == k + SHIFT,
          z3.Or(other_u != u, other_e != e))

    # Scalar multiples with the same x are equal up to sign modulo N.
    # Test the full prefix interval, which contains every reachable prefix.
    a, d = z3.Ints('prefix digit')
    for j in range(1, 51):
        scale = 32**j
        b = d*scale
        bounds = [a >= 1-scale, a <= scale-1, a % 2 == 1,
                  d >= -31, d <= 31, d % 2 == 1]
        # Both absolute sums are below N, so equality modulo N reduces to zero.
        check(f'window_{j}_invalid_affine_operands', 'unsat', *bounds,
              z3.Or(a == 0, b == 0, a == b, a == -b,
                    z3.Abs(a-b) >= N, z3.Abs(a+b) >= N))
    check('last_addition_has_finite_distinct_x_operands', 'unsat', *domain,
          z3.Or(low == 0, low == C+e, low == -(C+e),
                z3.Abs(low-(C+e)) >= N, z3.Abs(low+C+e) >= N))
    # A power-of-two center really can require doubling at a valid scalar.
    naive = 2**255
    check('power_of_two_center_doubling_control', 'sat', k == 2**256-N,
          k >= 1, k < N, k-naive == naive-N)

    ui, ki, si, bias, cin, cout = z3.Ints('ui ki shift_digit bias cin cout')
    bounds = [ui >= 0, ui < R, ki >= 0, ki < R, si >= 0, si < R,
              bias >= 0, bias <= 2, cin >= -2, cin <= 2]
    local = 2*ui + bias - ki - si + cin
    check('exact_next_carry_in_range', 'unsat', *bounds, local == R*cout,
          z3.Or(cout < -2, cout > 2))
    check('bounded_limb_equation_has_no_field_alias', 'unsat', *bounds,
          cout >= -2, cout <= 2, z3.Abs(local-R*cout) >= GOLD)
    # Sum the six equations with radix weights. The boundary carries are zero.
    us, ks = [[z3.Int(f'{prefix}{i}') for i in range(6)] for prefix in ('u', 'k')]
    carry = [0] + [z3.Int(f'carry{i}') for i in range(1, 6)] + [0]
    rows = [2*us[i] + (1+e if i == 0 else 0) - ks[i] - (SHIFT//R**i % R)
            + carry[i] == R*carry[i+1] for i in range(6)]
    check('six_rows_bind_the_whole_scalar', 'unsat', *rows,
          sum((2*us[i]-ks[i])*R**i for i in range(6)) + 1 + e != SHIFT)
    return results


def neg(point):
    return point[0], -point[1] % P


def double(point):
    x, y = point
    slope = 3*x*x*pow(2*y, -1, P) % P
    xx = (slope*slope-2*x) % P
    return xx, (slope*(x-xx)-y) % P


def equations(left, right, out, slope):
    x, y = left
    xx, yy = right
    ox, oy = out
    return ((slope*(xx-x)-(yy-y)) % P,
            (slope*slope-x-xx-ox) % P,
            (slope*(x-ox)-y-oy) % P)


def addition(left, right):
    x, y = left
    xx, yy = right
    assert x != xx
    slope = (yy-y)*pow(xx-x, -1, P) % P
    ox = (slope*slope-x-xx) % P
    return (ox, (slope*(x-ox)-y) % P), slope


class OpenSSL:
    def __init__(self):
        self.lib = ct.CDLL(ctypes.util.find_library('crypto') or 'libcrypto.so')
        ptr, integer, size = ct.c_void_p, ct.c_int, ct.c_size_t
        signatures = {
            'OBJ_txt2nid': (integer, [ct.c_char_p]),
            'EC_GROUP_new_by_curve_name': (ptr, [integer]), 'EC_GROUP_free': (None, [ptr]),
            'EC_POINT_new': (ptr, [ptr]), 'EC_POINT_free': (None, [ptr]),
            'BN_bin2bn': (ptr, [ct.c_char_p, integer, ptr]), 'BN_free': (None, [ptr]),
            'EC_POINT_mul': (integer, [ptr, ptr, ptr, ptr, ptr, ptr]),
            'EC_POINT_point2oct': (size, [ptr, ptr, integer, ptr, size, ptr])}
        for name, (result, args) in signatures.items():
            fn = getattr(self.lib, name)
            fn.restype, fn.argtypes = result, args
        self.group = self.lib.EC_GROUP_new_by_curve_name(self.lib.OBJ_txt2nid(b'secp256k1'))
        if not self.group:
            raise RuntimeError('OpenSSL secp256k1 group unavailable')

    def point(self, scalar):
        lib = self.lib
        number = lib.BN_bin2bn(scalar.to_bytes(32, 'big'), 32, None)
        point = lib.EC_POINT_new(self.group)
        try:
            if not number or not point or lib.EC_POINT_mul(self.group, point, number, None, None, None) != 1:
                raise RuntimeError('OpenSSL generator multiplication failed')
            buf = ct.create_string_buffer(65)
            if lib.EC_POINT_point2oct(self.group, point, 4, buf, 65, None) != 65:
                raise RuntimeError('OpenSSL affine serialization failed')
            data = buf.raw
            assert data[0] == 4
            return int.from_bytes(data[1:33], 'big'), int.from_bytes(data[33:], 'big')
        finally:
            lib.BN_free(number)
            lib.EC_POINT_free(point)

    def close(self):
        self.lib.EC_GROUP_free(self.group)


def tables(oracle):
    rows = []
    base = G
    for j in range(51):
        step = double(base)
        row = [base]
        for _ in range(15):
            row.append(addition(row[-1], step)[0])
        for i, point in enumerate(row):
            assert point == oracle.point((2*i+1)*32**j)
        rows.append(row)
        for _ in range(5):
            base = double(base)
    return rows


def scalar_trace(k, rows, center):
    assert 1 <= k < N
    q, e = divmod(k-1, 2)
    u = q + SHIFT//2
    assert 0 <= u < 2**255
    carry = 0
    for i in range(6):
        local = 2*(u//R**i % R) - (k//R**i % R) - (SHIFT//R**i % R) + carry
        if i == 0:
            local += 1+e
        carry, remainder = divmod(local, R)
        assert remainder == 0 and -2 <= carry <= 2
    assert carry == 0
    points = []
    for j, row in enumerate(rows):
        digit = 2*((u >> (5*j)) & 31)-31
        point = row[(abs(digit)-1)//2]
        points.append(point if digit > 0 else neg(point))
    points.append(neg(center) if e else center)
    acc = points[0]
    for right in points[1:]:
        out, slope = addition(acc, right)
        assert equations(acc, right, out, slope) == (0, 0, 0)
        assert equations(acc, right, out, (slope+1) % P)[0] != 0
        assert equations(acc, right, ((out[0]+1) % P, out[1]), slope)[1] != 0
        assert equations(acc, right, (out[0], (out[1]+1) % P), slope)[2] != 0
        acc = out
    return acc


def replay():
    sources = {
        'implementation/formal/release_pq_frame_overhead_z3.py': '659a3d8f684d486920280bc16adb2e7f510f1d032ba6af140955db4fbd1e9609',
        'implementation/formal/release_ots_key_reference_scope_z3.py': '4a9ba71a4a8146e6f44bab18ebb4574f56d7a5ecc647607b735f1072164bb247',
        'implementation/crypto/bip86_signed_digit_limb_lookup.py': '6f4b678c26626660b68084034efbd8373b986a948a05466824301b13691e3628'}
    for rel, digest in sources.items():
        assert sha(ROOT/rel) == digest, rel
        run = subprocess.run([sys.executable, str(ROOT/rel)], cwd=ROOT, check=True,
                             stdout=subprocess.PIPE, text=True, timeout=180)
        if 'bip86_signed_digit' in rel:
            result = json.loads(run.stdout.strip().splitlines()[-1])
            assert result['status'] == 'PASS'
            assert result['checked_mode_window_digit_cases'] == 4896
            assert result['totals_including_digit_booleanity'] == {'ordinary': 868, 'shifted': 817, 'signed': 666}
    return sources


def archive(count):
    path = ROOT/'specs/drafts/SIT-BIP-0001.typ'
    original = path.read_bytes()
    section = f'''{MARKER}

For a canonical nonzero secp256k1 scalar k and group order n, choose the center c = (n − 1)/2 for odd k and c + 1 for even k, where c denotes the lower center. The two center points have the same x coordinate and opposite y coordinates. The residual is odd and has absolute value strictly below c. Encode it in 51 radix-32 positions with signed odd digits from −31 through 31.

Accumulate from the lowest position. Before position j, the magnitude of the accumulated scalar is at most 32 to the power j minus one. The next term has magnitude at least 32 to the power j. Their sum and difference both have magnitude below n. At the final addition, the center is larger than the magnitude of the residual, and even the larger center plus that magnitude is below n. These bounds give distinct x coordinates at every addition. Three curve-field product equations therefore determine each next affine point. The trace uses 51 additions and 153 such products. The witness generator computes slopes by inversion. The checker verifies slopes by multiplication.

The RunPod replay compared all 816 positive table entries and {count} complete public keys with OpenSSL. Z3 checked the window bounds, the final center and six radix limbs binding the digit encoding to the scalar. The operation count covers affine addition only. Table selection, canonical limb checks, foreign-field reduction, HMAC, spend binding and proof serialization require separate accounting. Turn 1059 reproduced 666 selector products under its own four-limb input convention. Combining the two counts requires a circuit that binds their representations.

SIT-BIP-0501 remains under review. Turn 1057 verified the R3 charges in a scalar-multiplication model. Independent Red-Team clearance of B3 and measured bytes and verification time for the spend-bound proof remain open.
'''
    section_bytes = section.encode('utf-8')
    if MARKER.encode() in original:
        if original.count(MARKER.encode()) != 1 or section_bytes not in original:
            raise RuntimeError('Existing archival section differs from this receipt')
        candidate = original
    else:
        candidate = original.rstrip() + b'\n\n' + section_bytes
    with tempfile.TemporaryDirectory(dir=path.parent) as directory:
        pdf = Path(directory)/'checked.pdf'
        with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as f:
            f.write(candidate)
            staged = Path(f.name)
        try:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)],
                           cwd=ROOT, check=True, timeout=240)
            assert pdf.read_bytes().startswith(b'%PDF-')
            if path.read_bytes() != original:
                raise RuntimeError('Archival draft changed during compilation')
            if candidate != original:
                staged.chmod(path.stat().st_mode & 0o777)
                os.replace(staged, path)
        finally:
            staged.unlink(missing_ok=True)
    return sha(path)


def main():
    assert sha(ROOT/'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf') == V07
    queries = prove()
    sources = replay()
    keys = {1, 2, 3, N-1, N-2, C-1, C, C+1, C+2, 2**256-N, N-(2**256-N)}
    for j in range(1, 52):
        for delta in (-1, 0, 1):
            keys.add(32**j + delta)
    for i in range(64):
        digest = hashlib.sha256(f'Sitoshi centered affine trace {i}'.encode()).digest()
        keys.add(1 + int.from_bytes(digest, 'big') % (N-1))
    oracle = OpenSSL()
    try:
        rows = tables(oracle)
        center = oracle.point(C)
        assert neg(center) == oracle.point(C+1)
        for k in sorted(keys):
            assert scalar_trace(k, rows, center) == oracle.point(k), k
    finally:
        oracle.close()
    print(json.dumps({'status': 'PASS', 'public_v07_sha256': V07,
                      'archival_draft_sha256': archive(len(keys)), 'replayed_sources': sources,
                      'openssl_scalars': len(keys), 'openssl_positive_table_entries': 51*16,
                      'affine_additions_per_scalar': 51, 'curve_field_products_for_additions': 153,
                      'witness_mutations_rejected': len(keys)*51*3,
                      'z3_version': z3.get_version_string(), 'z3': queries,
                      'scope': 'Fixed-base affine trace with a canonical scalar input. Spend-proof bytes and verifier time remain unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
