"""Check a private fixed-base selector for the SIT-BIP-0501 recovery research circuit.

Run from the repository root with the command in verify_cmd. All scalar fixtures
are public. The gate counter covers field multiplications between witness values
in the selectors. It excludes input bit checks, curve additions and proof encoding.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import z3

ROOT = Path(__file__).resolve().parents[2]
P = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f
N = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
G = (0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798,
     0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8)
HIGH = 1 << 255
MASK = HIGH - 1
HALF = (N + 1) // 2
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'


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
    xx = (slope * slope - x - u) % P
    return xx, (slope * (x - xx) - y) % P


def times(n, point):
    result = None
    while n:
        if n & 1:
            result = add(result, point)
        point = add(point, point)
        n >>= 1
    return result


def point_table(first, step, size):
    points = [first]
    for _ in range(1, size):
        points.append(add(points[-1], step))
    return points


def lookup_polynomial(points):
    # Boolean-cube interpolation. Each public row has x, y and an infinity bit.
    rows = [(*q, 0) if q is not None else (0, 0, 1) for q in points]
    width = (len(rows) - 1).bit_length()
    assert len(rows) == 1 << width
    for i in range(width):
        bit = 1 << i
        for mask in range(len(rows)):
            if mask & bit:
                rows[mask] = tuple((a - b) % P for a, b in zip(rows[mask], rows[mask ^ bit]))
    return rows


def select(rows, digit, width, centered):
    gates = 0

    def product(a, b):
        nonlocal gates
        gates += 1
        return a * b % P

    bits = [(digit >> i) & 1 for i in range(width)]
    if centered:
        sign = bits.pop()
        # A zero sign complements each lower bit. The inputs are shared scalar bits.
        bits = [1 - sign + product(2 * sign - 1, b) for b in bits]
    monomials = [1]
    for bit in bits:
        monomials.extend([bit] + [product(bit, m) for m in monomials[1:]])
    assert len(monomials) == len(rows)
    x, y, infinity = (sum(a * row[j] for a, row in zip(monomials, rows)) % P for j in range(3))
    assert infinity in (0, 1)
    if centered:
        assert infinity == 0
        y = product(2 * sign - 1, y)
    return (None if infinity else (x, y)), gates


def require_z3(name, expected, *conditions):
    solver = z3.Solver()
    solver.set(timeout=5000)
    solver.add(*conditions)
    actual = solver.check()
    if actual != expected:
        detail = solver.model() if actual == z3.sat else solver.reason_unknown() if actual == z3.unknown else actual
        raise RuntimeError(f'{name}: expected {expected}, got {actual}: {detail}')


def order_zero_tests(name, domain, *values):
    """Return exact zero-mod-N predicates after proving the requisite bounds."""
    outside = [z3.Or(v <= -2 * N, v >= 2 * N) for v in values]
    require_z3(f'{name} scalar bounds', z3.unsat, *domain, z3.Or(*outside))
    # The open interval (-2N, 2N) contains exactly these three multiples of N.
    return tuple(z3.Or(v == -N, v == 0, v == N) for v in values)


def prove_addition_domains():
    # In units of G/2 the lower prefix is odd and the next term is even.
    # Equality up to sign modulo the group order is exactly an affine x collision.
    prefix, digit = z3.Ints('prefix digit')
    checks = 0
    for shift in range(5, 255, 5):
        stride = 1 << shift
        a = 2 * prefix - (stride - 1)
        b = (2 * digit - 31) * stride
        name = f'lower window {shift}'
        domain = [prefix >= 0, prefix < stride, digit >= 0, digit < 32]
        exceptions = order_zero_tests(name, domain, a, b, a - b, a + b)
        require_z3(name, z3.unsat, *domain, z3.Or(*exceptions))
        checks += 1

    # At the top the accumulator is (low-C)G and the final point is (C+bit*HIGH)G.
    # 2C = MASK modulo N. Exhaust the two bit values with low symbolic throughout.
    low = z3.Int('low')
    special = [MASK, HIGH + (2**256 - 1) % N]
    for bit in (0, 1):
        k = low + HIGH * bit
        domain = [low >= 0, low <= MASK, k >= 1, k < N]
        name = f'final addition with top bit {bit}'
        double, inverse, acc_zero, last_zero = order_zero_tests(
            name, domain, low - MASK - HIGH * bit, k,
            2 * low - MASK, MASK + 2 * HIGH * bit)
        require_z3(f'{name}: exact final doubling set', z3.unsat, *domain,
                   z3.Xor(double, z3.Or(*[k == x for x in special])))
        require_z3(f'{name}: final inverse pair', z3.unsat, *domain, inverse)
        require_z3(f'{name}: finite final operands', z3.unsat, *domain,
                   z3.Or(acc_zero, last_zero))
        require_z3(f'{name}: reachable doubling', z3.sat, *domain,
                   k == special[bit], double)
    return checks, special


def openssl_point(k):
    # SEC1 ECPrivateKey with named-curve OID secp256k1. Use OpenSSL as a separate implementation.
    der = bytes.fromhex('302e0201010420') + k.to_bytes(32, 'big') + bytes.fromhex('a00706052b8104000a')
    proc = subprocess.run(['openssl', 'ec', '-inform', 'DER', '-pubout', '-outform', 'DER',
                           '-conv_form', 'compressed'], input=der, capture_output=True, check=True, timeout=10)
    prefix = bytes.fromhex('3036301006072a8648ce3d020106052b8104000a032200')
    assert proc.stdout.startswith(prefix) and len(proc.stdout) == len(prefix) + 33
    return proc.stdout[len(prefix):]


def measure(special):
    base, half_base = G, times(HALF, G)
    assert add(half_base, half_base) == base
    windows = []
    entries = [0, 0]
    gates = [0, 0]
    checked = 0
    for shift in range(0, 255, 5):
        ordinary = point_table(None, base, 32)
        centered = point_table(half_base, base, 16)
        p0, p1 = map(lookup_polynomial, (ordinary, centered))
        bias = times(31, half_base)
        values = []
        costs = set()
        for d in range(32):
            q0, g0 = select(p0, d, 5, False)
            q1, g1 = select(p1, d, 5, True)
            assert q0 == ordinary[d] and q1 is not None and add(q1, bias) == q0
            costs.add((g0, g1))
            values.append(q1)
        assert len(costs) == 1
        g0, g1 = costs.pop()
        gates[0] += g0
        gates[1] += g1
        checked += len(values)
        entries[0] += len(ordinary)
        entries[1] += len(centered)
        windows.append(values)
        base, half_base = times(32, base), times(32, half_base)
    correction = times((MASK * HALF) % N, G)
    top = [correction, add(correction, base)]
    for bit in (0, 1):
        for points in ([None, base], top):
            q, cost = select(lookup_polynomial(points), bit, 1, False)
            assert q == points[bit] and cost == 0
        assert top[bit] is not None
        checked += 1
    entries = [n + 2 for n in entries]
    assert entries == [1634, 818] and gates == [1326, 816] and checked == 1634
    cases = {1, 2, 31, 32, HIGH - 2, HIGH, HIGH + 1, N - 2, N - 1, *special}
    for i in range(16):
        digest = hashlib.sha256(f'Sitoshi public centered lookup fixture {i}'.encode()).digest()
        cases.add(1 + int.from_bytes(digest, 'big') % (N - 1))
    doubled = []
    for k in sorted(cases):
        acc = windows[0][k & 31]
        for i in range(1, len(windows)):
            q = windows[i][(k >> (5 * i)) & 31]
            assert acc is not None and acc[0] != q[0]
            acc = add(acc, q)
        last = top[k >> 255]
        if acc[0] == last[0]:
            assert acc == last
            doubled.append(k)
        result = add(acc, last)
        assert result is not None
        x, y = result
        assert bytes([2 + (y & 1)]) + x.to_bytes(32, 'big') == openssl_point(k)
    assert sorted(doubled) == sorted(special)
    return {'table_entries': entries, 'selector_multiplications': gates, 'lookup_cases': checked,
            'openssl_scalar_fixtures': len(cases), 'reachable_final_doublings': [hex(x) for x in doubled]}


def replay(name):
    source = ROOT / 'implementation/formal' / name
    proc = subprocess.run([sys.executable, str(source)], cwd=ROOT, capture_output=True,
                          text=True, check=True, timeout=45)
    data = json.loads(proc.stdout[proc.stdout.index('{'):])
    return data, hashlib.sha256(source.read_bytes()).hexdigest()


def update_archive(result):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = draft.read_bytes()
    title = '== Private Taproot scalar lookup for SIT-BIP-0501'
    a, b = result['table_entries']
    c, d = result['selector_multiplications']
    section = (f'{title}\n\nThe five-bit fixed-base selector used {a:,} public point-table entries in its ordinary form and {b:,} in its centered form. '
               f'Both selectors used the same private scalar bits. The number of field multiplications between witness values inside the selectors fell from {c:,} to {d:,}. '
               'Opposite curve points share an x-coordinate. The prover selects their common entry and uses a private bit to select the sign of y. The final two entries include the constant correction.\n\n'
               f'Each of the {result["lookup_cases"]:,} window and digit combinations matched its ordinary lookup after correction. OpenSSL reproduced the full compressed point for {result["openssl_scalar_fixtures"]} public scalar fixtures. '
               'For canonical nonzero scalars, Z3 excluded equal x-coordinates in all 50 additions between the lower windows. The final addition requires a doubling for exactly two valid scalars. An implementation must handle both. '
               'The multiplication count covers selection over the native curve base field. Scalar range checks, point addition constraints, nonnative arithmetic, seed derivation, spend binding and proof serialization have separate costs.\n\n'
               'Turn 1043 weighed the complete R2 block fixture. With its specified coinbase and 128 single-input sweeps, 30,770 proof bytes per sweep used 3,999,916 WU. One further byte per sweep raised the weight to 4,000,044 WU. '
               'This private-scalar experiment establishes neither an end-to-end proof size nor holder access under the R2 sunset. SIT-BIP-0501 remains under review.\n')
    addition = section.encode('utf-8')
    if title.encode() in before:
        if addition not in before:
            raise RuntimeError('Existing archival section differs from this verified receipt')
        return 'already recorded'
    with TemporaryDirectory(dir=draft.parent) as tmp:
        temp = Path(tmp)
        # Keep the candidate beside the original so relative Typst imports resolve identically.
        candidate = draft.parent / (temp.name + '.typ')
        with candidate.open('xb') as out:
            out.write(before + b'\n\n' + addition)
        try:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(temp / 'check.pdf')],
                           cwd=ROOT, check=True, timeout=90)
            candidate.chmod(draft.stat().st_mode)
            if draft.read_bytes() != before:
                raise RuntimeError('Archival draft changed during verification')
            os.replace(candidate, draft)
        finally:
            candidate.unlink(missing_ok=True)
    return 'recorded and compile-checked'


def main():
    pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    assert hashlib.sha256(pdf.read_bytes()).hexdigest() == PUBLIC_SHA
    frames, frames_sha = replay('release_pq_frame_overhead_z3.py')
    schemes = frames['schemes']
    expected = {'ML-DSA-44': 3739, 'Falcon-padded-512': 1570, 'SQIsign-p324-3': 286}
    assert all(schemes[k]['verified_frame_bytes'] == v and schemes[k]['counterexample_to_exact_limit'] == 'unsat'
               for k, v in expected.items())
    ots, ots_sha = replay('release_ots_key_reference_scope_z3.py')
    assert ots['admitted_key_counts_for_distinct_digests'] == [16] and ots['atomic_ledger_transition'] == 'proved'
    checks, special = prove_addition_domains()
    result = measure(special)
    result.update({'lower_additions_without_x_collision': checks, 'z3_version': z3.get_version_string(),
                   'replayed_frame_bytes': expected, 'replay_source_sha256': [frames_sha, ots_sha],
                   'public_v07_sha256': PUBLIC_SHA})
    result['archive'] = update_archive(result)
    print(json.dumps({'status': 'PASS', **result}, sort_keys=True))


if __name__ == '__main__':
    main()
