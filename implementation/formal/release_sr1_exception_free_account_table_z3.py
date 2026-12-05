"""Certify a public offset table for the SR-1 balanced account-key tree."""
import argparse
import hashlib
import hmac
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
PUBLIC = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
PRIOR = 'implementation/formal/release_sr1_trace_quotient_coset_interpolation_z3.py'
PRIOR_SHA = '6e810e03113e60f5151d70f192ad62503dab73cef65fb2e98eeb3e41fbe9c6b4'
TAG = b'Sitoshi/SR1/account-tree-offset/v1\x00'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def add(left, right):
    if left is None:
        return right
    if right is None:
        return left
    x, y = left
    u, v = right
    if x == u:
        if (y + v) % P == 0:
            return None
        assert y == v
        slope = 3 * x * x * pow(2 * y, -1, P) % P
    else:
        slope = (v - y) * pow(u - x, -1, P) % P
    out = (slope * slope - x - u) % P
    return out, (slope * (x - out) - y) % P


def multiply(scalar):
    assert scalar >= 0
    result = None
    for bit in bin(scalar)[2:]:
        result = add(result, result)
        if bit == '1':
            result = add(result, G)
    return result


def compressed(point):
    x, y = point
    assert 0 <= x < P and 0 <= y < P and (y*y - x*x*x - 7) % P == 0
    return bytes([2 + (y & 1)]) + x.to_bytes(32, 'big')


def lower_offset(first, width, parent, radix):
    # All offsets here use the local unit 16**first. At the root the
    # missing upper-right corner of the canonical scalar range leaves a gap
    # in radix*b-a. Choose an even integer inside that gap as 2*c.
    if width == 64:
        assert first == parent == 0
        top = (N - 1) // radix
        return (radix * (top - 1) + 2) // 2
    # Proper subtrees contain at most 32 digits. Reject public constants
    # outside simple sufficient intervals. Z3 checks the chosen constants
    # independently of these filters.
    for counter in range(1024):
        data = TAG + bytes([first, width]) + parent.to_bytes(32, 'big') + counter.to_bytes(4, 'big')
        c = int.from_bytes(hashlib.sha256(data).digest(), 'big') % N
        hi_zero = (c - parent) % N
        equal = (2*c - parent) % N
        if (-c) % N < radix:
            continue
        if hi_zero % radix == 0 and hi_zero // radix < radix:
            continue
        if radix * (radix - 1) < equal < N - (radix - 1):
            return c
    raise AssertionError('public offset search exhausted')


def congruent(expr, value):
    # Every expression supplied below lies strictly between -N and 2*N.
    residue = value % N
    return z3.Or(*[expr == residue + i*N for i in (-1, 0, 1)])


def certify(first, width, parent, c, radix):
    a, b = z3.Ints(f'a_{first}_{width} b_{first}_{width}')
    upper = radix*b
    total = a + upper
    assert radix < N and radix**2 - 1 < 2*N
    solver = z3.SolverFor('QF_LIA')
    solver.set(timeout=4000)
    solver.add(0 <= a, a < radix, 0 <= b, b < radix)
    if width == 64:
        solver.add(total >= 1, total < N)
    assert solver.check() == z3.sat
    # Left and right exponents are a+c and radix*b+parent-c.
    bad = {'left_identity': congruent(a, -c),
           'right_identity': congruent(upper, c-parent),
           'equal_children': congruent(upper-a, 2*c-parent),
           'inverse_children': congruent(total, -parent)}
    for name, obligation in bad.items():
        solver.push()
        solver.add(obligation)
        status = solver.check()
        if status != z3.unsat:
            detail = solver.model() if status == z3.sat else solver.reason_unknown()
            raise AssertionError((first, width, name, str(status), str(detail)))
        solver.pop()
    return len(bad)


def controls():
    # Exercise the same congruences on deliberately faulty root choices.
    radix = 16**32
    a, b = z3.Ints('control_a control_b')
    total = a + radix*b
    cases = [(0, 1, congruent(a, 0)), (1, 0, congruent(radix*b, 0)),
             (1, 0, congruent(radix*b-a, 2*((N-1)//2))),
             (0, 0, congruent(total, 0)), (N % radix, N // radix, congruent(total, 0))]
    for i, (lo, hi, bad) in enumerate(cases):
        solver = z3.SolverFor('QF_LIA')
        solver.add(a == lo, b == hi, a >= 0, a < radix, b >= 0, b < radix, bad)
        if i < 3:
            solver.add(total >= 1, total < N)
        assert solver.check() == z3.sat
        if i >= 3:
            solver.add(total >= 1, total < N)
            assert solver.check() == z3.unsat
    return len(cases)


def make_table():
    rows = []
    checks = 0

    def visit(first, width, offset):
        nonlocal checks
        unit = 16**first
        if width == 1:
            assert first == len(rows)
            row = []
            step = multiply(unit)
            point = multiply(offset)
            for digit in range(16):
                assert point is not None
                assert point == multiply((offset + digit*unit) % N)
                compressed(point)
                row.append(point)
                point = add(point, step)
            rows.append(row)
            return
        half = width // 2
        radix = 16**half
        parent = offset * pow(unit, -1, N) % N
        c = lower_offset(first, width, parent, radix)
        checks += certify(first, width, parent, c, radix)
        left_offset = c * unit % N
        right_offset = (offset - left_offset) % N
        assert (left_offset + right_offset) % N == offset
        visit(first, half, left_offset)
        visit(first + half, half, right_offset)

    visit(0, 64, 0)
    assert len(rows) == 64 and checks == 252
    return rows, checks


def account_fixture(seed):
    data = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    scalar = int.from_bytes(data[:32], 'big')
    assert 1 <= scalar < N
    for index in (86, 0, 0):
        msg = b'\x00' + scalar.to_bytes(32, 'big') + (index + 2**31).to_bytes(4, 'big')
        data = hmac.digest(data[32:], msg, 'sha512')
        tweak = int.from_bytes(data[:32], 'big')
        assert tweak < N
        scalar = (scalar + tweak) % N
        assert scalar
    return scalar


def check_roots(rows):
    radix = 16**32
    last_high = (N - 1) // radix
    scalars = {1, 2, radix-1, radix, radix+1, last_high*radix-1, last_high*radix, N-2, N-1}
    for i in range(32):
        scalars.add(account_fixture(hashlib.sha512(TAG + bytes([i])).digest()))
    for scalar in sorted(scalars):
        layer = [row[(scalar >> (4*i)) & 15] for i, row in enumerate(rows)]
        while len(layer) > 1:
            next_layer = []
            for left, right in zip(layer[::2], layer[1::2]):
                assert left is not None and right is not None and left[0] != right[0]
                next_layer.append(add(left, right))
            layer = next_layer
        assert layer[0] == multiply(scalar)
    return len(scalars)


def replay():
    # Prior runners can update their archival copy. Isolate those writes.
    assert sha((ROOT / PRIOR).read_bytes()) == PRIOR_SHA
    with tempfile.TemporaryDirectory() as work:
        base = Path(work)
        for name in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT / name, base / name, ignore=shutil.ignore_patterns('__pycache__', 'target', '.git'))
        run = subprocess.run([sys.executable, str(base / PRIOR)], cwd=base, stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE, text=True, timeout=80)
        if run.returncode:
            raise RuntimeError((run.stdout + run.stderr)[-3500:])
        decoder = json.JSONDecoder()
        result = None
        for i, ch in enumerate(run.stdout):
            if ch != '{':
                continue
            try:
                obj = decoder.raw_decode(run.stdout[i:])[0]
            except ValueError:
                continue
            if isinstance(obj, dict) and {'panels', 'replays', 'public_v07_sha256'} <= obj.keys():
                result = obj
                break
        assert result and result['status'] == 'PASS' and result['public_v07_sha256'] == PUBLIC
        panels = {p['blowup']: (p['distinct_points'], p['rounded_quotient_dimension'], p['trace_and_quotient_sha256']) for p in result['panels']}
        assert panels == {16: (7744, 49152, '1f29817ed8a18aaaf30030497e7a2fec688ebd2c20535becb0060a185b9cc46b'),
                          8: (10944, 57344, '4f984b5614e4171f104d817e10427731c1770e7e7a3a199e351c2987106815da')}
        expected = {'implementation/formal/release_slh128s_complete_fors_floor_z3.py': 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186',
                    'implementation/redteam/sit_bip_0501_sr1_f15_mask_rate_fixed_point_audit.py': '756ff4fccca51c4bede8c7803049dd9c09585bff87bc9fd6c65646dffa8a0455'}
        assert {r['file']: (r['exit'], r['source_sha256']) for r in result['replays']} == {k: (0, v) for k, v in expected.items()}
        return {'panels': panels, 'nested_replays': result['replays']}


def archive(table_hash, fixtures):
    path = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    marker = '// release-sr1-account-table-v1'
    section = f'''{marker}
= SR-1 account-key addition across the canonical scalar range

A recovery wallet can derive the account point with 64 four-bit table lookups and 63 ordinary affine additions. This construction gives each child a public offset. The child offsets sum to the parent offset modulo the secp256k1 group order, and the root offset is zero. A Release Editor replay checked all 1,024 compressed table entries and compared {fixtures} complete trees with direct generator multiplication, including the first and last valid scalars.

The root splits the scalar into its low and high 128-bit halves. The canonical upper bound leaves a gap in the difference between the weighted high half and the low half. The root offset places equality of the two child points inside that gap. Z3 excluded an identity child, equal children and inverse children at every join across the valid scalar range. The 252 exclusions apply to the table identified below. A circuit using this result must bind its digit lookups to that table and enforce the canonical scalar range. Seed authentication, proof weight and transcript privacy remain open.

Table SHA-256 in window order, then digit order, using compressed SEC points: #raw("{table_hash}").
'''
    old = path.read_bytes()
    if marker.encode() in old:
        assert section.encode() in old
        return 'already archived'
    with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as f:
        candidate = Path(f.name)
        f.write(old + b'\n\n' + section.encode())
    try:
        with tempfile.TemporaryDirectory() as work:
            preview = Path(work) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(preview)], cwd=ROOT, check=True, timeout=60)
            with preview.open('rb') as f:
                assert f.read(5) == b'%PDF-'
        assert path.read_bytes() == old, 'archival source changed during preview'
        os.replace(candidate, path)
    finally:
        candidate.unlink(missing_ok=True)
    return 'archived after preview'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    assert __debug__, 'run without -O'
    assert sha((ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf').read_bytes()) == PUBLIC
    assert multiply(N) is None and multiply(N-1) == (G[0], (-G[1]) % P)
    rows, checks = make_table()
    table_hash = sha(b''.join(compressed(p) for row in rows for p in row))
    fixtures = check_roots(rows)
    result = {'status': 'PASS', 'table_sha256': table_hash, 'public_points': 1024,
              'z3_unsat_obligations': checks, 'sat_controls': controls(), 'complete_scalar_fixtures': fixtures,
              'z3_version': z3.get_version_string(), 'public_v07_sha256': PUBLIC, 'reproduction': replay(),
              'scope': 'Canonical scalar-to-point relation with this public table and correct digit selection. Private seed linkage, AIR integration and full proof costs remain open.'}
    if args.archive:
        result['archive'] = archive(table_hash, fixtures)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
