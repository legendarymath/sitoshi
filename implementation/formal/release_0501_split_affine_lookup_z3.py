"""Check a two-coordinate fixed-base lookup for the private BIP-86 recovery circuit.

Run from any directory with Python 3, Z3 and openssl on PATH. Add --archive to
compile-check and install the evidence paragraph in the archival Typst draft.
The public PDF is read only. All scalar inputs in this program are public fixtures.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
P = 2**256 - 2**32 - 977
N = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)
G = (int('79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798', 16),
     int('483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8', 16))
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
MARK = '// release-0501-split-affine-lookup-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


class Products:
    """Count each emitted witness-by-witness product, including on zero fixtures."""
    def __init__(self):
        self.count = 0

    def mul(self, left, right):
        self.count += 1
        return left * right


def multilinear_coefficients(rows):
    # Finite differences convert a Boolean truth table to monomial coefficients.
    out = list(rows)
    for bit in (1, 2, 4, 8, 16):
        for mask in range(32):
            if mask & bit:
                out[mask] = out[mask] - out[mask ^ bit]
    return out


def basis(bits, gates):
    result = [1]
    for bit in bits:
        result += [bit] + [gates.mul(value, bit) for value in result[1:]]
    return result


def dot(coefficients, values):
    return sum(c * v for c, v in zip(coefficients, values))


def direct_lookup(tables, bits):
    gates = Products()
    terms = basis(bits, gates)
    coords = tuple(dot(table, terms) for table in tables)
    identity = sum((-1)**mask.bit_count() * term for mask, term in enumerate(terms))
    return coords, identity, gates.count


def split_lookup(tables, bits):
    gates = Products()
    low = basis(bits[:3], gates)
    high = basis(bits[3:], gates)
    coords = []
    for table in tables:
        groups = [dot(table[start:start + 8], low) for start in range(0, 32, 8)]
        coords.append(groups[0] + sum(gates.mul(high[i], groups[i]) for i in range(1, 4)))
    # An unsigned table has an identity entry precisely at address zero.
    def zero_indicator(terms):
        return sum((-1)**mask.bit_count() * term for mask, term in enumerate(terms))
    identity = gates.mul(zero_indicator(low), zero_indicator(high))
    return tuple(coords), identity, gates.count


def address(value):
    return [(value >> bit) & 1 for bit in range(5)]


def solve(label, expr, expected):
    solver = z3.Solver()
    solver.set(timeout=5000)
    solver.add(expr)
    result = solver.check()
    require(result == expected, f'{label}: {result}, expected {expected}, {solver.reason_unknown()}')
    return str(result)


def prove_lookup():
    # Arbitrary integer table entries give a ring identity which also holds mod P.
    # Enumerating all 32 Boolean addresses leaves only linear table coefficients.
    rows = [[z3.Int(f'coordinate_{axis}_{i}') for i in range(32)] for axis in range(2)]
    tables = [multilinear_coefficients(column) for column in rows]
    wrong = []
    for digit in range(32):
        for evaluator, expected_cost in ((direct_lookup, 26), (split_lookup, 12)):
            coords, tag, cost = evaluator(tables, address(digit))
            require(cost == expected_cost, 'emitted product count')
            require(tag == int(digit == 0), 'identity tag')
            wrong.extend(z3.simplify(coords[i] != rows[i][digit]) for i in range(2))
    other, _, _ = split_lookup(tables, address(8))
    return {'wrong_coordinate_at_any_boolean_address': solve('all addresses', z3.Or(*wrong), z3.unsat),
            'wrong_high_address_can_change_x': solve('address control', other[0] != rows[0][0], z3.sat)}


def add(left, right):
    if left is None:
        return right
    if right is None:
        return left
    x, y = left
    u, v = right
    if x == u and (y + v) % P == 0:
        return None
    if left == right:
        slope = 3 * x * x * pow(2 * y, -1, P) % P
    else:
        slope = (v - y) * pow((u - x) % P, -1, P) % P
    nx = (slope * slope - x - u) % P
    return nx, (slope * (x - nx) - y) % P


def curve_tables():
    base = G
    windows = []
    totals = [0, 0]
    for _ in range(51):
        points = [None]
        for _ in range(31):
            points.append(add(points[-1], base))
        coordinates = [p if p is not None else (0, 0) for p in points]
        tables = [multilinear_coefficients(column) for column in zip(*coordinates)]
        for digit, expected in enumerate(points):
            for i, evaluator in enumerate((direct_lookup, split_lookup)):
                coords, tag, count = evaluator(tables, address(digit))
                require(tuple(c % P for c in coords) == coordinates[digit], 'curve coordinates')
                require(tag == int(expected is None), 'curve identity')
                if digit == 0:
                    totals[i] += count
        windows.append(tables)
        for _ in range(5):
            base = add(base, base)
    require(totals == [1326, 612], '51-window counts')
    return windows, base, totals


def openssl_public_key(scalar):
    private_der = bytes.fromhex('302e0201010420') + scalar.to_bytes(32, 'big') + bytes.fromhex('a00706052b8104000a')
    output = subprocess.run(['openssl', 'ec', '-inform', 'DER', '-pubout', '-outform', 'DER',
                             '-conv_form', 'uncompressed'], input=private_der, capture_output=True, check=True).stdout
    prefix = bytes.fromhex('3056301006072a8648ce3d020106052b8104000a03420004')
    require(len(output) == len(prefix) + 64 and output.startswith(prefix), 'OpenSSL secp256k1 SPKI')
    return int.from_bytes(output[-64:-32], 'big'), int.from_bytes(output[-32:], 'big')


def check_scalars(windows, top_point):
    scalars = [1, 2, 31, 32, 33, 2**255 - 1, 2**255, N - 1]
    for i in range(16):
        raw = hashlib.sha256(f'Sitoshi/0501/split-table/{i}'.encode()).digest()
        scalars.append(1 + int.from_bytes(raw, 'big') % (N - 1))
    for scalar in scalars:
        point = top_point if scalar >> 255 else None
        for i, tables in enumerate(windows):
            digit = scalar >> (5 * i) & 31
            coords, identity, _ = split_lookup(tables, address(digit))
            if not identity:
                point = add(point, tuple(c % P for c in coords))
        require(point == openssl_public_key(scalar), 'whole scalar disagrees with OpenSSL')
    return len(scalars)


def replay():
    # These are deterministic formal checks. Keep timing benchmarks off this path.
    receipts = {}
    for name in ('release_pq_frame_overhead_z3.py', 'release_ots_key_reference_scope_z3.py'):
        path = Path(__file__).with_name(name)
        run = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, timeout=40)
        require(run.returncode == 0, f'{name}: {run.stderr[-1500:]!r}')
        receipts[name] = {'sha256': hashlib.sha256(path.read_bytes()).hexdigest(), 'exit_code': run.returncode}
    return receipts


def record(report):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = draft.read_bytes()
    counts = report['products_across_51_windows']
    paragraph = (MARK + '\n== Private Taproot point selection in SIT-BIP-0501\n'
        f'The unsigned five-bit table used {counts[0]:,} variable field products across 51 windows with direct monomial evaluation. Splitting each address into three low bits and two high bits used {counts[1]:,}, including an identity tag for every window. Both circuits take the same five Boolean bits per window. Each high-address term weights one linear combination per coordinate.\n\n'
        f'Z3 checked arbitrary coordinate entries at every five-bit address. The executable also checked all 1,632 secp256k1 table entries and matched {report["openssl_keys"]} complete public keys against OpenSSL. The count covers coordinate selection and the identity tags. Boolean input constraints, linear combinations, the top bit, curve addition, and the private seed derivation require separate accounting. Serialized proof size and verifier time remain open.\n\n'
        'Turn 1047 keeps the R2 reference-work veto open. The proposed fixed-shape BIP-86 reference passed the separate multiplication-count check. Council review of the validity rule and the release vote remain pending.\n')
    entry = paragraph.encode()
    if MARK.encode() in before:
        require(before.count(MARK.encode()) == 1 and entry in before, 'existing evidence paragraph differs')
    after = before if MARK.encode() in before else before.rstrip(b'\n') + b'\n\n' + entry
    with tempfile.TemporaryDirectory() as directory:
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as handle:
            stage = Path(handle.name)
        try:
            stage.write_bytes(after)
            stage.chmod(draft.stat().st_mode & 0o777)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage), str(Path(directory) / 'draft.pdf')],
                           cwd=ROOT, check=True, timeout=60)
            require(draft.read_bytes() == before, 'archival source changed during compile')
            if after != before:
                os.replace(stage, draft)
        finally:
            stage.unlink(missing_ok=True)
    return 'compile-checked'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    release = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    public_sha = hashlib.sha256(release.read_bytes()).hexdigest()
    require(public_sha == PUBLIC_SHA, 'published v0.7 digest')
    proofs = prove_lookup()
    windows, top_point, totals = curve_tables()
    report = {'z3': proofs, 'z3_version': z3.get_version_string(), 'curve_table_entries': len(windows) * 32,
              'products_across_51_windows': totals, 'openssl_keys': check_scalars(windows, top_point),
              'prior_formal_checks': replay(), 'public_v07_sha256': public_sha,
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'scope': 'Native-field variable products for two coordinates and an identity tag with Boolean address bits supplied. Dense linear forms, top bit, complete addition, hashing, proof bytes and timing excluded.'}
    if args.archive:
        report['archive'] = record(report)
    print(json.dumps(dict(report, status='PASS'), sort_keys=True))


if __name__ == '__main__':
    main()
