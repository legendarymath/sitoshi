"""Verify two R1CS encodings of the same four-bit secp256k1 point tables."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
P = 2**256 - 2**32 - 977
N = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)
G = (int('79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798', 16),
     int('483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8', 16))
ONE = {0: 1}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def add_points(a, b):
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
    out_x = (slope * slope - x - u) % P
    return out_x, (slope * (x - out_x) - y) % P


def point_table(base):
    points = [None]
    for _ in range(15):
        points.append(add_points(points[-1], base))
    require(len(set(points)) == 16, 'point table collision')
    for x, y in points[1:]:
        require((y*y - x*x*x - 7) % P == 0, 'point outside secp256k1')
    return [(0, 0, 1) if q is None else (*q, 0) for q in points]


def coefficients(values):
    # Boolean-cube Moebius transform, valid over the integers or the field.
    out = list(values)
    step = 1
    while step < len(out):
        for mask in range(len(out)):
            if mask & step:
                out[mask] = out[mask] - out[mask ^ step]
        step *= 2
    return out


def prove_lookup_identity():
    bits = z3.Bools('b0 b1 b2 b3')
    table = [z3.Int(f't_{i}') for i in range(16)]

    def active(mask, width):
        terms = [bits[j] for j in range(width) if mask & (1 << j)]
        return z3.And(*terms) if terms else z3.BoolVal(True)

    def poly(values, width):
        return z3.Sum([z3.If(active(i, width), c, 0)
                       for i, c in enumerate(coefficients(values))])

    full = poly(table, 4)
    low, high = poly(table[:8], 3), poly(table[8:], 3)
    split = low + z3.If(bits[3], high - low, 0)
    exact = z3.Sum([z3.If(z3.And(*[bit == bool(i & (1 << j))
                                   for j, bit in enumerate(bits)]), t, 0)
                    for i, t in enumerate(table)])
    infinity_table = [1] + [0] * 15
    split_flag = z3.If(bits[3], 0, poly(infinity_table[:8], 3))
    solver = z3.Solver()
    solver.set(timeout=30000)
    solver.add(z3.Or(full != exact, split != exact,
                     split_flag != z3.If(z3.Or(*bits), 0, 1)))
    verdict = solver.check()
    require(verdict == z3.unsat, f'lookup identity returned {verdict}')
    return str(verdict)


def linear(*terms):
    result = {}
    for factor, expr in terms:
        for wire, weight in expr.items():
            result[wire] = (result.get(wire, 0) + factor * weight) % P
    return {wire: weight for wire, weight in result.items() if weight}


def evaluate(expr, witness):
    return sum(weight * witness[wire] for wire, weight in expr.items()) % P


class Lookup:
    def __init__(self, table, split):
        self.rows = []
        self.products = []
        self.bits = [{j + 1: 1} for j in range(4)]
        for bit in self.bits:
            self.rows.append((bit, linear((1, bit), (-1, ONE)), {}))
        width = 3 if split else 4
        basis = [ONE]
        for mask in range(1, 1 << width):
            lowest = mask & -mask
            bit = self.bits[lowest.bit_length() - 1]
            rest = mask ^ lowest
            basis.append(self.multiply(bit, basis[rest]) if rest else bit)

        def interpolant(values):
            return linear(*zip(coefficients(values), basis))

        outputs = []
        for column in zip(*table):
            if not split:
                outputs.append(interpolant(column))
                continue
            lo = interpolant(column[:8])
            hi = interpolant(column[8:])
            delta = linear((1, hi), (-1, lo))
            correction = self.multiply(self.bits[3], delta)
            outputs.append(linear((1, lo), (1, correction)))
        first_output = 5 + len(self.products)
        for index, expr in enumerate(outputs):
            self.rows.append((expr, ONE, {first_output + index: 1}))

    def multiply(self, left, right):
        result = {5 + len(self.products): 1}
        self.products.append((left, right))
        self.rows.append((left, right, result))
        return result

    def assignment(self, bits, endpoint):
        witness = [1, *bits]
        for left, right in self.products:
            witness.append(evaluate(left, witness) * evaluate(right, witness) % P)
        return witness + list(endpoint)

    def accepts(self, witness):
        if len(witness) != 8 + len(self.products) or witness[0] != 1:
            return False
        return all((evaluate(a, witness) * evaluate(b, witness) - evaluate(c, witness)) % P == 0
                   for a, b, c in self.rows)


def measure():
    base = G
    counts = [0, 0]
    cases = mutations = 0
    vectors = [0, 1, 2, N - 1, N]
    sums = [None] * len(vectors)
    for window in range(64):
        table = point_table(base)
        for i, scalar in enumerate(vectors):
            x, y, infinity = table[(scalar >> (4 * window)) & 15]
            sums[i] = add_points(sums[i], None if infinity else (x, y))
        for encoding in range(2):
            gadget = Lookup(table, split=bool(encoding))
            counts[encoding] += len(gadget.rows)
            for digit, endpoint in enumerate(table):
                bits = [(digit >> j) & 1 for j in range(4)]
                witness = gadget.assignment(bits, endpoint)
                require(gadget.accepts(witness), f'wrong point at {window}/{digit}')
                cases += 1
                for j in range(len(witness) - 3, len(witness)):
                    changed = witness.copy()
                    changed[j] = (changed[j] + 1) % P
                    require(not gadget.accepts(changed), 'endpoint was unbound')
                    mutations += 1
            for j in range(4):
                bits = [0] * 4
                bits[j] = 2
                require(not gadget.accepts(gadget.assignment(bits, table[0])), 'nonbit accepted')
            witness = gadget.assignment([1, 1, 1, 1], table[15])
            for j in range(5, len(witness) - 3):
                changed = witness.copy()
                changed[j] = (changed[j] + 1) % P
                require(not gadget.accepts(changed), 'intermediate wire was unbound')
        for _ in range(4):
            base = add_points(base, base)
    twice = (int('C6047F9441ED7D6D3045406E95C07CD85C778E4B8CEF3CA7ABAC09B95C709EE5', 16),
             int('1AE168FEA63DC339A3C58419466CEAEEF7F632653266D0E1236431A950CFE52A', 16))
    require(sums == [None, G, twice, (G[0], P-G[1]), None], 'window ordering or group boundary')
    require(counts == [1152, 896] and cases == 2048, 'constraint or coverage drift')
    return {'full_rows': counts[0], 'split_rows': counts[1], 'rows_saved': counts[0]-counts[1],
            'distinct_table_entries': 1024, 'accepted_assignments': cases,
            'rejected_output_mutations': mutations}


def replay(relative, expected=None):
    path = ROOT / relative
    run = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True,
                         text=True, timeout=180, check=False)
    require(run.returncode == 0, f'{relative} failed: {(run.stderr + run.stdout)[-1800:]}')
    if expected:
        # The producer may print progress or library diagnostics before its JSON.
        decoder = json.JSONDecoder()
        records = []
        for i, char in enumerate(run.stdout):
            if char == '{':
                try:
                    record, _ = decoder.raw_decode(run.stdout, i)
                except ValueError:
                    continue
                if isinstance(record, dict) and all(record.get(k) == v for k, v in expected.items()):
                    records.append(record)
                    break
        require(bool(records), f'{relative} output did not reproduce {expected}')
    return {'file': relative, 'sha256': hashlib.sha256(path.read_bytes()).hexdigest(), 'exit': 0}


def record(measured):
    heading = '== Four-bit account-point lookups for SIT-BIP-0501'
    section = (heading + '\n\nAcross 64 four-bit windows, the full multilinear lookup used '
               + str(measured['full_rows']) + ' rank-one constraints. Splitting each coordinate table '
               'on its high bit used ' + str(measured['split_rows']) + '. Both counts include four '
               'digit-bit checks and three output bindings per window. The verifier checked the '
               'two affine coordinates and the infinity flag at all 1,024 entries. Z3 established '
               'the lookup identity for arbitrary integer table entries. The identity also holds '
               'after reduction into the secp256k1 coordinate field.\n\nTurn 1702 measured 1,706 '
               'rows for its complete three-bit scalar-to-point circuit. Applying this lookup '
               'to a complete circuit requires pricing point additions, the scalar range check '
               'and any shared wires at the lookup boundary. Recovery-proof bytes and verification '
               'time still require a serialized proof. SIT-BIP-0501 remains under review.\n')
    original = DRAFT.read_bytes()
    prior = original.decode('utf-8')
    if heading in prior:
        require(prior.count(heading) == 1 and section in prior, 'existing archival entry differs')
        updated = original
    else:
        updated = original + b'\n\n' + section.encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        staged = Path(f.name)
        f.write(updated)
    try:
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)],
                           cwd=ROOT, check=True, timeout=240)
            require(pdf.stat().st_size > 0, 'empty private compile')
        require(DRAFT.read_bytes() == original, 'archival source changed during typesetting')
        if updated != original:
            shutil.copymode(DRAFT, staged)
            os.replace(staged, DRAFT)
    finally:
        staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    identity = prove_lookup_identity()
    measured = measure()
    replays = [replay('implementation/formal/release_mldsa44_hint_reference_crossover_z3.py'),
               replay('implementation/formal/release_sr1_opened_view_byte_budget_z3.py'),
               replay('implementation/crypto/sr1h_private_account_point_constraints.py',
                      {'status': 'PASS', 'smallest_tested_width_in_bits_by_row_count': 3,
                       'rows_saved_over_binary': 1360})]
    if args.record:
        record(measured)
    print(json.dumps({'status': 'PASS', 'identity_counterexample_query': identity,
                      'z3': z3.get_version_string(), 'lookups': measured, 'replays': replays,
                      'archive_recorded': args.record, 'complete_circuit_rows': None,
                      'serialized_proof_bytes': None, 'public_release_requested': False}))


if __name__ == '__main__':
    main()
