import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798, 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
TOP = 16**63
BASELINE = 1706
MARK = '// release-sr1h-offset-window-account-point-v1'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    slope = (3*x*x * pow(2*y, -1, P) if x == u else (v-y) * pow((u-x) % P, -1, P)) % P
    q = (slope*slope - x - u) % P
    return q, (slope*(x-q)-y) % P


def times(k, a):
    if k < 0:
        return times(-k, (a[0], -a[1] % P))
    total = None
    while k:
        if k & 1:
            total = add(total, a)
        a = add(a, a)
        k >>= 1
    return total


def openssl_point(k):
    require(0 < k < N, 'OpenSSL fixture scalar out of range')
    der = bytes.fromhex('302e0201010420') + k.to_bytes(32, 'big') + bytes.fromhex('a00706052b8104000a')
    proc = subprocess.run(['openssl', 'ec', '-inform', 'DER', '-pubout', '-outform', 'DER', '-conv_form', 'uncompressed'], input=der, capture_output=True, check=True, timeout=10)
    prefix = bytes.fromhex('3056301006072a8648ce3d020106052b8104000a03420004')
    require(proc.stdout.startswith(prefix) and len(proc.stdout) == len(prefix)+64, 'unexpected secp256k1 SPKI')
    return int.from_bytes(proc.stdout[-64:-32], 'big'), int.from_bytes(proc.stdout[-32:], 'big')


def bounds():
    # Before window i the accumulator scalar is low - 2*S, S = 16**i.
    # Adding (digit-30)*S leaves the same invariant at scale 16*S.
    s, low, step = z3.Ints('scale low step')
    acc = low - 2*s
    solver = z3.Solver()
    solver.add(s >= 1, s <= 16**62, low >= 0, low < s, step >= -30*s, step <= -15*s)
    solver.add(z3.Or(acc >= 0, acc <= -N, step >= 0, step <= -N, acc-step <= 0, acc-step >= N, acc+step <= -N, acc+step >= 0))
    require(solver.check() == z3.unsat, 'ordinary-window separation failed')
    digit = z3.Int('digit')
    solver = z3.Solver()
    solver.add(acc + (digit-30)*s != low + digit*s - 2*(16*s))
    require(solver.check() == z3.unsat, 'offset induction failed')
    solver = z3.Solver()
    solver.add(digit >= 0, digit < 16, ((digit+2)*TOP) % N == 0)
    require(solver.check() == z3.unsat, 'infinite top table entry')
    return {'ordinary_window_separation': 'unsat', 'offset_induction': 'unsat', 'infinite_top_entry': 'unsat'}


class Linear(dict):
    # Wire zero is the field constant one. Coefficients are canonical modulo P.
    def __add__(self, other):
        out = Linear(self)
        for wire, coefficient in form(other).items():
            value = (out.get(wire, 0) + coefficient) % P
            if value:
                out[wire] = value
            else:
                out.pop(wire, None)
        return out

    __radd__ = __add__

    def __rmul__(self, coefficient):
        return Linear({i: (coefficient*v) % P for i, v in self.items() if (coefficient*v) % P})

    def __sub__(self, other):
        return self + (-1)*form(other)

    def __rsub__(self, other):
        return form(other) + (-1)*self


def form(value):
    if isinstance(value, Linear):
        return value
    return Linear({0: value % P}) if value % P else Linear()


class System:
    def __init__(self):
        self.assignment = [1]
        self.rows = []

    def wire(self, value):
        i = len(self.assignment)
        self.assignment.append(value % P)
        return Linear({i: 1})

    def value(self, expr):
        return sum(coef*self.assignment[i] for i, coef in form(expr).items()) % P

    def constrain(self, left, right, output, label):
        self.rows.append((form(left), form(right), form(output), label))

    def product(self, left, right, label):
        output = self.wire(self.value(left)*self.value(right))
        self.constrain(left, right, output, label)
        return output

    def failures(self):
        return [label for a, b, c, label in self.rows if (self.value(a)*self.value(b)-self.value(c)) % P]


def coefficients(values):
    result = list(values)
    for bit in (1, 2, 4, 8):
        for mask in range(16):
            if mask & bit:
                result[mask] = (result[mask] - result[mask ^ bit]) % P
    return result


def tables():
    result = []
    base = G
    for i in range(64):
        start = 2 if i == 63 else -30
        points = [times(start+j, base) for j in range(16)]
        require(all(q is not None for q in points), 'unexpected infinity in table')
        cx, cy = (coefficients([q[axis] for q in points]) for axis in range(2))
        for digit, point in enumerate(points):
            masks = [m for m in range(16) if (m & digit) == m]
            require(tuple(sum(c[m] for m in masks) % P for c in (cx, cy)) == point, 'table interpolation')
        result.append((cx, cy))
        base = times(16, base)
    return result


def lookup(r, bits, table):
    products = [form(1)]
    for mask in range(1, 16):
        bit = mask & -mask
        selector = bits[bit.bit_length()-1]
        rest = mask ^ bit
        products.append(r.product(products[rest], selector, 'table-monomial') if rest else selector)
    return tuple(sum((v*term for v, term in zip(c, products)), form(0)) for c in table)


def build(k, fixed_tables, wrong_tangent=False):
    r = System()
    bits = [r.wire((k >> i) & 1) for i in range(256)]
    less = form(0)
    for i, bit in enumerate(bits):
        r.constrain(bit, 1-bit, 0, 'boolean')
        if (N >> i) & 1:
            less = 1-r.product(bit, 1-less, 'range')
        else:
            less = r.product(1-bit, less, 'range')
    r.constrain(less, 1, 1, 'strict-upper-bound')
    count = sum(bits, form(0))
    weight = r.value(count)
    r.constrain(count, r.wire(pow(weight, -1, P) if weight else 0), 1, 'nonzero-scalar')
    ax, ay = map(form, times(-2, G))
    top_doubled = False
    for i, table in enumerate(fixed_tables):
        bx, by = lookup(r, bits[4*i:4*i+4], table)
        dx, dy = bx-ax, by-ay
        delta = r.value(dx)
        inverse = pow(delta, -1, P) if delta else 0
        inv_wire = r.wire(inverse)
        if i == 63:
            zero = r.wire(int(delta == 0))
            r.constrain(dx, inv_wire, 1-zero, 'top-inverse')
            r.constrain(dx, zero, 0, 'top-branch')
            top_doubled = delta == 0 and r.value(dy) == 0
        else:
            r.constrain(dx, inv_wire, 1, 'ordinary-inverse')
        x, y = r.value(ax), r.value(ay)
        slope = r.value(dy)*inverse if delta else 3*x*x*pow(2*y, -1, P)
        if wrong_tangent and top_doubled:
            slope += 1
        lam = r.wire(slope)
        r.constrain(dx, lam, dy, 'chord')
        if i == 63:
            square = r.product(ax, ax, 'top-square')
            twice_y_lam = r.product(2*ay, lam, 'top-derivative')
            r.constrain(zero, twice_y_lam-3*square, 0, 'top-tangent')
        qx = r.wire(slope*slope-x-r.value(bx))
        qy = r.wire(slope*(x-r.value(qx))-y)
        r.constrain(lam, lam, qx+ax+bx, 'sum-x')
        r.constrain(lam, ax-qx, qy+ay, 'sum-y')
        ax, ay = qx, qy
    # The last two result wires are the verifier's public inputs. The caller
    # installs the independently supplied coordinates before checking the rows.
    return r, (next(iter(ax)), next(iter(ay))), top_doubled


def pinned_replays():
    pins = {
        'implementation/formal/release_mldsa44_hint_reference_crossover_z3.py': '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
        'implementation/formal/release_sr1_opened_view_byte_budget_z3.py': '59206ebec6cf203d83994cd3c1978c2ac107dd7fc404f8bf3faaef92f1cb88f3',
        'implementation/crypto/sr1h_private_account_point_constraints.py': '58f0f27f7713142cacdcd5dd2a443a794daf8084f81f8dd348c3f90a8feaae6a'}
    receipts = []
    for name, expected in pins.items():
        digest = hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
        require(digest == expected, 'source changed: '+name)
        run = subprocess.run([sys.executable, name], cwd=ROOT, capture_output=True, text=True, timeout=600)
        require(run.returncode == 0, name+' failed: '+(run.stderr+run.stdout)[-800:])
        if name.endswith('point_constraints.py'):
            decoder = json.JSONDecoder()
            result = None
            for offset, character in enumerate(run.stdout):
                if character != '{':
                    continue
                try:
                    candidate = decoder.raw_decode(run.stdout[offset:])[0]
                except ValueError:
                    continue
                if isinstance(candidate, dict) and 'smallest_tested_width_in_bits_by_row_count' in candidate:
                    result = candidate
                    break
            require(result is not None and result['smallest_tested_width_in_bits_by_row_count'] == 3 and result.get('status') == 'PASS', 'baseline verdict missing')
            panels = [v for v in result.values() if isinstance(v, dict) and isinstance(v.get('3'), dict)]
            require(any(v['3'].get('r1cs_rows') == BASELINE for v in panels), 'three-bit baseline count changed')
        receipts.append({'file': name, 'sha256': digest, 'exit': run.returncode})
    return receipts


def experiment():
    certificate = bounds()
    fixed = tables()
    # For this scalar A and B are equal at the last window because 16*TOP == 2**256.
    special = 12*TOP + (2**256-N)
    fixtures = [1, 2, 15, 16, TOP-1, TOP, special-1, special, special+1, N-2, N-1]
    fixtures += [1+int.from_bytes(hashlib.sha256(('release-point-'+str(i)).encode()).digest(), 'big') % (N-1) for i in range(16)]
    template = None
    counters = {}
    for k in fixtures:
        r, pub, doubled = build(k, fixed)
        if template is None:
            template = r.rows
            for _, _, _, label in template:
                counters[label] = counters.get(label, 0)+1
        require(r.rows == template, 'scalar-dependent constraint system')
        require(doubled == (k == special), 'unexpected final addition branch')
        point = openssl_point(k)
        for i, expected in zip(pub, point):
            r.assignment[i] = expected
        require(not r.failures(), 'OpenSSL endpoint rejected')
        for i in pub:
            saved = r.assignment[i]
            r.assignment[i] = (saved+1) % P
            require(bool(r.failures()), 'changed endpoint accepted')
            r.assignment[i] = saved
    negatives = {}
    for k in [0, N, N+1, 2**256-1]:
        r, pub, _ = build(k, fixed)
        require(r.rows == template, 'different invalid-scalar circuit')
        if k % N:
            for i, coord in zip(pub, openssl_point(k % N)):
                r.assignment[i] = coord
        failures = r.failures()
        require(('nonzero-scalar' if k == 0 else 'strict-upper-bound') in failures, 'scalar domain accepted')
        negatives[str(k)] = sorted(set(failures))
    r, _, doubled = build(special, fixed, wrong_tangent=True)
    require(r.rows == template and doubled and r.failures() == ['top-tangent'], 'tangent mutation escaped or fixture did not isolate the tangent check')
    rows = len(template)
    return {'solver': certificate, 'z3': z3.get_version_string(), 'complete_rows': rows, 'baseline_rows': BASELINE, 'rows_saved': BASELINE-rows, 'coefficient_terms': sum(len(a)+len(b)+len(c) for a,b,c,_ in template), 'rows_by_operation': counters, 'valid_openssl_points': len(fixtures), 'changed_coordinates_rejected': 2*len(fixtures), 'invalid_scalar_checks': negatives, 'tangent_mutation_rejected': True, 'table_entries_checked': 1024}


def archive(report):
    path = ROOT/'specs/drafts/SIT-BIP-0001.typ'
    before = path.read_bytes()
    paragraph = (MARK+'\n=== Private hardened-account point verification\n\n'
                 f'The four-bit offset-window circuit used {report["complete_rows"]:,} rank-one constraints over the secp256k1 base field. The three-bit reference used {BASELINE:,}. Both counts cover a nonzero scalar below the group order and both public coordinates. The new circuit includes 256 Boolean checks and all 64 point additions. Z3 established the separation bounds for the first 63 additions. OpenSSL supplied {report["valid_openssl_points"]} independent endpoints, including one requiring doubling at the final addition. The table coefficients are public constants. The count covers the account point alone. Private HMAC linkage, payment binding, serialized post-quantum proof size and verifier CPU remain open for this circuit.\n')
    block = paragraph.encode('utf-8')
    if MARK.encode() in before:
        require(before.count(MARK.encode()) == 1 and block in before, 'archival entry differs from replay')
        return 'already recorded'
    with tempfile.TemporaryDirectory(dir=path.parent) as staging:
        candidate = Path(staging)/'candidate.typ'
        # Keep the input next to the real draft so its relative imports resolve.
        with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as f:
            source = Path(f.name)
        try:
            candidate.write_bytes(before+b'\n'+block)
            shutil.copyfile(candidate, source)
            shutil.copymode(path, source)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(Path(staging)/'check.pdf')], cwd=ROOT, check=True, timeout=180)
            require(path.read_bytes() == before, 'archival draft changed during typesetting')
            os.replace(source, path)
        finally:
            source.unlink(missing_ok=True)
    return 'recorded after private compile'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    receipts = pinned_replays()
    report = experiment()
    report.update({'status': 'PASS', 'replays': receipts, 'serialized_proof_bytes': None, 'public_release_requested': False})
    report['archive'] = archive(report) if args.record else 'verification only'
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
