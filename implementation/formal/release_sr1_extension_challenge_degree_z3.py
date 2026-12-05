"""Check extension challenges against the reproduced SR-B row model.

Run from any directory. Add --update-draft to preview and install the archival note.
The probability calculation covers one fixed nonzero univariate polynomial and
uniform independent sampling. Fiat-Shamir security and the AIR degree are separate.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

import z3
from sympy import isprime


ROOT = Path(__file__).resolve().parents[2]
PRIOR = ROOT / 'implementation/formal/release_sr1_batch_fft_domain_z3.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
DOMAIN = 1 << 35
TARGET = 1 << 224
MARKER = '// release-sr1-extension-challenge-degree-v1'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def objects(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from objects(child)
    elif isinstance(value, list):
        for child in value:
            yield from objects(child)


def replay_model():
    run = subprocess.run([sys.executable, str(PRIOR)], cwd=ROOT, capture_output=True,
                         text=True, timeout=600)
    if run.returncode:
        raise RuntimeError((run.stdout + run.stderr)[-4000:])
    decoder = json.JSONDecoder()
    for offset, c in enumerate(run.stdout):
        if c != '{':
            continue
        try:
            report, _ = decoder.raw_decode(run.stdout, offset)
        except ValueError:
            continue
        if report.get('status') == 'PASS' and 'replays' in report:
            rows = [r for r in objects(report) if r.get('owners') == 1024
                    and 'domain_log2' in r]
            if rows:
                break
    else:
        raise ValueError('Missing 1,024-owner replay record')
    assert len(rows) == 1
    row = rows[0]
    assert (row['rows'], row['log_rows'], row['domain_log2'], row['r6_modeled_bytes']) == (446218240, 29, 35, 467688)
    for path in ('implementation/formal/release_slh128s_complete_fors_floor_z3.py',
                 'specs/drafts/sit_bip_0501_r6_batch_receipt_floor.py'):
        entry = report['replays'][path]
        assert entry['exit'] == 0 and entry['sha256'] == digest(ROOT / path)
    return row, report['replays']


def field_parameters():
    # Independent deterministic choice. A base-field FFT of size 2^35 must fit.
    k = ((1 << 64) - 2) // DOMAIN
    while not isprime(k * DOMAIN + 1):
        k -= 1
    p = k * DOMAIN + 1
    t = 2
    while pow(t, (p - 1) // 2, p) != p - 1:
        t += 1
    # Pocklington certificate with known divisor F=2^35 > sqrt(p).
    assert DOMAIN * DOMAIN > p and (p - 1) % DOMAIN == 0
    assert pow(t, p - 1, p) == 1
    assert math.gcd(pow(t, (p - 1) // 2, p) - 1, p) == 1
    omega = pow(t, (p - 1) // DOMAIN, p)
    assert pow(omega, DOMAIN // 2, p) == p - 1 and pow(omega, DOMAIN, p) == 1
    return p, t, omega


class Quartic:
    """Power basis 1,u,u²,u³ with u⁴=t. Each limb is a residue modulo p."""

    def __init__(self, p, t):
        self.p = p
        self.t = t

    def scalar(self, n):
        return (n % self.p, 0, 0, 0)

    def add(self, a, b):
        return tuple((x + y) % self.p for x, y in zip(a, b))

    def mul(self, a, b):
        product = [0] * 7
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                product[i + j] += x * y
        for i in range(4, 7):
            product[i - 4] += self.t * product[i]
        return tuple(x % self.p for x in product[:4])

    def power(self, a, n):
        result = self.scalar(1)
        while n:
            if n & 1:
                result = self.mul(result, a)
            a = self.mul(a, a)
            n //= 2
        return result

    def eval(self, coefficients, point):
        result = self.scalar(0)
        for c in reversed(coefficients):
            result = self.add(self.mul(result, point), c)
        return result


def fold_checks(p, t, omega):
    f = Quartic(p, t)
    u = (0, 1, 0, 0)
    # Rabin's quartic criterion. X^(p²)-X reduces to -2X, coprime
    # to X^4-t since p is odd and t is nonzero. X^(p⁴)-X reduces to zero.
    assert f.power(u, p * p) == (0, p - 1, 0, 0)
    assert f.power(u, p ** 4) == u
    iota = pow(omega, DOMAIN // 4, p)
    assert pow(iota, 2, p) == p - 1
    coeffs = [f.scalar(7 * j * j + 3 * j + 11) for j in range(85)]
    positions = (0, 1, 3, 17, 331, 65537, 1000003)
    generator = omega
    checks = 0
    for alpha in ((9, 1, 4, 2), (5, 7, 2, 1)):
        folded = [f.eval(coeffs[j:j + 4], alpha) for j in range(0, len(coeffs), 4)]
        for position in positions:
            x = pow(generator, position, p)
            orbit = [f.eval(coeffs, f.scalar(x * pow(iota, j, p))) for j in range(4)]
            parts = []
            for k in range(4):
                value = f.scalar(0)
                for j, y in enumerate(orbit):
                    weight = pow(iota, (-j * k) % 4, p)
                    value = f.add(value, f.mul(y, f.scalar(weight)))
                scale = pow(4 * pow(x, k, p) % p, p - 2, p)
                parts.append(f.mul(value, f.scalar(scale)))
            assert f.eval(parts, alpha) == f.eval(folded, f.scalar(pow(x, 4, p)))
            checks += 1
        coeffs = folded
        generator = pow(generator, 4, p)
    return checks


def certified_minimum(degree, p, independent_base_draws):
    # One extension draw gives D/p^k. For k independent base draws, the
    # fixed polynomial must vanish at every point, giving (D/p)^k.
    draw_count = z3.Int('draw_count')
    eligible = []
    for k in range(1, 17):
        numerator = degree ** k if independent_base_draws else degree
        eligible.append(z3.And(draw_count == k,
                               z3.IntVal(numerator * TARGET) <= z3.IntVal(p ** k)))
    solver = z3.Solver()
    solver.add(z3.Or(*eligible))
    minimum = next(k for k in range(1, 17)
                   if (degree ** k if independent_base_draws else degree) * TARGET <= p ** k)
    assert solver.check(draw_count < minimum) == z3.unsat
    assert solver.check(draw_count == minimum) == z3.sat
    return minimum


def install_note(note):
    before = DRAFT.read_bytes()
    block = (MARKER + '\n' + note.strip() + '\n').encode('utf-8')
    if MARKER.encode() in before:
        assert before.count(MARKER.encode()) == 1 and block in before
        return 'verified existing section'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        preview = Path(tmp) / 'preview.pdf'
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
            candidate = Path(out.name)
        try:
            candidate.write_bytes(before + b'\n\n' + block)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(preview)],
                           cwd=ROOT, check=True, timeout=240)
            assert preview.read_bytes()[:5] == b'%PDF-'
            if DRAFT.read_bytes() != before:
                raise RuntimeError('Archival source changed during preview')
            candidate.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'appended after preview compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    assert digest(PUBLIC) == PUBLIC_HASH
    row, replays = replay_model()
    p, t, omega = field_parameters()
    checks = fold_checks(p, t, omega)
    budgets = {}
    for name, bits in [('padded_trace', row['log_rows']), ('evaluation_domain', row['domain_log2'])]:
        degree = (1 << bits) - 1
        budgets[name] = {'degree': degree, 'extension_degree': certified_minimum(degree, p, False),
                         'independent_base_draws': certified_minimum(degree, p, True)}
    assert (budgets['padded_trace']['extension_degree'], budgets['padded_trace']['independent_base_draws']) == (4, 7)
    assert (budgets['evaluation_domain']['extension_degree'], budgets['evaluation_domain']['independent_base_draws']) == (5, 8)
    cap = p ** 4 // TARGET
    d = z3.Int('residual_degree')
    solver = z3.Solver()
    solver.add(d >= 1, (d <= cap) != (d * TARGET <= p ** 4))
    assert solver.check() == z3.unsat
    note = f'''== SR-1 batch recovery and the degree of a verifier challenge

The 1,024-owner R6 replay gives 446,218,240 modeled rows. Padding uses 2²⁹ rows and rate 1/64 gives 2³⁵ evaluation points. The archived 467,688 bytes are a modeled receipt floor. The row count, domain size, and degree of a polynomial checked by the verifier serve different purposes.

For one nonzero univariate polynomial fixed before a uniform challenge, the root-count bound is its degree divided by the field size. Over the 64-bit prime {p}, a quartic extension gives a bound at most 2⁻²²⁴ for every degree through {cap}. At degree 2²⁹−1, one quartic draw meets this target. Checking the same fixed polynomial at independent base-field points takes seven draws for the product bound to meet it. At degree 2³⁵−1 the corresponding counts are one degree-five extension draw or eight independent base draws. These counts describe sampled field elements. A transcript-derived challenge has no explicit challenge field on the wire.

The executable constructs the quartic field with the relation u⁴ = {t}, certifies irreducibility, and checks two radix-4 folds against coefficient evaluation at seven positions per round. The second round uses the extension-valued coefficients produced by the first. Applying the calculation to SR-1 requires the residual degree from its actual constraints, a transcript that fixes the polynomial before sampling, and an error budget for the complete verifier. Full-transcript privacy and spend binding remain under review.'''
    archive = install_note(note) if args.update_draft else 'check only'
    print(json.dumps({'status': 'PASS', 'row_model': row, 'replays': replays,
                      'prior_driver_sha256': digest(PRIOR), 'public_v07_sha256': digest(PUBLIC),
                      'field_prime': str(p), 'quartic_nonresidue': t, 'domain_generator': str(omega),
                      'quartic_max_degree_at_target': cap, 'fold_equalities': checks,
                      'degree_budgets': budgets, 'archive': archive, 'z3_version': z3.get_version_string(),
                      'scope': 'One fixed residual and uniform draws. No end-to-end soundness or proof-size claim.'}, sort_keys=True))


if __name__ == '__main__':
    main()
