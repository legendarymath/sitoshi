"""Reconcile Hourglass annual-risk receipts and optionally record the verified result."""
import argparse
from decimal import Decimal, localcontext
from fractions import Fraction
import hashlib
import json
from math import comb
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASE = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_DIGEST = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
BLOCKS_PER_YEAR = 144 * 365
MARKER = '// release-editor: hourglass-annual-opportunities-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def per_attempt(depth, extension):
    # Starting one block ahead, the first loss of the race after k further
    # extensions has Catalan(k+1) admissible paths and k+2 competing blocks.
    require(depth >= 1 and 0 <= extension <= 1, 'invalid race parameters')
    ended = Fraction(0)
    for k in range(depth - 1):
        paths = comb(2 * k + 2, k + 1) // (k + 2)
        ended += paths * extension**k * (1 - extension)**(k + 2)
    return 1 - ended


def dec(value):
    return Decimal(value.numerator) / Decimal(value.denominator)


def annual_risks(origin, chance):
    with localcontext() as ctx:
        ctx.prec = 70
        h, q = dec(origin), dec(chance)
        n = Decimal(BLOCKS_PER_YEAR)
        # A fractional fixed count reproduces the historical exponent convention.
        log_survival = {
            'fixed_count': n * h * (1 - q).ln(),
            'bernoulli_per_block': n * (1 - h * q).ln(),
            'poisson_count': -n * h * q,
        }
        return {name: 1 - value.exp() for name, value in log_survival.items()}


def rat(value):
    return z3.RealVal(value.numerator) / z3.RealVal(value.denominator)


def log_bounds(x):
    # For 0 <= x < 1, bound -ln(1-x) with its positive power series.
    return x + x*x/2, x + x*x/(2*(1-x))


def certify_order(origin, chance):
    # Work with negative log survival. Loss increases strictly with this value.
    n = BLOCKS_PER_YEAR
    fixed, block, poisson = z3.Reals('fixed block poisson')
    flo, fhi = log_bounds(chance)
    blo, bhi = log_bounds(origin * chance)
    solver = z3.Solver()
    solver.add(fixed >= rat(n * origin * flo), fixed <= rat(n * origin * fhi))
    solver.add(block >= rat(n * blo), block <= rat(n * bhi))
    solver.add(poisson == rat(n * origin * chance))
    require(solver.check() == z3.sat, 'inconsistent log-survival bounds')
    solver.add(z3.Or(fixed <= block, block <= poisson))
    require(solver.check() == z3.unsat, 'risk intervals do not establish strict order')


def compare_receipts():
    require(per_attempt(1, Fraction(1, 5)) == 1, 'initial block convention')
    require(per_attempt(3, Fraction(1, 5)) == Fraction(97, 625), 'three-confirmation replay')
    # Each row gives the old-template share and the total extension share.
    fixtures = [
        ('turns_150_156', Fraction(1, 20), Fraction(1, 20), {
            'fixed_count': '0.08570275091686509',
            'bernoulli_per_block': '0.08570142424621938',
            'poisson_count': '0.08570135442298227'}),
        ('turns_139_156', Fraction(1, 100), Fraction(1, 100), {
            'fixed_count': '0.000006681740594813745',
            'poisson_count': '0.0000066817405523426075'}),
        ('turns_143_156', Fraction(1, 100), Fraction(3, 100), {
            'fixed_count': '0.0015037607636216846',
            'poisson_count': '0.001503758612466956'}),
    ]
    results = {}
    tolerance = Decimal('3e-12')
    for label, origin, extension, published in fixtures:
        q = per_attempt(6, extension)
        risks = annual_risks(origin, q)
        for model, expected in published.items():
            require(abs(risks[model] - Decimal(expected)) <= tolerance, f'{label} {model}: {risks[model]} versus {expected}')
        if label == 'turns_150_156':
            require(abs(dec(q) - Decimal('0.00003409361308593747')) < Decimal('1e-16'), 'six-confirmation replay')
            certify_order(origin, q)
            for model, expected in published.items():
                matches = [name for name, risk in risks.items() if abs(risk - Decimal(expected)) <= tolerance]
                require(matches == [model], f'ambiguous model identification at five percent: {matches}')
        results[label] = {'origin_share': str(origin), 'extension_share': str(extension), 'per_attempt_exact': str(q), 'annual': {k: str(v) for k, v in risks.items()}}
    return results


def verify_public_release():
    actual = hashlib.sha256(RELEASE.read_bytes()).hexdigest()
    require(actual == PUBLIC_DIGEST, 'public v0.1 digest mismatch')
    manifest = (RELEASE.parent / 'SHA256SUMS.txt').read_text()
    require(any(actual in row and RELEASE.name in row for row in manifest.splitlines()), 'public v0.1 manifest mismatch')
    return actual


def archival_section(results):
    values = results['turns_150_156']['annual']
    fixed, block, poisson = (Decimal(values[k]) for k in ('fixed_count', 'bernoulli_per_block', 'poisson_count'))
    return f'''{MARKER}
== Hourglass annual risk and the R12 replay

At six confirmations, the Turn 130 race gives a per-attempt probability of 0.00003409361309 when the extension share is 5%. The annual calculation also needs an assumption about how many attempts occur. With a 5% origin share and 52,560 block opportunities per year, the same conditional race gives three annual probabilities under independent attempts.

- Fixing the count at 2,628 attempts gives {fixed:.11f} (Turn 150).
- Giving each of 52,560 opportunities an independent 5% chance of starting an attempt gives {block:.11f} (Turn 150).
- Drawing the attempt count from a Poisson distribution with mean 2,628 gives {poisson:.11f}, matching the value printed by the reverted Turn 156 run.

These are modeled probabilities for old-node confirmations. A replay of Turn 134 must use its fixed-count convention. Comparisons using a different convention should name it and report their own expected value. The Turn 156 assertion stopped execution before its proposed activation depths were verified.

Turn 154 withdrew the proposed confirmation freeze during lock-in for the single-release design. Before activation an included canary is valid. From activation, upgraded full nodes reject an over-cap block. The deployment veto remains open in the council record through Turn 156.
'''


def render(source, output):
    compiler = shutil.which('typst')
    if compiler:
        subprocess.run([compiler, 'compile', '--root', str(ROOT), str(source), str(output)], check=True)
    else:
        import typst
        typst.compile(str(source), output=str(output), root=str(ROOT))
    require(output.read_bytes().startswith(b'%PDF-'), 'archival render missing PDF header')


def check_archive(section, record):
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    normalized = source.replace('\r\n', '\n')
    if MARKER in normalized:
        require(normalized.count(MARKER) == 1 and section in normalized, 'existing archival entry differs')
        candidate = original
    else:
        newline = '\r\n' if '\r\n' in source else '\n'
        candidate = original + (newline * 2 + section.replace('\n', newline)).encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        path = Path(handle.name)
    try:
        path.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as tmp:
            render(path, Path(tmp) / 'archive-check.pdf')
        require(DRAFT.read_bytes() == original, 'archival draft changed during render')
        if record and candidate != original:
            shutil.copymode(DRAFT, path)
            os.replace(path, DRAFT)
    finally:
        path.unlink(missing_ok=True)
    return {'candidate_sha256': hashlib.sha256(candidate).hexdigest(), 'matches_archival_draft': candidate == DRAFT.read_bytes()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true', help='install the verified archival section after rendering')
    args = parser.parse_args()
    migration = ROOT / 'implementation/formal/migration_destination_binding_z3.py'
    subprocess.run([sys.executable, str(migration)], cwd=ROOT, check=True)
    results = compare_receipts()
    public_digest = verify_public_release()
    archive = check_archive(archival_section(results), args.record)
    if args.record:
        require(archive['matches_archival_draft'], 'verified archive was not installed')
    print(json.dumps({'receipts': results, 'z3_reversed_order_at_five_percent': 'unsat', 'archive': archive, 'public_v01_sha256': public_digest}, indent=2))
    print('PASS migration binding, annual opportunity models, R12 receipt comparison and archival render')


if __name__ == '__main__':
    main()
