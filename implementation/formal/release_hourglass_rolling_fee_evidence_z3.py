"""Check how an incomplete fee archive affects the R15 rolling canary quote."""
import argparse
import hashlib
import json
import os
from fractions import Fraction as F
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3 as z


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_HASH = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
TOTAL = 2820
VSIZE = 141
PAYMENT_FEE = 1692


def expect(solver, expected, condition):
    solver.push()
    solver.add(condition)
    answer = solver.check()
    if answer != expected:
        detail = solver.model() if answer == z.sat else answer
        raise AssertionError(f'{condition}: expected {expected}, got {detail}')
    solver.pop()


def ranked(solver, groups, rank, name):
    # A value is the one-based order statistic iff fewer than rank are below
    # it and at least rank are at or below it. This also covers tied minima.
    value = z.Real(name)
    below = z.Sum([z.If(rate < value, count, 0) for rate, count in groups])
    through = z.Sum([z.If(rate <= value, count, 0) for rate, count in groups])
    solver.add(below < rank, through >= rank)
    return value


def percentiles(solver, n, missing, label):
    groups = [(z.RealVal(1), n - 2), (z.RealVal(10), 1), (missing, 1)]
    nearest_rank = (99 * n + 99) // 100
    index, remainder = divmod(99 * (n - 1), 100)
    nearest = ranked(solver, groups, nearest_rank, label + '_nearest')
    lo = ranked(solver, groups, index + 1, label + '_lo')
    hi = ranked(solver, groups, index + 2, label + '_hi')
    return nearest, ((100 - remainder) * lo + remainder * hi) / 100


def solver_quote(previous, recent):
    raw = 4 * z.If(previous >= recent, previous, recent)
    return z.If(raw < 2, 2, z.If(raw > 1000, 1000, raw))


def direct_quotes(fee_a, fee_b):
    # Independent oracle. Sort every actual block observation in each window.
    missing = F(min(fee_a, fee_b), VSIZE)
    recent = [F(1)] * 142 + [F(10), missing]
    previous = [F(1)] * (2016 - len(recent)) + recent

    def quantiles(window):
        values = sorted(window)
        n = len(values)
        i, r = divmod(99 * (n - 1), 100)
        return (values[(99 * n + 99) // 100 - 1],
                (values[i] * (100 - r) + values[i + 1] * r) / 100)

    return tuple(max(F(2), min(F(1000), 4 * max(a, b)))
                 for a, b in zip(quantiles(previous), quantiles(recent)))


def verify_fees():
    solver = z.Solver()
    a, b = z.Ints('fee_a fee_b')
    solver.add(a >= 0, b >= 0, a + b == TOTAL)
    missing = z.ToReal(z.If(a <= b, a, b)) / VSIZE
    # At the period boundary the recent window is a suffix of the previous
    # period. Both windows must use the very same missing fee allocation.
    previous = percentiles(solver, 2016, missing, 'period')
    recent = percentiles(solver, 144, missing, 'recent')
    quotes = tuple(solver_quote(p, r) for p, r in zip(previous, recent))
    expect(solver, z.sat, z.BoolVal(True))
    expect(solver, z.unsat, z.Or(*[p != 1 for p in previous]))
    upper = (F(40), F(613, 25))
    for quote, ceiling in zip(quotes, upper):
        expect(solver, z.unsat, z.Or(quote < 4, quote > z.RealVal(str(ceiling))))

    rows = []
    for fees, expected, qualifies in [((141, 2679), (F(4), F(4)), False),
                                      ((1410, 1410), upper, True)]:
        oracle = direct_quotes(*fees)
        if oracle != expected or sum(fees) != TOTAL:
            raise AssertionError((fees, oracle, expected))
        solver.push()
        solver.add(a == fees[0], b == fees[1])
        expect(solver, z.sat, z.BoolVal(True))
        for quote, actual in zip(quotes, oracle):
            expect(solver, z.unsat, quote != z.RealVal(str(actual)))
            expect(solver, z.unsat, (PAYMENT_FEE < VSIZE * quote) != z.BoolVal(qualifies))
        solver.pop()
        rows.append({'fees_sat': fees, 'quotes_sat_per_vB': list(map(str, oracle)),
                     'payment_strictly_below_quote': qualifies})
    return {'methods': ['nearest rank', 'linear interpolation at 0.99*(n-1)'],
            'previous_blocks': 2016, 'recent_blocks': 144, 'payment_vB': VSIZE,
            'payment_fee_sat': PAYMENT_FEE, 'completions': rows}


def replay():
    scripts = ['implementation/formal/migration_destination_binding_z3.py',
               'implementation/formal/first_use_input_budget_z3.py',
               'specs/drafts/sit_bip_0401_r15_rolling_canary_feerate.py']
    receipts = {}
    # Give benchmark writers private output paths during the release replay.
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        for tree in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT / tree, work / tree)
        for script in scripts:
            result = subprocess.run([sys.executable, script], cwd=work, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)
            if result.returncode:
                raise RuntimeError(f'{script} failed\n{result.stdout[-3000:]}')
            if script == scripts[-1]:
                for token in ('PASS SIT-BIP-0401 R15', 'quiet median Z R13=14 R15=7'):
                    if token not in result.stdout:
                        raise AssertionError(f'R15 replay missing {token!r}')
            receipts[script] = hashlib.sha256((work / script).read_bytes()).hexdigest()
    return receipts


def check_public():
    digest = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    lines = (PUBLIC.parent / 'SHA256SUMS.txt').read_text().splitlines()
    listed = any(line.split() and line.split()[0].lower() == digest and
                 Path(line.split()[-1].lstrip('*')).name == PUBLIC.name for line in lines)
    if digest != PUBLIC_HASH or not listed:
        raise AssertionError('Public v0.1 PDF or its manifest entry differs')
    return digest


SECTION = '''
== Reproducing the Hourglass R15 canary fee

Turn 182 reported a median advisory depth of 7 in its synthetic quiet scenario. Replaying the fee comparison for a particular block requires the historical fee observations used to price its canary. At a retarget boundary, the trailing 144 blocks are part of the preceding 2,016. A missing observation has to take the same value in both windows.

In the release fixture, every historical block contains a transaction. One recent block has a known minimum of 10 sat/vB. A second recent block retains only its total fee of 2,820 sat and two transaction sizes of 141 vB each. All remaining block minima are 1 sat/vB. Fees of 141 and 2,679 sat give the incomplete block a minimum of 1 sat/vB. Fees of 1,410 sat each give it a minimum of 10 sat/vB. The previous period's 99th percentile is 1 sat/vB in both cases.

The first allocation gives a canary quote of 4 sat/vB under both percentile conventions tested. The second gives 40 sat/vB with nearest rank and 24.52 sat/vB with linear interpolation. Consider a 141-vB standalone payment paying 1,692 sat, with its relay record available. It clears R15's strict below-quote comparison only under the second allocation. A reviewer with these retained fields must report the comparison as unresolved. These are alternative fee records consistent with the retained amounts and sizes. The check assumes the same relay evidence in each case and covers only the fee comparison.

For commitment-based migration, Turn 183 also checked how to report cached openings after a chain change. Its restored wallet counted two verified keys when the matching registration reconfirmed at the cutoff. When it reconfirmed later, the wallet counted one verified key and one unresolved identifier. Removing all timely registrations for the second identifier reduced the upper bound to one. These counts describe the active chain and establish no preference between competing owners.
'''


def archive():
    before = DRAFT.read_bytes()
    heading = SECTION.splitlines()[1].encode()
    tail = SECTION.encode()
    if heading in before and tail not in before:
        raise RuntimeError('Existing section differs. Review the archival text before replacing it.')
    candidate = before if tail in before else before.rstrip(b'\r\n') + b'\n' + tail
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        stage = Path(f.name)
        f.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as folder:
            pdf = Path(folder) / 'archival-check.pdf'
            if shutil.which('typst'):
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage), str(pdf)], check=True)
            else:
                import typst
                typst.compile(str(stage), output=str(pdf), root=str(ROOT))
            rendered = pdf.read_bytes()
            if not rendered.startswith(b'%PDF-'):
                raise AssertionError('Archival render did not produce a PDF')
        check_public()
        if before != DRAFT.read_bytes():
            raise RuntimeError('Archival draft changed during verification')
        if candidate != before:
            shutil.copymode(DRAFT, stage)
            os.replace(stage, DRAFT)
        return hashlib.sha256(rendered).hexdigest()
    finally:
        stage.unlink(missing_ok=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-archive', action='store_true')
    args = parser.parse_args()
    report = {'fee_evidence': verify_fees(), 'replayed_sources_sha256': replay(),
              'public_v01_sha256': check_public()}
    if args.update_archive:
        report['archival_render_sha256'] = archive()
    print(json.dumps(report, indent=2))
    print('PASS rolling fee evidence, both percentile conventions, migration and first-use proofs, R15 replay')
