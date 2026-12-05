"""Certify conditional confirmation-depth reporting at one fixed Hourglass review."""
import argparse
import hashlib
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

from z3 import If, Ints, Reals, Solver, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
V01 = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
WINDOW = 2016
GRID = 1_000_000
ALPHA = F(1, 40)
BUDGET = F(1, 1000)
TEMPLATES_PER_YEAR = 365 * 144
DEPTHS = range(6, 13)


def migration_replay():
    path = ROOT / 'implementation/formal/migration_destination_binding_z3.py'
    run = subprocess.run([sys.executable, str(path)], cwd=ROOT, check=True, capture_output=True, text=True)
    rows = [json.loads(item) for item in re.findall(r'\{[^{}]*\}', run.stdout)]
    selected = {(r.get('query'), r.get('result')) for r in rows if r.get('bind_every_spend') is True and r.get('wait_blocks') == 12 and r.get('key_recovery_delay_blocks') == 0}
    assert {('committed_destination', 'sat'), ('different_destination', 'unsat')} <= selected, run.stdout


def prove(label, *constraints):
    solver = Solver()
    solver.add(*constraints)
    result = solver.check()
    if result != unsat:
        raise AssertionError(f'{label}: {result}')
    return label


def order_certificates():
    # Couple two races using the same uniform draw at each extension opportunity.
    # At equal total length, more extension blocks also means fewer competing blocks.
    lo, hi, total, target = Ints('lo hi total target')
    p, upper_p, draw = Reals('p upper_p draw')
    h, upper_h, q, upper_q, pickup = Reals('h upper_h q upper_q pickup')
    per, upper_per = Reals('per upper_per')
    return [
        prove('coupled extension preserves order', lo <= hi, p <= upper_p,
              lo + If(draw < p, 1, 0) > hi + If(draw < upper_p, 1, 0)),
        prove('a surviving lower path implies a surviving upper prefix', lo <= hi,
              total - lo <= lo, total - hi > hi),
        prove('a depth reached on the lower path is reached on the upper path',
              lo <= hi, lo >= target, hi < target),
        prove('one covered count bounds origin share', pickup > 0, pickup * h <= q,
              q <= upper_q, pickup * h > upper_q),
        prove('an accepted depth satisfies the conditional annual union bound',
              0 <= h, h <= upper_h, 0 <= per, per <= upper_per,
              1000 * TEMPLATES_PER_YEAR * upper_h * upper_per <= 1,
              1000 * TEMPLATES_PER_YEAR * h * per > 1),
    ]


def tail_at_most_alpha(k, grid_index):
    # P_q(K <= k), evaluated as an integer numerator with denominator GRID**WINDOW.
    if grid_index == GRID:
        return k < WINDOW
    other = GRID - grid_index
    term = other ** WINDOW
    numerator = term
    for j in range(k):
        term, remainder = divmod(term * (WINDOW - j) * grid_index, (j + 1) * other)
        assert remainder == 0
        numerator += term
    return numerator * ALPHA.denominator <= ALPHA.numerator * GRID ** WINDOW


@lru_cache(None)
def canary_upper(k):
    if not 0 <= k <= WINDOW:
        raise ValueError('count outside the observation window')
    if k == WINDOW:
        return F(1)
    low, high = 0, GRID
    while high - low > 1:
        middle = (low + high) // 2
        if tail_at_most_alpha(k, middle):
            high = middle
        else:
            low = middle
    assert tail_at_most_alpha(k, high) and not tail_at_most_alpha(k, high - 1)
    return F(high, GRID)


def race(depth, extension):
    # One origin block already exists. A tie keeps the first-seen branch eligible.
    @lru_cache(None)
    def reach(branch, competing):
        if competing > branch:
            return F(0)
        if branch == depth:
            return F(1)
        return extension * reach(branch + 1, competing) + (1 - extension) * reach(branch, competing + 1)
    return reach(1, 0)


def certificate(k, pickup, extra):
    if not (0 < pickup <= 1 and 0 <= extra <= 1):
        raise ValueError('a positive pickup lower bound and a valid extension allowance are required')
    origin = min(F(1), canary_upper(k) / pickup)
    extension = min(F(1), origin + extra)
    bounds = {z: min(F(1), TEMPLATES_PER_YEAR * origin * race(z, extension)) for z in DEPTHS}
    assert all(bounds[z] >= bounds[z + 1] for z in range(6, 12))
    selected = next((z for z in DEPTHS if bounds[z] <= BUDGET), None)
    return {'count': k, 'pickup': str(pickup), 'extra': str(extra), 'origin_upper': str(origin),
            'first_supported_depth': selected, 'annual_upper_by_depth': {z: str(v) for z, v in bounds.items()}}


def archive_section(rows):
    lines = [
        '// BEGIN release-hourglass-single-review-depth',
        '== Choosing a confirmation depth at one review',
        'At one prespecified height, a wallet can use the same upper bound on the canary rate for every confirmation depth it considers. On the event that the bound covers the true rate, it covers the input to every depth calculation simultaneously. A later review uses another count and needs its own error allocation (Turn 164).',
        'The table assumes 2,016 independent, equally eligible blocks at a constant inclusion probability. Pickup is a lower bound on the chance that an eligible origin miner includes the canary. The extra share is an assumed ceiling on additional miners extending the branch without validation. The canary count supplies no coverage guarantee for that ceiling.',
        'Each row uses a one-sided 97.5% Clopper–Pearson upper bound rounded upward to the next millionth when necessary. The first-seen race starts with one origin block. The annual probability is bounded by the expected number of successful attempts, using 52,560 template opportunities per year. The reported depth is the first tested depth from 6 through 12 with an annual upper bound at most 0.001.',
        '#table(columns: 4, [Canaries], [Pickup floor], [Extra share ceiling], [Depth],',
    ]
    for r in rows:
        depth = r['first_supported_depth']
        label = str(depth) if depth is not None else 'None through 12'
        lines.append(f"  [{r['count']}], [{r['pickup']}], [{r['extra']}], [{label}],")
    lines.extend([')', 'These conditional wallet estimates leave the deployment veto open. Turn 161 reproduced the zero-count depths. Turn 165 reverted before testing its nonzero-count predictions.', '// END release-hourglass-single-review-depth'])
    return '\n'.join(lines) + '\n'


def verify_archive(section, install):
    original = DRAFT.read_bytes()
    addition = section.encode('utf-8')
    marker = addition.splitlines()[0]
    if marker in original:
        assert original.count(marker) == 1 and addition in original, 'existing archival entry differs'
        candidate = original
    else:
        candidate = original.rstrip(b'\r\n') + b'\n\n' + addition
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as file:
        path = Path(file.name)
        file.write(candidate)
    try:
        compiler = shutil.which('typst')
        if compiler:
            with tempfile.TemporaryDirectory() as temp:
                pdf = Path(temp) / 'proof.pdf'
                subprocess.run([compiler, 'compile', '--root', str(ROOT), str(path), str(pdf)], check=True)
                assert pdf.read_bytes().startswith(b'%PDF-')
        else:
            import typst
            assert typst.compile(str(path), root=str(ROOT)).startswith(b'%PDF-')
        if DRAFT.read_bytes() != original:
            raise RuntimeError('draft changed during verification')
        if install and candidate != original:
            path.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(path, DRAFT)
    finally:
        path.unlink(missing_ok=True)
    return hashlib.sha256(candidate).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-archive', action='store_true')
    args = parser.parse_args()
    assert hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == V01
    migration_replay()
    proofs = order_certificates()
    assert race(3, F(1, 5)) == F(97, 625)
    assert race(6, F(1, 20)) == F('0.0000340936130859375')
    rows = [certificate(0, pickup, F(1, 20)) for pickup in (F(1), F(1, 2), F(1, 5))]
    assert [r['first_supported_depth'] for r in rows] == [7, 8, 9]
    for extra in (F(1, 20), F(1, 10)):
        for k in (0, 1, 5):
            if k or extra != F(1, 20):
                rows.append(certificate(k, F(1), extra))
    assert canary_upper(0) < canary_upper(1) < canary_upper(5)
    assert canary_upper(WINDOW) == 1
    assert certificate(WINDOW, F(1), F(1, 20))['first_supported_depth'] is None
    digest = verify_archive(archive_section(rows), args.update_archive)
    print(json.dumps({'z3_unsat_checks': proofs, 'certificates': rows, 'archival_candidate_sha256': digest,
                      'public_v01_sha256': V01, 'single_look_alpha': str(ALPHA)}, indent=2))
    print('PASS migration binding, race benchmarks, fixed-review depth certificates and archival render')


if __name__ == '__main__':
    main()
