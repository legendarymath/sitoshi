"""Reproduce the idle-rate discrepancy and delimit the R6.5 pricing proof."""
import argparse
import ast
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASE = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.1.pdf'
PUBLIC_SHA = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'
A1 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_a1_idle_anchor_audit.py'
PRIOR = ROOT / 'implementation/formal/release_m5_baseline_and_loaded_work_z3.py'
BUDGET = 4_000_000
FALCON_CHECKS = 2306
CAP = F(6, 5)
ALPHA = CAP * FALCON_CHECKS / BUDGET
CHARGE = {'FA': 1471, 'ML': 3905, 'SLH': 8033}
HISTORICAL = {'ML': F(2306, 1024), 'SLH': F(2306, 496)}
# Turn 2117 printed these rounded-up prediction inputs separately from its sample maxima.
K = {'FA': F(1), 'ML': F('1.1899785'), 'SLH': F('1.1859709')}
LOAD = {name: 1 + F(105, 100) * (k - 1) for name, k in K.items()}
# Turn 2116 printed per-core median ns in the order Falcon, ML-DSA, SLH-DSA.
ARCHIVED = {8: ('34318.5', '15802.2', '425480.8'), 28: ('34290.1', '15799.7', '425572.8'), 58: ('34213.2', '15806.1', '424928.8'), 71: ('34296.3', '15800.2', '426258.8')}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay(path):
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
    run = subprocess.run([sys.executable, str(path)], cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=240)
    require(run.returncode == 0, f'{path.name} exited {run.returncode}\n{run.stdout[-2400:]}')
    return run.stdout


def prior_receipt():
    for line in replay(PRIOR).splitlines():
        try:
            row = json.loads(line)
        except ValueError:
            continue
        if isinstance(row, dict) and row.get('status') == 'PASS' and row.get('integer_peak_exact') == '4913394647/4096000000' and row.get('baseline_ceiling_exact') == '2000000/1696063':
            return {key: row[key] for key in ('status', 'baseline_ceiling_exact', 'integer_peak_exact')}
    raise RuntimeError('Turn 2110 did not reproduce both exact fractions')


def fresh_panel():
    rows = {}
    for core, literal in re.findall(r'\bcore (\d+) ok \| median ns (\{[^{}\r\n]+\})', replay(A1)):
        stats = ast.literal_eval(literal)
        core = int(core)
        require(core not in rows, f'duplicate core {core}')
        rows[core] = tuple(str(stats[key]) for key in ('FA', 'ML', 'SLH'))
    require(len(rows) == 4, f'expected four distinct core receipts, found {len(rows)}')
    return rows


def rates(rows):
    result = {}
    for core, timings in rows.items():
        falcon, ml, slh = map(F, timings)
        require(min(falcon, ml, slh) > 0, f'invalid median on core {core}')
        result[core] = {'ML': ml / falcon, 'SLH': slh / falcon}
    return result


def rational(value):
    return z3.RealVal(str(value))


def prove(limits):
    # Enforce the work budget for any nonnegative mixture of these three checks.
    # Using fractional counts also covers integer counts and unused block weight.
    names = tuple(CHARGE)
    counts = {name: z3.Real('count_' + name) for name in names}
    solver = z3.Solver()
    solver.add(*(count >= 0 for count in counts.values()))
    solver.add(sum(counts[name] * CHARGE[name] for name in names) <= BUDGET)
    idle_rates = dict(limits, FA=F(1))
    solver.add(sum(counts[name] * rational(idle_rates[name] * LOAD[name]) for name in names) > rational(CAP * FALCON_CHECKS))
    require(solver.check() == z3.unsat, 'three-scheme conditional work budget failed')
    for name in HISTORICAL:
        idle = z3.Real('idle_' + name)
        solver = z3.Solver()
        solver.add(idle >= 0, z3.Xor(idle <= rational(limits[name]), idle * rational(LOAD[name]) * BUDGET <= rational(CHARGE[name] * CAP * FALCON_CHECKS)))
        require(solver.check() == z3.unsat, f'{name} idle-rate threshold differs from the pricing rule')


def archive(note):
    original = DRAFT.read_bytes()
    marker = b'// release-idle-rate-limits-t2117'
    addition = note.encode('utf-8')
    if marker in original:
        require(original.count(marker) == 1 and addition in original, 'different archive entry already uses this marker')
        return 'previously archived'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
        staged = Path(out.name)
    try:
        staged.write_bytes(original + addition)
        with tempfile.TemporaryDirectory() as private:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(private) / 'review.pdf')], cwd=ROOT, check=True, timeout=240)
        shutil.copymode(DRAFT, staged)
        require(DRAFT.read_bytes() == original, 'archival draft changed during private compilation')
        os.replace(staged, DRAFT)
        return 'appended after private compile'
    finally:
        staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(digest(RELEASE) == PUBLIC_SHA, 'public v1.1 digest mismatch')
    manifest = (RELEASE.parent / 'SHA256SUMS.txt').read_text().splitlines()
    require(any(line.split() and line.split()[0].lower() == PUBLIC_SHA and Path(line.split()[-1].lstrip('*')).name == RELEASE.name for line in manifest), 'v1.1 manifest entry missing')
    limits = {name: CHARGE[name] * ALPHA / LOAD[name] for name in HISTORICAL}
    for name, rate in HISTORICAL.items():
        price = rate * LOAD[name] / ALPHA
        require(-(-price.numerator // price.denominator) == CHARGE[name], f'{name} Turn 2117 price mismatch')
    prove(limits)
    previous = prior_receipt()
    fresh = fresh_panel()
    panels = {'turn_2116': rates(ARCHIVED), 'fresh': rates(fresh)}
    for label, panel in panels.items():
        for core, pair in panel.items():
            require(pair['ML'] <= limits['ML'], f'{label} core {core} ML calibration needs review')
            # This comparison uses idle timing alone. It does not multiply two measurements from separate timing runs.
            require(pair['SLH'] > CHARGE['SLH'] * ALPHA, f'{label} core {core} did not reproduce the idle-only SLH discrepancy')
    note = f'''\n\n// release-idle-rate-limits-t2117\n== Which idle verification rates do the proposed charges cover?\n\nTurn 2117 priced ML-DSA-44 at 3,905 WU and SLH-DSA-128s at 8,033 WU. Its one-sided prediction calculation addressed variation in the relative slowdown on a busy sibling thread. Its starting rates still came from Turn 33. With 2,306 Falcon checks as the honest-work unit and a 4,000,000 WU budget, the proposed charges cover idle rates up to {float(limits['ML']):.4f} Falcon checks per ML check and {float(limits['SLH']):.4f} per SLH check at the printed prediction inputs. These are conditional limits for the pricing model. The prediction calculation supplies no worst-case hardware guarantee.\n\nTurn 2116 measured SLH idle at 12.413529 Falcon units and reported an audit price of 21,310 WU. Each of its four ratios of printed per-core medians also exceeds the idle-only allowance of {float(CHARGE['SLH'] * ALPHA):.4f} Falcon checks at 8,033 WU. A fresh run of the same four-core benchmark reproduced that comparison on every core. The Z3 check proves the 1.2 work cap for mixtures of Falcon, ML and SLH conditional on their stated rate limits. The SLH timing evidence falls outside those premises. Turn 2118's separate seed-recovery calculation likewise retains its historical signature-rate assumptions. A replacement consensus charge and independent Red-Team sign-off remain open.\n'''
    result = {'status': 'PASS', 'public_v1_1_sha256': PUBLIC_SHA, 'source_sha256': {p.name: digest(p) for p in (A1, PRIOR)}, 'turn_2110_replay': previous, 'turn_2117_prices_wu': CHARGE, 'max_idle_falcon_units_at_prediction_input': {k: str(v) for k, v in limits.items()}, 'slh_max_idle_falcon_units_without_slowdown': str(CHARGE['SLH'] * ALPHA), 'fresh_median_ns_FA_ML_SLH': fresh, 'per_core_ratios_of_printed_medians': {label: {core: {k: round(float(v), 6) for k, v in values.items()} for core, values in rows.items()} for label, rows in panels.items()}, 'z3': {'threshold_disagreements': 'unsat', 'conditional_three_scheme_work_above_cap': 'unsat'}, 'archive': archive(note) if args.archive else 'check only'}
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
