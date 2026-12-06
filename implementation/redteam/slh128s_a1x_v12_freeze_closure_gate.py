#!/usr/bin/env python3
'''Red-Team SLH-A1X closure gate for the R6.5.F frozen v1.2 charge table.

Confirmation only: no new timing. Inputs are archived, verified numbers:
  * Turn 2125 SLH-A1X conservative idle anchors r_hi (bootstrap 97.5%, worst regime):
      ML 0.465118, SLH 12.730452 Falcon verifications per check.
  * Red-Team M5 99% prediction k: ML 1.1899785, SLH 1.1859709.
  * Turn 2123 A3 bounds: SLH r 16.259428 (PB99 over 5 live A1 runs), ML anchor 2.251953125.
  * Turn 2127 R6.5.F frozen table: FA 1471, FE 1641, ML 3907, SLH 28105 WU.
Work model (unchanged from A1X / M2): w_a = r_a * f(k_a), f(k) = 1 + 1.05 (k - 1), Falcon
W_FA = 1 + 1.05 * 0.0163978, alpha = 3459/5,000,000, cap = 1.2 * 2306 Falcon units per block.

Checks (exit 0 iff all pass):
  C1 A1X demand rebuilt from archive == (FA 1471, ML 807, SLH 21996).
  C2 A3 density-cap prices rebuilt == (ML 3907, SLH 28105).
  C3 frozen table >= A1X demand for every scheme.
  C4 Z3 real-relaxed block (any mix of FA/ML/SLH) above cap is unsat for the frozen table,
     under A1X work and under A3 work.
  C5 Integer max block work (FA/ML/SLH mix, 4,000,000 WU) <= 1.2 * honest under both work
     models: exact by exhaustive enumeration, bounded above by the Z3 LP optimum (which must
     itself be <= cap), and the enumerated argmax is confirmed integer-feasible by Z3.
     (Revision: the earlier z3.Optimize over Int counts had unbounded branch-and-bound runtime
     on this knapsack and timed out at 180 s on RunPod. All Z3 calls now carry a timeout and
     'unknown' fails the check.)
  C6 R6.5.F reruns unchanged with rc 0 and its frozen-table verdict.
FE-1 is not re-measured here (Falcon is the unit; FE-1 density 0.999952 per A2/A3). 0 consensus bytes.
'''
import json
import subprocess
import sys
import time
from fractions import Fraction as Fr
from math import ceil, lcm
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
F_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_f_v12_charge_freeze.py'
F_VERDICT = 'R65F_FROZEN_V12_FA1471_FE1641_ML3907_SLH28105'
Z3_TIMEOUT_MS = 30000

BLOCK, HONEST = 4000000, 2306
ALPHA = Fr(3459, 5000000)
LIM = Fr(6, 5) * HONEST
SPREAD = Fr(105, 100)
D_MAX = Fr(163978, 10000000)
W_FA = 1 + SPREAD * D_MAX
FROZEN = {'FA': 1471, 'FE': 1641, 'ML': 3907, 'SLH': 28105}
SLH_RAW = 164 + 71 + 3 + 7856
A1X_RHI = {'ML': Fr('0.465118'), 'SLH': Fr('12.730452')}
A1X_DEMAND_ARCHIVED = {'FA': 1471, 'ML': 807, 'SLH': 21996}
K99 = {'ML': Fr('1.1899785'), 'SLH': Fr('1.1859709')}
A3_R_SLH = Fr('16.259428')
A3_ANCHOR_ML = Fr('2.251953125')
A3_LIVE_SLH_RUNS = [Fr('14.3439'), Fr('12.3667'), Fr('12.7325'), Fr('12.5145'), Fr('12.5284')]
SCHEMES = ('FA', 'ML', 'SLH')

checks, findings = {}, []


def log(m):
    print('[rt-a1x-close %6.2fs] %s' % (time.time() - T0, m), flush=True)


def need(name, ok):
    checks[name] = bool(ok)


def f_of(k):
    return 1 + SPREAD * (k - 1)


def Q(fr):
    fr = Fr(fr)
    return z3.Q(fr.numerator, fr.denominator)


def z3_fraction(v):
    if z3.is_rational_value(v):
        return Fr(v.numerator_as_long(), v.denominator_as_long())
    if z3.is_int_value(v):
        return Fr(v.as_long())
    raise ValueError('non-rational z3 value %s' % v)


def relaxed_over_cap(charges, work):
    s = z3.Solver()
    s.set('timeout', Z3_TIMEOUT_MS)
    n = {a: z3.Real('n_' + a) for a in charges}
    for a in n:
        s.add(n[a] >= 0)
    s.add(z3.Sum([n[a] * charges[a] for a in n]) <= BLOCK)
    s.add(z3.Sum([n[a] * Q(work[a]) for a in n]) > Q(LIM))
    return str(s.check())


def lp_max(charges, work):
    '''Z3 LRA optimum of the real-relaxed block (upper bound on any integer block).'''
    o = z3.Optimize()
    o.set('timeout', Z3_TIMEOUT_MS)
    n = {a: z3.Real('n_' + a) for a in charges}
    for a in n:
        o.add(n[a] >= 0)
    o.add(z3.Sum([n[a] * charges[a] for a in n]) <= BLOCK)
    tot = z3.Sum([n[a] * Q(work[a]) for a in n])
    h = o.maximize(tot)
    r = o.check()
    if r != z3.sat:
        return str(r), None
    return 'sat', z3_fraction(o.upper(h))


def z3_int_feasible(charges, counts):
    s = z3.Solver()
    s.set('timeout', Z3_TIMEOUT_MS)
    n = {a: z3.Int('n_' + a) for a in charges}
    for a in n:
        s.add(n[a] == counts[a], n[a] >= 0)
    s.add(z3.Sum([n[a] * charges[a] for a in n]) <= BLOCK)
    return str(s.check())


def brute_max(charges, work):
    '''Exact integer maximum. With FA filling the remainder greedily, every (ns, nm) pair is tried.
    Works are scaled to a common integer denominator so the search is exact and fast.'''
    den = 1
    for a in SCHEMES:
        den = lcm(den, Fr(work[a]).denominator)
    wi = {a: int(Fr(work[a]) * den) for a in SCHEMES}
    cf, cm, cs = charges['FA'], charges['ML'], charges['SLH']
    best, arg = -1, None
    for ns in range(BLOCK // cs + 1):
        r1 = BLOCK - ns * cs
        base = ns * wi['SLH']
        for nm in range(r1 // cm + 1):
            r2 = r1 - nm * cm
            v = base + nm * wi['ML'] + (r2 // cf) * wi['FA']
            if v > best:
                best, arg = v, {'FA': r2 // cf, 'ML': nm, 'SLH': ns}
    return arg, Fr(best, den)


def main():
    f = {a: f_of(K99[a]) for a in ('ML', 'SLH')}
    work_a1x = {'FA': W_FA, 'ML': A1X_RHI['ML'] * f['ML'], 'SLH': A1X_RHI['SLH'] * f['SLH']}
    work_a3 = {'FA': W_FA, 'ML': A3_ANCHOR_ML * f['ML'], 'SLH': A3_R_SLH * f['SLH']}

    demand = {a: int(ceil(work_a1x[a] / ALPHA)) for a in SCHEMES}
    need('C1_a1x_demand_rebuilt', demand == A1X_DEMAND_ARCHIVED)
    log('C1 A1X demand rebuilt %s (archived %s)' % (demand, A1X_DEMAND_ARCHIVED))

    a3 = {a: int(ceil(work_a3[a] * FROZEN['FA'] / W_FA)) for a in ('ML', 'SLH')}
    need('C2_a3_prices_rebuilt', a3 == {'ML': FROZEN['ML'], 'SLH': FROZEN['SLH']})
    log('C2 A3 density prices rebuilt %s' % a3)

    need('C3_frozen_covers_a1x', all(FROZEN[a] >= demand[a] for a in SCHEMES))

    ch = {a: FROZEN[a] for a in SCHEMES}
    z = {'Z1_frozen_a1x_relaxed': relaxed_over_cap(ch, work_a1x),
         'Z2_frozen_a3_relaxed': relaxed_over_cap(ch, work_a3),
         'Z3_a1x_demand_table_relaxed': relaxed_over_cap(demand, work_a1x),
         'Z4_slh_demand_minus_1_relaxed': relaxed_over_cap({'SLH': demand['SLH'] - 1}, {'SLH': work_a1x['SLH']}),
         'Z5_v11_slh_7976_relaxed': relaxed_over_cap({'SLH': 7976}, {'SLH': work_a1x['SLH']})}
    need('C4_relaxed_cap', z['Z1_frozen_a1x_relaxed'] == 'unsat' and z['Z2_frozen_a3_relaxed'] == 'unsat'
         and z['Z3_a1x_demand_table_relaxed'] == 'unsat' and z['Z4_slh_demand_minus_1_relaxed'] == 'sat'
         and z['Z5_v11_slh_7976_relaxed'] == 'sat')
    log('C4 z3 %s' % z)

    imax = {}
    ok5 = True
    for nm, w in (('a1x', work_a1x), ('a3', work_a3)):
        cb, vb = brute_max(ch, w)
        lp_status, vlp = lp_max(ch, w)
        feas = z3_int_feasible(ch, cb)
        lp_ok = lp_status == 'sat' and vlp is not None
        bounded = lp_ok and vb <= vlp
        under = vb <= LIM and lp_ok and vlp <= LIM
        imax[nm] = {'brute_counts': cb, 'brute_ratio': round(float(vb / HONEST), 6),
                    'z3_lp_status': lp_status,
                    'z3_lp_ratio': round(float(vlp / HONEST), 6) if lp_ok else None,
                    'z3_argmax_feasible': feas, 'int_le_lp': bounded, 'under_cap': under}
        ok5 = ok5 and bounded and under and feas == 'sat'
        log('C5 %s %s' % (nm, imax[nm]))
    need('C5_integer_block_max_under_cap', ok5)

    try:
        p = subprocess.run([sys.executable, str(F_PATH)], cwd=str(ROOT), capture_output=True, text=True, timeout=60)
        frc, fok = p.returncode, (F_VERDICT in p.stdout)
    except Exception as e:
        frc, fok = repr(e)[:200], False
    need('C6_r65f_rerun_green', frc == 0 and fok)
    log('C6 R6.5.F rerun rc %s verdict_found %s' % (frc, fok))

    others = sorted(A3_LIVE_SLH_RUNS[1:])
    med_others = (others[1] + others[2]) / 2
    slh_only_a1x = (BLOCK // FROZEN['SLH']) * work_a1x['SLH'] / HONEST
    findings.append('RTA1X-N3 non-blocking: frozen SLH 28,105 WU is %.4fx the A1X demand %d WU; one A1 run (r=14.3439, '
                    '%.4fx the median %.4f of the other four) sets the PB99 r=16.259428. An all-SLH block at A1X work does %.4fx '
                    'honest work. Any cut waits for v1.3 cross-CPU T-A1-ANCHOR-01 data.'
                    % (FROZEN['SLH'] / demand['SLH'], demand['SLH'], float(A3_LIVE_SLH_RUNS[0] / med_others),
                       float(med_others), float(slh_only_a1x)))
    findings.append('RTA1X-N4 non-blocking: native ML-DSA-44 demands %d WU vs frozen 3,907 (%.2fx); the frozen charge keeps the '
                    'Turn 33 Python anchor 2.252 pending cross-CPU portable/AVX2 data.' % (demand['ML'], FROZEN['ML'] / demand['ML']))
    findings.append('RTA1X-O1 open (blocks APPROVE, not this gate): Turn 2129 reported 24 median block-cap exceedances '
                    '(max 1.909) with 0 density exceedances, scored against an idle Falcon denominator. Red-Team must still '
                    'classify whether this is a sibling-load denominator artefact or a pricing breach.')

    fails = [k for k, v in checks.items() if not v]
    verdict = 'RTA1X_CLOSED_BY_V12_FREEZE' if not fails else 'RTA1X_CLOSURE_FAILED'
    out = {'verdict': verdict, 'checks': checks, 'fails': fails, 'a1x_demand': demand, 'a3_rebuilt': a3,
           'frozen_v12': FROZEN, 'slh_raw_wu': SLH_RAW,
           'work_falcon_units': {'a1x': {a: round(float(work_a1x[a]), 6) for a in SCHEMES},
                                 'a3': {a: round(float(work_a3[a]), 6) for a in SCHEMES}},
           'z3': z, 'integer_block_max': imax, 'findings': findings,
           'closes': ['SLHA1X-F1', 'MLM5 prediction-bound demand'] if not fails else [],
           'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(out, indent=1, default=str))
    print('%s: %s | failed %s' % ('PASS' if not fails else 'FAIL', verdict, fails))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())
