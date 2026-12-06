#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5.F: freeze the R6.5 charge table for v1.2 (directive 9 timebox). 0 witness bytes.

Why. R6.5 repricing has run 8 consecutive Architect turns (T2087 M2, T2094 M3, T2100 M4, T2105 M5,
T2109 M6, T2116 A1, T2120 A2, T2123 A3). Directive 9 caps a sub-rule loop at 6 turns. The A3 table
(FA 1471 / FE 1641 / ML 3907 / SLH 28105) is the first table that combines Red-Team M5's 99%
prediction bound with the A1 idle-anchor breach and the Falcon density cap. R6.5.F freezes it.

What this gate does (deterministic: no new timing, so any reviewer can rerun it exactly):
  A. Rebuild A3's bounds from the archived samples printed at T2123 (pooled Python k: 6 archived + 2
     fresh; SLH idle anchor r*: 5 live A1 runs) using A3's own PB99 rule and M5's pred().
  B. Recompute the table. It must equal the A3 receipt exactly when the printed bound r = 16.259428 is used, and
     land within 8 WU when the bound is rebuilt from the 4-dp r* samples.
  C. Z3 (M2 joint model): frozen table unsat at the bound works; ML and SLH tight at C-1;
     alpha rule exact. Falcon must stay the densest check and must bind 4 MWU at 1.179201 and
     2.56 MWU at 0.754689.
  D. Finding only: leave-one-out on the 14.3439 A1 run. No charge is lowered on a post-hoc exclusion.
  E. Print the v1.3 reopen triggers. Only (i) the pooled k PB99 crossing its trigger, (ii) a
     cross-CPU T-A1-ANCHOR-01 anchor PB99 crossing r_trigger, or (iii) a Red-Team A1X verdict demanding more
     than the frozen charge can reopen R6.5. A lower charge also needs (ii) and Red-Team sign-off.
Exit 0 iff every check holds.
'''
import hashlib
import importlib.util
import json
import math
import statistics
import sys
import time
from fractions import Fraction as Fr
from math import ceil
from pathlib import Path

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
M2P = HERE / 'sit_bip_0002_r6_5_m2_smt_loaded_mldsa_slh_ratio.py'
A2P = HERE / 'sit_bip_0002_r6_5_a2_falcon_density_reprice.py'
A3P = HERE / 'sit_bip_0002_r6_5_a3_prediction_bound_density_charges.py'
M5P = ROOT / 'implementation' / 'redteam' / 'ml_dsa_44_m5_predictive_charge_bound_gate.py'
A1XP = ROOT / 'implementation' / 'redteam' / 'slh128s_a1x_idle_anchor_replication_gate.py'
NL = chr(10)
ALGS = ('ML', 'SLH')
FROZEN = {'FA': 1471, 'FE': 1641, 'ML': 3907, 'SLH': 28105}
A2T = {'FA': 1471, 'FE': 1641, 'ML': 3845, 'SLH': 21758}
V12 = {'FA': 1471, 'FE': 1641, 'ML': 3834, 'SLH': 7976}
M5_BOUND = {'ML': '1.1899785', 'SLH': '1.1859709'}
A3_R_BOUND = '16.259428'
PY_POOL = {'ML': [1.169245, 1.157179, 1.171849, 1.172737, 1.167108, 1.172486, 1.168154, 1.17406],
           'SLH': [1.177911, 1.180774, 1.179888, 1.178382, 1.177301, 1.179042]}
R_SLH_A3 = [14.3439, 12.3667, 12.7325, 12.5145, 12.5284]   # T2123 A1 runs 0..4, r* SLH (4 dp)
R_ARCH_SLH = ['12.413529', '12.6772']
R65_TURNS = [2087, 2094, 2100, 2105, 2109, 2116, 2120, 2123]
RAW_SLH_INPUT_WU = 8094
checks = {}


def log(msg):
    sys.stderr.write('[0002-f %6.2fs] %s%s' % (time.time() - T0, msg, NL))
    sys.stderr.flush()


def need(name, cond):
    checks[name] = bool(cond)
    return bool(cond)


def load(name, p):
    spec = importlib.util.spec_from_file_location(name, str(p))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def pb99(xs, tq):
    n = len(xs)
    m = statistics.fmean(xs)
    s = statistics.stdev(xs)
    t, _ = tq(n - 1)
    return m + t * s * math.sqrt(1 + 1 / n)


def finish(rc, verdict):
    fails = [k for k, v in checks.items() if not v]
    rc['checks'] = checks
    rc['fails'] = fails
    rc['verdict'] = 'R65F_FAIL' if fails else verdict
    rc['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(rc, indent=1, default=str))
    print(('PASS' if not fails else 'FAIL') + ': R6.5.F | ' + rc['verdict'] + ' | '
          + json.dumps(rc.get('headline', {}), default=str) + ' | failed ' + str(fails))
    return 1 if fails else 0


def main():
    rc = {'spec': 'SIT-BIP-0002 R6.5.F: v1.2 charge-table freeze (FA 1471 / FE 1641 / ML 3907 / SLH 28105); 0 witness bytes'}
    srcs = (M2P, A2P, A3P, M5P)
    if not need('S0_sources_present', all(p.exists() for p in srcs)):
        return finish(rc, 'R65F_FAIL')
    rc['sources_sha256_16'] = {p.name: hashlib.sha256(p.read_bytes()).hexdigest()[:16] for p in srcs}
    rc['redteam_a1x_present'] = A1XP.exists()
    a3src = A3P.read_text()
    need('S1_a3_defines_same_a2_table', "A2T = {'FA': 1471, 'FE': 1641, 'ML': 3845, 'SLH': 21758}" in a3src)
    m2 = load('r65m2_f', M2P)
    a2 = load('r65a2_f', A2P)
    m5 = load('rtmlm5_f', M5P)
    W_FA, W_FE, alpha = m2.W_FA, m2.W_FE, m2.ALPHA
    d_fa = W_FA / FROZEN['FA']

    # A: bounds from archived samples
    kb, kpool = {}, {}
    for a in ALGS:
        _, kp = m5.pred(PY_POOL[a])
        kpool[a] = kp
        kb[a] = max(kp, Fr(M5_BOUND[a]))
    need('A1_k_bounds_equal_a3_receipt', all(kb[a] == Fr(M5_BOUND[a]) for a in ALGS))
    kp_r = pb99(R_SLH_A3, m5.tq)
    r_rebuilt = max(a2.up6(Fr(kp_r)), max(Fr(str(v)) for v in R_SLH_A3), max(Fr(x) for x in R_ARCH_SLH))
    r_receipt = Fr(A3_R_BOUND)
    need('A2_r_bound_rebuild_within_1e-3', abs(r_rebuilt - r_receipt) <= Fr(1, 1000))
    anchor_ml = max(Fr(m2.H['FA'], m2.H['ML']), Fr(m2.W_ML))
    fk = {a: m2.factor(kb[a]) for a in ALGS}
    log('A: k %s | r rebuilt %.6f receipt %s | ML anchor %.9f' % ({a: float(kb[a]) for a in ALGS}, float(r_rebuilt), A3_R_BOUND, float(anchor_ml)))

    # B: table
    def table(r_slh):
        works = {'FA': W_FA, 'FE': W_FE, 'ML': anchor_ml * fk['ML'], 'SLH': r_slh * fk['SLH']}
        return works, {a: max(A2T[a], ceil(works[a] * FROZEN['FA'] / W_FA)) for a in works}
    works, tab = table(r_receipt)
    _, tab_rb = table(r_rebuilt)
    need('B1_receipt_bound_reproduces_frozen_exactly', tab == FROZEN)
    need('B2_rebuilt_samples_within_8wu', all(abs(tab_rb[a] - FROZEN[a]) <= 8 for a in FROZEN))
    need('B3_no_charge_lowered_vs_a2_v12', all(FROZEN[a] >= A2T[a] >= V12[a] for a in FROZEN))

    # C: Z3 and block arithmetic
    palpha = {a: ceil(works[a] / alpha) for a in works}
    z = {'Z1_frozen_at_bound': m2.z3_joint(FROZEN, works), 'Z2_a2_at_bound': m2.z3_joint(A2T, works)}
    for a in ALGS:
        z['Z3_%s_alpha_min_minus_1' % a] = m2.z3_joint({a: palpha[a] - 1}, {a: works[a]})
        z['Z4_%s_alpha_min' % a] = m2.z3_joint({a: palpha[a]}, {a: works[a]})
    rc['z3'] = z
    need('C1_z3_frozen_unsat', z['Z1_frozen_at_bound'] == 'unsat')
    need('C2_z3_a2_sat_at_bound', z['Z2_a2_at_bound'] == 'sat')
    need('C3_z3_alpha_rule_exact', all(z['Z3_%s_alpha_min_minus_1' % a] == 'sat' and z['Z4_%s_alpha_min' % a] == 'unsat' for a in ALGS))
    dens = {a: works[a] / FROZEN[a] for a in FROZEN}
    need('C4_falcon_densest', all(dens[a] <= d_fa for a in FROZEN))
    need('C5_ml_slh_tight_at_c_minus_1', all(works[a] / (FROZEN[a] - 1) > d_fa for a in ALGS))
    pure = {a: (m2.BLOCK // FROZEN[a]) * works[a] / m2.H['FA'] for a in FROZEN}
    need('C6_pure_blocks_le_1p2_falcon_max', all(pure[a] <= Fr(6, 5) for a in pure) and max(pure, key=lambda a: pure[a]) == 'FA')
    b4, v4 = m5.ceiling(4000000, FROZEN)
    b25, v25 = m5.ceiling(2560000, FROZEN)
    need('C7_falcon_binds_4M_1.179201', b4 == 'FA' and round(float(v4), 6) == 1.179201)
    need('C8_falcon_binds_2560k_0.754689', b25 == 'FA' and round(float(v25), 6) == 0.754689)

    # D: leave-one-out finding (no charge change)
    i_max = max(range(len(R_SLH_A3)), key=lambda i: R_SLH_A3[i])
    rest = [v for i, v in enumerate(R_SLH_A3) if i != i_max]
    r_loo = max(a2.up6(Fr(pb99(rest, m5.tq))), max(Fr(str(v)) for v in rest), max(Fr(x) for x in R_ARCH_SLH))
    _, tab_loo = table(r_loo)
    need('D1_frozen_covers_loo_price', FROZEN['SLH'] >= tab_loo['SLH'])
    rc['finding_leave_one_out'] = {'dropped_run': i_max, 'dropped_r': R_SLH_A3[i_max], 'r_bound_without': round(float(r_loo), 6),
                                   'slh_price_without': tab_loo['SLH'], 'slh_frozen': FROZEN['SLH'],
                                   'slh_checks_per_block': {'frozen': m2.BLOCK // FROZEN['SLH'], 'without': m2.BLOCK // tab_loo['SLH']},
                                   'disposition': 'finding only; a post-hoc exclusion never lowers a charge. Lowering needs T-A1-ANCHOR-01 cross-CPU PB99 plus Red-Team sign-off in v1.3'}

    # E: timebox and v1.3 reopen triggers
    need('E1_timebox_exceeded_so_freeze', len(R65_TURNS) > 6)
    k_trig = {a: 1 + ((FROZEN[a] * d_fa / (anchor_ml if a == 'ML' else r_receipt)) - 1) / m2.SPREAD for a in ALGS}
    r_trig = FROZEN['SLH'] * d_fa / fk['SLH']
    need('E2_triggers_cover_bounds', all(kb[a] <= k_trig[a] for a in ALGS) and r_receipt <= r_trig)
    rc['frozen_v12'] = FROZEN
    rc['reopen_v13'] = {'k_trigger': {a: round(float(k_trig[a]), 7) for a in ALGS}, 'r_trigger_slh': round(float(r_trig), 6),
                        'pooled_k_pb99_now': {a: round(float(kpool[a]), 7) for a in ALGS},
                        'conditions': ['pooled Python k PB99 > k_trigger', 'T-A1-ANCHOR-01 cross-CPU anchor PB99 > r_trigger_slh',
                                       'Red-Team A1X demanded charge > frozen charge'],
                        'lowering': 'only with T-A1-ANCHOR-01 cross-CPU data and Red-Team sign-off'}
    rc['user_cost'] = {'slh_charge_over_raw': round(FROZEN['SLH'] / RAW_SLH_INPUT_WU, 4), 'ml_delta_vs_v12': FROZEN['ML'] - V12['ML'],
                       'slh_delta_vs_v12': FROZEN['SLH'] - V12['SLH']}
    rc['density_rel_falcon'] = {a: round(float(dens[a] / d_fa), 6) for a in dens}
    rc['pure_block_x_honest'] = {a: round(float(pure[a]), 6) for a in pure}
    rc['headline'] = {'frozen_v12': FROZEN, 'r_bound': A3_R_BOUND, 'k_bound': M5_BOUND,
                      'ceilings': {'4M': [b4, round(float(v4), 6)], '2560k': [b25, round(float(v25), 6)]},
                      'slh_loo_finding': tab_loo['SLH'], 'r65_turns': len(R65_TURNS)}
    log('table %s | rebuilt %s | loo SLH %d | z3 %s' % (tab, tab_rb, tab_loo['SLH'], z))
    return finish(rc, 'R65F_FROZEN_V12_FA1471_FE1641_ML3907_SLH28105')


if __name__ == '__main__':
    sys.exit(main())
