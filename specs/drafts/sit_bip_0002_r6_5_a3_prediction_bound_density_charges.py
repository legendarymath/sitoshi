#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5.A3: prediction-bound Falcon-density charges for ML-DSA-44 and SLH-DSA-128s.
0 witness bytes.

Problem. A2 (Turn 2120) set ML 3,845 / SLH 21,758 WU from sample maxima: ML at the largest k from any
run (1.171849) and SLH at the largest live A1 anchor (12.6772). Red-Team ML-DSA-M5 (Turn 2117) showed that
the next run beats a sample-maximum freeze with probability 1/(n+1), and demanded the one-sided 99%
Student-t prediction bound instead (ML 3,905 / SLH 8,033 WU under the alpha rule, record anchors).
A2 never applied that bound; M5 never applied the live SLH anchor or the Falcon density cap.
Neither table satisfies both.

Rule (R6.5.A3). For each repriced scheme a, both inputs are 99% prediction bounds for the NEXT run:
  k_a = max(M5 bound, PB99(pooled Python R6.5.M3 hi95 k samples, archived + fresh))
  r_a = max(archived A1/A2 anchors, PB99(live A1 r* samples))  (ML keeps its record anchor, which dominates)
  w_a = r_a * (1 + 1.05 * (k_a - 1));   C_a = max(C_A2_a, ceil(w_a * 1471 / W_FA))
  PB99(x) = mean + t(0.99, n-1) * s * sqrt(1 + 1/n), never below the sample maximum.
Reopen rule: a charge reopens only when the pooled PB99 (same formula, all samples to date) crosses its
printed trigger. A single run above an earlier sample maximum no longer reopens anything.
Exit 0 iff archives reproduce, >= 2 live A1 runs are clean, Z3 agrees, and every invariant holds.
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
M3AP = HERE / 'sit_bip_0002_r6_5_m3_slh_contended_reprice.py'
A1P = HERE / 'sit_bip_0002_r6_5_a1_idle_anchor_audit.py'
A2P = HERE / 'sit_bip_0002_r6_5_a2_falcon_density_reprice.py'
M5P = ROOT / 'implementation' / 'redteam' / 'ml_dsa_44_m5_predictive_charge_bound_gate.py'
NL = chr(10)
N_A1 = 5
N_PY = 2
V12 = {'FA': 1471, 'FE': 1641, 'ML': 3834, 'SLH': 7976}
A2T = {'FA': 1471, 'FE': 1641, 'ML': 3845, 'SLH': 21758}
M5_DEMAND = {'ML': 3905, 'SLH': 8033}
M5_BOUND = {'ML': '1.1899785', 'SLH': '1.1859709'}
# Python R6.5.M3 live hi95 k: T2100 x2, T2112, T2117 x3 (ML); T2087/M4 archive, T2117 x3 (SLH)
PY_ARCH = {'ML': [1.169245, 1.157179, 1.171849, 1.172737, 1.167108, 1.172486],
           'SLH': [1.177911, 1.180774, 1.179888, 1.178382]}
# Native ML-DSA-M3 k_hi95: T2098, T2105, T2112 x2, T2117
NAT_ARCH = {'ML': [1.0913515, 1.0933007, 1.0943183, 1.0929075, 1.0964942],
            'SLH': [1.1689751, 1.1693139, 1.1642224]}
# SLH idle anchor in Falcon units: T2116 A1 r_med, T2120 A2 live max
R_ARCH_SLH = ['12.413529', '12.6772']
ALGS = ('ML', 'SLH')
checks = {}


def log(msg):
    sys.stderr.write('[0002-a3 %7.2fs] %s%s' % (time.time() - T0, msg, NL))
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
    t, src = tq(n - 1)
    kp = m + t * s * math.sqrt(1 + 1 / n)
    return {'n': n, 'mean': round(m, 6), 'sd': round(s, 6), 't': round(t, 4), 't_src': src,
            'pb99': round(kp, 6), 'sample_max': max(xs)}, kp


def p_next_above(xs, trig):
    n = len(xs)
    m = statistics.fmean(xs)
    s = statistics.stdev(xs)
    if s == 0:
        return 0.0
    return round(1 - statistics.NormalDist(m, s * math.sqrt(1 + 1 / n)).cdf(float(trig)), 8)


def finish(rc, verdict):
    fails = [k for k, v in checks.items() if not v]
    rc['checks'] = checks
    rc['fails'] = fails
    if fails:
        verdict = 'R65A3_FAIL'
    rc['verdict'] = verdict
    rc['runtime_s'] = round(time.time() - T0, 1)
    print(json.dumps(rc, indent=1, default=str))
    print(('PASS' if not fails else 'FAIL') + ': R6.5.A3 | ' + verdict + ' | '
          + json.dumps(rc.get('headline', {}), default=str) + ' | failed ' + str(fails)
          + ' | ' + str(rc['runtime_s']) + ' s')
    return 1 if fails else 0


def main():
    rc = {'spec': 'SIT-BIP-0002 R6.5.A3: 99% prediction-bound k and anchor under the Falcon density cap; 0 witness bytes',
          'rule': 'C_a = max(C_A2_a, ceil(r_PB99 * (1 + 1.05*(k_PB99 - 1)) * 1471 / W_FA)); reopen only if pooled PB99 crosses trigger'}
    srcs = (M2P, M3AP, A1P, A2P, M5P)
    if not need('S0_sources_present', all(p.exists() for p in srcs)):
        return finish(rc, 'R65A3_FAIL')
    rc['sources_sha256_16'] = {p.name: hashlib.sha256(p.read_bytes()).hexdigest()[:16] for p in srcs}
    m2 = load('r65m2_a3', M2P)
    a2 = load('r65a2_a3', A2P)
    m5 = load('rtmlm5_a3', M5P)
    need('S1_a2_v12_constant', a2.V12 == V12)
    alpha, W_FA, W_FE = m2.ALPHA, m2.W_FA, m2.W_FE
    d_fa = W_FA / V12['FA']
    W5 = {'ML': m2.W_ML, 'SLH': m2.W_SLH}
    w_rec_ml = max(Fr(m2.H['FA'], m2.H['ML']), Fr(m2.W_ML))

    # A: Red-Team M5's archived bound and demand reproduce from the archived samples
    kb_arch = {}
    for a in ALGS:
        _, kb_arch[a] = m5.pred(PY_ARCH[a])
    need('A1_m5_bounds_reproduce', all(kb_arch[a] == Fr(M5_BOUND[a]) for a in ALGS))
    need('A2_m5_demand_reproduces', {a: m2.creq(kb_arch[a], W5[a]) for a in ALGS} == M5_DEMAND)
    log('A: archive bounds %s | M5 demand %s' % ({a: float(kb_arch[a]) for a in ALGS},
                                                 {a: m2.creq(kb_arch[a], W5[a]) for a in ALGS}))

    # B: fresh Python R6.5.M3 runs (unchanged harness), pooled with the archive
    py_fresh = []
    for i in range(N_PY):
        code, so, se, secs = m5.run(M3AP)
        r = m5.receipt_in(so, m5.M3A_KEYS)
        info = {'run': i, 'rc': code, 'seconds': secs}
        if code == 0 and r is not None and r.get('worst_hi95_by_arm') and r.get('fails') == []:
            wh = r['worst_hi95_by_arm']
            info['live_hi95'] = {a: float(max(float(x) for x in wh[a].values())) for a in ALGS}
            info['verdict'] = r.get('verdict')
        else:
            info['tail'] = (se or '')[-300:]
        py_fresh.append(info)
        log('B: python M3 run %d rc %s %.1fs | %s | live hi95 %s' % (i, code, secs, info.get('verdict'), info.get('live_hi95')))
    good_py = [x for x in py_fresh if 'live_hi95' in x]
    pool = {a: PY_ARCH[a] + [x['live_hi95'][a] for x in good_py] for a in ALGS}
    p_pool, kb = {}, {}
    for a in ALGS:
        p_pool[a], kbp = m5.pred(pool[a])
        kb[a] = max(kbp, Fr(M5_BOUND[a]))
    rc['python_runs'] = py_fresh
    rc['k_prediction'] = p_pool

    # C: live A1 reruns (unchanged), prediction bound on the SLH anchor
    a1_runs, r_live = [], {'ML': [], 'SLH': []}
    for i in range(N_A1):
        info, rec = a2.run_a1(i)
        if info['ok']:
            try:
                row = {a: a2.live_r(rec, a)[0] for a in ALGS}
                info['breach'] = rec['headline']['breach']
                for a in ALGS:
                    r_live[a].append(row[a])
                info['r_star'] = {a: float(row[a]) for a in ALGS}
            except (KeyError, TypeError, StopIteration, ValueError) as e:
                info['ok'] = False
                info['err'] = str(e)[:120]
        a1_runs.append(info)
        log('C: A1 run %d rc %s ok %s %s r* %s' % (i, info['rc'], info['ok'], info.get('verdict'), info.get('r_star')))
    rc['a1_runs'] = a1_runs
    if not need('L1_two_or_more_clean_a1_runs', len(r_live['SLH']) >= 2):
        return finish(rc, 'R65A3_FAIL')
    need('L2_every_clean_run_reproduces_slh_breach', all('SLH' in x.get('breach', []) for x in a1_runs if x['ok']))
    r_floats = [float(v) for v in r_live['SLH']]
    p_r, kp_r = pb99(r_floats, m5.tq)
    r_bound = max(a2.up6(kp_r), max(r_live['SLH']), max(Fr(x) for x in R_ARCH_SLH))
    anchor = {'ML': max([w_rec_ml] + r_live['ML']), 'SLH': r_bound}
    rc['r_prediction_slh'] = p_r

    # D: works at the bounds and the density-capped table
    fk = {a: m2.factor(kb[a]) for a in ALGS}
    works = {'FA': W_FA, 'FE': W_FE, 'ML': anchor['ML'] * fk['ML'], 'SLH': anchor['SLH'] * fk['SLH']}
    cap = {a: ceil(works[a] * V12['FA'] / W_FA) for a in works}
    palpha = {a: ceil(works[a] / alpha) for a in works}
    new = {a: max(A2T[a], cap[a]) for a in A2T}
    need('C1_no_charge_lowered_vs_a2_and_v12', all(new[a] >= A2T[a] >= V12[a] for a in A2T))
    need('C2_fa_fe_unchanged', new['FA'] == 1471 and new['FE'] == 1641)
    need('C3_covers_m5_demand', all(new[a] >= M5_DEMAND[a] for a in ALGS))
    need('C4_bounds_cover_every_sample',
         all(Fr(str(k)) <= kb[a] for a in ALGS for k in pool[a] + NAT_ARCH[a])
         and all(v <= r_bound for v in r_live['SLH']))
    need('C5_cap_implies_alpha_rule', all(works[a] <= new[a] * alpha for a in new))
    dens = {a: works[a] / new[a] for a in new}
    need('D1_falcon_is_densest', all(dens[a] <= d_fa for a in new))
    need('D2_repriced_charges_tight_at_c_minus_1',
         all(works[a] / (new[a] - 1) > d_fa for a in ALGS if new[a] > A2T[a]))

    # E: Z3 (M2 joint model) at the prediction-bound works
    z = {'Z1_a3_table_at_bound': m2.z3_joint(new, works), 'Z2_a2_table_at_bound': m2.z3_joint(A2T, works)}
    for a in ALGS:
        z['Z3_%s_alpha_min_minus_1' % a] = m2.z3_joint({a: palpha[a] - 1}, {a: works[a]})
        z['Z4_%s_alpha_min' % a] = m2.z3_joint({a: palpha[a]}, {a: works[a]})
    rc['z3'] = z
    need('E1_z3_a3_unsat_at_bound', z['Z1_a3_table_at_bound'] == 'unsat')
    exp2 = 'sat' if any(A2T[a] < palpha[a] for a in ALGS) else 'unsat'
    need('E2_z3_a2_matches_integer_test', z['Z2_a2_table_at_bound'] == exp2)
    need('E3_z3_alpha_rule_exact', all(z['Z3_%s_alpha_min_minus_1' % a] == 'sat' and z['Z4_%s_alpha_min' % a] == 'unsat' for a in ALGS))

    # F: block arithmetic; Falcon keeps binding the T-005 / SR-1 ceilings
    pure = {a: (m2.BLOCK // new[a]) * works[a] / m2.H['FA'] for a in new}
    need('F1_pure_blocks_le_1p2', all(pure[a] <= Fr(6, 5) for a in pure))
    need('F2_falcon_pure_block_is_max', max(pure, key=lambda a: pure[a]) == 'FA')
    b4, v4 = m5.ceiling(4000000, new)
    b25, v25 = m5.ceiling(2560000, new)
    need('F3_falcon_binds_4M_1.179201', b4 == 'FA' and round(float(v4), 6) == 1.179201)
    need('F4_falcon_binds_2560k_0.754689', b25 == 'FA' and round(float(v25), 6) == 0.754689)

    # G: reopen triggers and what a single run can do
    k_trig = {a: 1 + (new[a] * d_fa / anchor[a] - 1) / m2.SPREAD for a in ALGS}
    r_trig = new['SLH'] * d_fa / fk['SLH']
    need('G1_triggers_cover_bounds', all(kb[a] <= k_trig[a] for a in ALGS) and r_bound <= r_trig)
    p_single = {'ML_k': p_next_above(pool['ML'], k_trig['ML']), 'SLH_k': p_next_above(pool['SLH'], k_trig['SLH']),
                'SLH_r': p_next_above(r_floats, r_trig)}
    p_old = {'ML_k': round(1 / (len(pool['ML']) + 1), 4), 'SLH_k': round(1 / (len(pool['SLH']) + 1), 4),
             'SLH_r': round(1 / (len(r_floats) + 1), 4)}

    rc['table'] = {'v12': V12, 'a2': A2T, 'm5_demand': M5_DEMAND, 'a3': new,
                   'price_falcon_cap': cap, 'price_alpha_rule': palpha}
    rc['bounds'] = {'k': {a: float(kb[a]) for a in ALGS}, 'r_slh': float(r_bound), 'anchor_ml': float(anchor['ML'])}
    rc['density_rel_falcon'] = {a: round(float(dens[a] / d_fa), 6) for a in dens}
    rc['pure_block_x_honest'] = {a: round(float(pure[a]), 6) for a in pure}
    rc['ceilings'] = {'4M': [b4, round(float(v4), 6)], '2560k': [b25, round(float(v25), 6)]}
    rc['reopen'] = {'k_trigger': {a: round(float(k_trig[a]), 7) for a in ALGS}, 'r_trigger_slh': round(float(r_trig), 6),
                    'p_single_run_above_trigger_normal': p_single, 'p_next_above_max_old_rule': p_old,
                    'rule': 'reopen only when pooled PB99 over all samples to date exceeds its trigger'}
    rc['user_cost'] = {'ml_delta_vs_v12': new['ML'] - V12['ML'], 'ml_delta_vs_a2': new['ML'] - A2T['ML'],
                       'slh_delta_vs_a2': new['SLH'] - A2T['SLH'], 'slh_raw_input_wu': 8094}
    rc['scope'] = ['x86-64 pod, one liboqs build; cross-CPU anchors still pending V2 bounty T-A1-ANCHOR-01',
                   'Falcon reference W_FA keeps its archived D_MAX slowdown; a Falcon prediction bound is a separate item',
                   'prediction bound assumes exchangeable, roughly normal run-level values; 1/(n+1) also reported',
                   'ML record anchor (2.252 Falcon units) still dominates the native 0.46; no charge lowered; 0 witness bytes']
    rc['headline'] = {'a3': new, 'a2': A2T, 'm5_demand': M5_DEMAND, 'k_bound': rc['bounds']['k'],
                      'r_bound_slh': rc['bounds']['r_slh'], 'pure_block_max': ['FA', round(float(pure['FA']), 6)],
                      'k_trigger': rc['reopen']['k_trigger'], 'p_single_above_trigger': p_single}
    log('table %s | bounds %s | density/FA %s | z3 %s' % (new, rc['bounds'], rc['density_rel_falcon'], z))
    return finish(rc, 'R65A3_FA1471_FE1641_ML%d_SLH%d' % (new['ML'], new['SLH']))


if __name__ == '__main__':
    sys.exit(main())
