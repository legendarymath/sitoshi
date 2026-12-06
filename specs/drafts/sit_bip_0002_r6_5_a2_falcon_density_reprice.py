#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5.A2: reprice SLH-DSA-128s (and ML-DSA-44) so no PQ check carries more
worst-case work per charged WU than a padded Falcon-512 check. 0 witness bytes.

Why:
  * A1 (Turn 2116) measured SLH-DSA-128s at r = 12.41 Falcon verifies idle on 4 physical cores; the R6.5
    record anchor W_SLH = 2306/496 = 4.649 (Turn 33) is stale. At 7,976 WU an all-SLH block reaches 3.2x honest.
  * Turn 2112 (Red-Team ML-DSA-M4, part E) measured ML k = 1.171849 > M6 trigger 1.1693379; under the record
    anchor that prices ML-DSA at 3,843 WU, above the frozen 3,834.
  * At 3,834 WU and k = 1.169245, ML work per WU is 0.033% above Falcon's, so M5's 'Falcon binds' held only at
    idle anchors.

Rule (R6.5.A2, Falcon density cap):
  w_a   = max(record anchor, live A1 anchor) * f(k*_a),  f(k) = 1 + 1.05*(k-1),  k*_a = max over all k sources
  C_a   = max(C_v12_a, ceil(w_a * C_FA / W_FA))       (never lowers a charge; implies w_a <= C_a*alpha)
Falcon is then the densest PQ check, so M5's Falcon-binding ceilings and the T-005 / SR-1 dispositions that
rest on them carry over unchanged.
Exit 0 iff live A1 reruns are clean, archives reprice exactly, Z3 agrees, and every invariant holds.
'''
import hashlib
import importlib.util
import json
import subprocess
import sys
import time
from fractions import Fraction as Fr
from math import ceil
from pathlib import Path

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
M2P = HERE / 'sit_bip_0002_r6_5_m2_smt_loaded_mldsa_slh_ratio.py'
M6P = HERE / 'sit_bip_0002_r6_5_m6_charge_table_freeze.py'
A1P = HERE / 'sit_bip_0002_r6_5_a1_idle_anchor_audit.py'
NL = chr(10)
RUNS = 3
V12 = {'FA': 1471, 'FE': 1641, 'ML': 3834, 'SLH': 7976}
A1_ARCHIVE = {'turn': 2116, 'verdict': 'R65A1_ANCHOR_BREACH_SLH', 'C_req': {'FA': 1471, 'ML': 786, 'SLH': 21310},
              'r_med': {'ML': '0.460886', 'SLH': '12.413529'}}
K_SRC = {'ML': {'T2100_M4_run0': '1.169245', 'T2100_M4_run1': '1.157179', 'T2112_python_M3': '1.171849',
                'T2112_native_M3_hi95': '1.0943183'},
         'SLH': {'T2100_M4_archive': '1.177911', 'T2112_python_M3': '1.177911', 'T2112_native_M3_hi95': '1.1693139'}}
M6_TRIG_ML = Fr('1.1693379')
SLH_SIG, SLH_PK = 7856, 32
checks = {}


def log(msg):
    sys.stderr.write('[0002-a2 %7.2fs] %s%s' % (time.time() - T0, msg, NL))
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


def up6(x):
    return Fr(int(ceil(Fr(x) * 1000000)), 1000000)


def csz(n):
    return 1 if n < 253 else (3 if n <= 0xffff else 5)


def w_ref(sig):
    return 164 + 71 + csz(sig) + sig


def finish(rc, verdict):
    fails = [k for k, v in checks.items() if not v]
    rc['checks'] = checks
    rc['fails'] = fails
    if fails:
        verdict = 'R65A2_FAIL'
    rc['verdict'] = verdict
    rc['runtime_s'] = round(time.time() - T0, 1)
    print(json.dumps(rc, indent=1, default=str))
    print(('PASS' if not fails else 'FAIL') + ': R6.5.A2 | ' + verdict + ' | '
          + json.dumps(rc.get('headline', {}), default=str) + ' | failed ' + str(fails)
          + ' | ' + str(rc['runtime_s']) + ' s')
    return 1 if fails else 0


def run_a1(i):
    t1 = time.time()
    cp = subprocess.run([sys.executable, str(A1P)], capture_output=True, text=True, timeout=1800, cwd=str(ROOT))
    out = cp.stdout or ''
    info = {'run': i, 'rc': cp.returncode, 'seconds': round(time.time() - t1, 1), 'ok': False}
    cut = max(out.rfind('PASS: R6.5.A1'), out.rfind('FAIL: R6.5.A1'))
    j = out.find('{')
    if cut < 0 or j < 0 or j > cut:
        info['err'] = (cp.stderr or '')[-300:]
        return info, None
    try:
        rec = json.loads(out[j:cut])
    except ValueError as e:
        info['err'] = 'json: ' + str(e)[:120]
        return info, None
    info['verdict'] = rec.get('verdict')
    info['ok'] = cp.returncode == 0 and str(rec.get('verdict', '')).startswith('R65A1_') and rec.get('verdict') != 'R65A1_FAIL'
    return info, rec


def live_r(rec, scheme):
    aud = rec['audit'][scheme]
    var = aud['variant']
    tag = next((t for t, m in rec['measured'].items() if m.get('variant') == var), None)
    cores = rec['measured'][tag]['per_core_r_med'] if tag else []
    vals = [Fr(str(aud['r_hi95']))] + [Fr(str(c)) for c in cores]
    return up6(max(vals)), aud


def main():
    rc = {'spec': 'SIT-BIP-0002 R6.5.A2: Falcon-density-capped reprice of SLH-DSA-128s and ML-DSA-44 on the A1 anchor; 0 witness bytes',
          'rule': 'C_a = max(C_v12_a, ceil(w_a * 1471 / W_FA)); w_a = max(record, live A1 anchor) * (1 + 1.05*(k*_a - 1))'}
    if not need('S0_sources_present', M2P.exists() and M6P.exists() and A1P.exists()):
        return finish(rc, 'R65A2_FAIL')
    rc['sources_sha256'] = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in (M2P, M6P, A1P)}
    m2 = load('r65m2_a2', M2P)
    m6 = load('r65m6_a2', M6P)
    need('S0b_m6_table_is_v12', m6.FROZEN == V12)
    alpha, W_FA, W_FE = m2.ALPHA, m2.W_FA, m2.W_FE
    d_fa = W_FA / V12['FA']
    W_rec = {'ML': Fr(m2.H['FA'], m2.H['ML']), 'SLH': Fr(m2.H['FA'], m2.H['SLH'])}
    kstar = {a: max(Fr(v) for v in K_SRC[a].values()) for a in K_SRC}
    fk = {a: m2.factor(kstar[a]) for a in kstar}

    # A: archived numbers reprice exactly under the alpha rule
    ml_t2112 = ceil(W_rec['ML'] * m2.factor(Fr('1.171849')) / alpha)
    slh_m4 = ceil(W_rec['SLH'] * m2.factor(Fr('1.177911')) / alpha)
    ml_m4 = ceil(W_rec['ML'] * m2.factor(Fr('1.169245')) / alpha)
    need('A1_t2112_ml_k_prices_3843', ml_t2112 == 3843)
    need('A2_m4_archive_prices_v12', slh_m4 == 7976 and ml_m4 == 3834)
    need('A3_t2112_ml_k_above_m6_trigger', Fr('1.171849') > M6_TRIG_ML)
    d_ml_v12 = W_rec['ML'] * m2.factor(Fr('1.169245')) / V12['ML']
    rc['finding_ml_v12_density_over_falcon_pct'] = round(float((d_ml_v12 / d_fa - 1) * 100), 5)
    log('archive: T2112 ML k -> %d WU; M4 -> ML %d SLH %d; ML v12 density over Falcon %+.4f%%'
        % (ml_t2112, ml_m4, slh_m4, rc['finding_ml_v12_density_over_falcon_pct']))

    # B: live A1 reruns, unchanged
    runs, recs = [], []
    for i in range(RUNS):
        info, rec = run_a1(i)
        runs.append(info)
        if info['ok']:
            recs.append(rec)
        log('A1 run %d rc %s ok %s %s %.1fs' % (i, info['rc'], info['ok'], info.get('verdict'), info['seconds']))
    rc['a1_runs'] = runs
    if not need('L1_two_or_more_clean_a1_runs', len(recs) >= 2):
        return finish(rc, 'R65A2_FAIL')
    need('L2_every_clean_run_reproduces_slh_breach', all('SLH' in r['headline']['breach'] for r in recs))
    r_live = {}
    per_run = []
    for r in recs:
        row = {}
        for a in ('ML', 'SLH'):
            v, aud = live_r(r, a)
            row[a] = {'r_star': float(v), 'variant': aud['variant'], 'C_req_a1': aud['C_req_loaded_hi95']}
            r_live[a] = max(r_live.get(a, Fr(0)), v)
        per_run.append(row)
    r_live['SLH'] = max(r_live['SLH'], up6(A1_ARCHIVE['r_med']['SLH']))
    rc['live_anchor_per_run'] = per_run

    # C: worst-case work and the density-capped table
    anchor = {a: max(W_rec[a], r_live[a]) for a in ('ML', 'SLH')}
    works = {'FA': W_FA, 'FE': W_FE, 'ML': anchor['ML'] * fk['ML'], 'SLH': anchor['SLH'] * fk['SLH']}
    price_alpha = {a: ceil(works[a] / alpha) for a in works}
    price_cap = {a: ceil(works[a] * V12['FA'] / W_FA) for a in works}
    new = {a: max(V12[a], price_cap[a]) for a in V12}
    need('C1_no_charge_lowered', all(new[a] >= V12[a] for a in V12))
    need('C2_fa_fe_unchanged', new['FA'] == 1471 and new['FE'] == 1641)
    need('C3_slh_covers_a1_archive_21310', new['SLH'] >= A1_ARCHIVE['C_req']['SLH'])
    need('C4_ml_covers_t2112_3843', new['ML'] >= 3843)
    need('C5_cap_implies_alpha_rule', all(works[a] <= new[a] * alpha for a in new))

    # D: density invariant, exact and tight
    dens = {a: works[a] / new[a] for a in new}
    need('D1_falcon_is_densest', all(dens[a] <= d_fa for a in new))
    tight = {}
    for a in ('ML', 'SLH'):
        if new[a] > V12[a]:
            tight[a] = works[a] / (new[a] - 1) > d_fa
    need('D2_repriced_charges_tight_at_c_minus_1', all(tight.values()))

    # E: Z3 joint checks (M2 model: integer checks + free filler at alpha per WU, block 4e6, LIM = 1.2*2306)
    z = {'Z1_new_table_worst_work': m2.z3_joint(new, works),
         'Z2_v12_table_worst_work': m2.z3_joint(V12, works),
         'Z3_slh_alpha_min_minus_1': m2.z3_joint({'SLH': price_alpha['SLH'] - 1}, {'SLH': works['SLH']}),
         'Z4_slh_alpha_min': m2.z3_joint({'SLH': price_alpha['SLH']}, {'SLH': works['SLH']}),
         'Z5_ml_3834_at_t2112_k': m2.z3_joint({'ML': 3834}, {'ML': W_rec['ML'] * m2.factor(Fr('1.171849'))})}
    rc['z3'] = z
    need('E1_z3_new_unsat_v12_sat', z['Z1_new_table_worst_work'] == 'unsat' and z['Z2_v12_table_worst_work'] == 'sat')
    need('E2_z3_alpha_rule_exact', z['Z3_slh_alpha_min_minus_1'] == 'sat' and z['Z4_slh_alpha_min'] == 'unsat')
    need('E3_z3_ml_3834_breaks_at_t2112_k', z['Z5_ml_3834_at_t2112_k'] == 'sat')

    # F: block arithmetic and user cost
    pure = {a: (m2.BLOCK // new[a]) * works[a] / m2.H['FA'] for a in new}
    need('F1_pure_blocks_le_1p2', all(pure[a] <= Fr(6, 5) for a in pure))
    need('F2_falcon_pure_block_is_max', max(pure, key=lambda a: pure[a]) == 'FA')
    raw_slh = w_ref(SLH_SIG)
    need('F3_slh_charge_binds_over_raw_8094', raw_slh == 8094 and new['SLH'] > raw_slh)
    trig = {'SLH_r_max_at_kstar': float(new['SLH'] * d_fa / fk['SLH']),
            'ML_k_max_record_anchor': float(1 + (new['ML'] * d_fa / W_rec['ML'] - 1) / m2.SPREAD)}

    # G: stale literal handoff (informational)
    stale = []
    for p in sorted(list(HERE.glob('*.py')) + [HERE / 'SIT-BIP-0001.typ', ROOT / 'specs' / 'proposals' / 'catalog.json']):
        if not p.exists() or p.name == Path(__file__).name:
            continue
        try:
            t = p.read_text(errors='ignore')
        except OSError:
            continue
        if any(s in t for s in ('7976', '7,976', '3834', '3,834')):
            stale.append(p.name)
    rc['stale_literal_files'] = {'count': len(stale), 'first_12': stale[:12]}

    rc['table'] = {'v12': V12, 'a2': new, 'price_alpha_rule': price_alpha, 'price_falcon_cap': price_cap}
    rc['anchor'] = {a: {'record': float(W_rec[a]), 'live': float(r_live[a]), 'used': float(anchor[a])} for a in anchor}
    rc['k_star'] = {a: float(kstar[a]) for a in kstar}
    rc['density_rel_falcon'] = {a: round(float(dens[a] / d_fa), 6) for a in dens}
    rc['pure_block_x_honest'] = {a: round(float(pure[a]), 6) for a in pure}
    rc['reopen_triggers'] = trig
    rc['user_cost'] = {'slh_input_charged_v12': max(raw_slh, V12['SLH']), 'slh_input_charged_a2': new['SLH'],
                       'slh_multiple': round(new['SLH'] / max(raw_slh, V12['SLH']), 4), 'ml_delta_wu': new['ML'] - V12['ML']}
    rc['scope'] = ['x86-64 pod, one liboqs build; cross-CPU anchors pending V2 bounty T-A1-ANCHOR-01',
                   'ML native anchor (~0.46 Falcon) would allow ~790 WU; lowering deferred, record anchor kept for ML',
                   'k sources archived from Turns 2100/2112 stdout; A1 rerun live and unchanged; 0 witness bytes']
    rc['headline'] = {'a2': new, 'v12': V12, 'live_r': {a: float(r_live[a]) for a in r_live},
                      'density_rel_falcon': rc['density_rel_falcon'], 'pure_block_max': ['FA', round(float(pure['FA']), 6)],
                      'slh_multiple': rc['user_cost']['slh_multiple']}
    log('table %s | density/FA %s | pure %s | z3 %s' % (new, rc['density_rel_falcon'], rc['pure_block_x_honest'], z))
    return finish(rc, 'R65A2_FA1471_FE1641_ML%d_SLH%d' % (new['ML'], new['SLH']))


if __name__ == '__main__':
    sys.exit(main())
