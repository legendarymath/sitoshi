#!/usr/bin/env python3
'''RT-C1.1: headroom of SIT-BIP-0002 C1's Falcon rows (1,613 / FE-1 1,800 WU) under live reruns.

C1 (T2512) prices Falcon-padded-512 at FA = max(C_F44, composite c_min) on the RT-A1X/A3 work
table scaled by the worst D1-compliant Falcon d_rel (T2505 distinct64, 1.0965 -> 1.09655 rounded up).
Inverting the same formula, FA = 1,613 holds only while d_rel <= 1613*CAP/w_FA ~= 1.09698, about
0.04% above that one cell, while archived distinct cells already span 1.0842..1.0965.

This gate:
  1. rederives C1's rows from archived cells with independent code (must give 1,613 / 1,800);
  2. runs C1 unchanged and checks its rows against an independent rederivation;
  3. reruns RT-D2.1 (3x) and RT-D2.2 (2x) unchanged for fresh distinct / block / ground cells;
  4. applies C1.1/C1.3 to archived + live cells and asks Z3 whether the frozen 1,613/1,800 table
     still satisfies the composite block lemma (any class mix, 0/1 SR-1 receiver, <= 4 MWU);
  5. publishes the d_rel ceilings FA=1,613 and FE=1,800 tolerate (the RT-D2.2c FE-1 pass bar).
Exit 0 iff every rerun and C1 complete and the integrity checks hold; the token reports the verdict.
0 consensus bytes. Single host, pinned core as in RT-D2.1/RT-D2.2.
'''
import hashlib
import json
import math
import subprocess
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

import z3

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
C1 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_5_c1_composite_block_closure.py'
RTD21 = HERE / 'rt_d21_falcon_block_scale_distinct_panel_gate.py'
RTD22 = HERE / 'rt_d22_falcon_ground_signature_block_gate.py'
REP21, REP22 = 3, 2

BLOCK = 4_000_000
H = 2306
LIMIT = Fr(6 * H, 5)
CAP = LIMIT / BLOCK
HEAD = 1 + Fr(3, 2) * Fr(1042, 100000)
C_FROZEN, FE_FROZEN = 1471, 1641
C_D3 = 1608
ML_ROW, SLH_ROW = 3907, 28105
C1_FA, C1_FE = 1613, 1800
ARCH = {'a1x': {'FA': '1.017218', 'ML': '0.557899', 'SLH': '15.21632'},
        'a3': {'FA': '1.017218', 'ML': '2.701167', 'SLH': '19.434397'}}
ROUND = Fr(1, 10 ** 6)
ALPHA = Fr(3459, 5_000_000)
G_MIX = 1468 * ALPHA - 1
RESERVE = 2_560_000
RCV_FU = Fr(768, 1000) * H
SLH_D_REL = Fr(98588, 100000)
UP4, UP5, UP6 = Fr(5, 100000), Fr(5, 1000000), Fr(1, 1000000)

# Archived D1-compliant median cells (Falcon / ML-DSA-44 on distinct signatures), rounded up.
ARCHIVED = {
    'D3_archived_upper_bound': LIMIT / ((BLOCK // C_D3) * HEAD),
    'T2505_distinct64': Fr('1.0965') + UP4,
    'T2505_blockN': Fr('1.0868') + UP4,
    'T2511_blockN_random': Fr('1.0857') + UP4,
    'T2511_blockG_ground': Fr('1.0859') + UP4,
    'T2510_512key': Fr('1.084197') + UP6,
}

CHECKS, FAILS = {}, []


def ck(name, ok, detail=None):
    CHECKS[name] = bool(ok)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, str(detail)[:240]))
    return ok


def price(f, start=1000):
    c = start
    while (BLOCK // c) * f > LIMIT:
        c += 1
    return c


def fe_prov(c):
    return -((-FE_FROZEN * c) // C_FROZEN)


def q(x):
    x = Fr(x)
    return z3.Q(x.numerator, x.denominator)


def works0():
    w = {c: max(Fr(ARCH[m][c]) for m in ARCH) + ROUND for c in ('FA', 'ML', 'SLH')}
    w['FE'] = (1602 * ALPHA + Fr(3, 2) * G_MIX) * w['FA'] / (1 + G_MIX)
    return w


def corrected(w0, d):
    w = dict(w0)
    w['FA'] = w0['FA'] * d
    w['FE'] = w0['FE'] * d
    w['SLH'] = w0['SLH'] * max(Fr(1), SLH_D_REL)
    return w


def lemma(prices, w, receiver=True):
    s = z3.Solver()
    s.set(timeout=30000)
    n = {c: z3.Real('n_' + c) for c in prices}
    r, wt = z3.Real('r'), z3.Real('wt')
    s.add(*[n[c] >= 0 for c in n])
    s.add(r >= 0, r <= (1 if receiver else 0), wt > 0, wt <= BLOCK)
    s.add(z3.Sum([n[c] * prices[c] for c in n]) + r * RESERVE <= wt)
    s.add(z3.Sum([n[c] * q(w[c]) for c in n]) + r * q(RCV_FU) > q(CAP) * wt)
    return str(s.check())


def cmin(w, c):
    return math.ceil(w[c] / CAP)


def rows_from(d_max, c_f44, w0):
    wc = corrected(w0, d_max)
    cm = {c: cmin(wc, c) for c in ('FA', 'FE', 'ML', 'SLH')}
    fa = max(c_f44, cm['FA'])
    fe = max(fe_prov(fa), cm['FE'])
    return {'FA': fa, 'FE': fe, 'ML': ML_ROW, 'SLH': SLH_ROW}, cm, wc


def derive(cells, w0):
    cell_C = {k: price(HEAD * d) for k, d in cells.items()}
    c_f44 = max([C_D3] + list(cell_C.values()))
    d_max = max(cells.values())
    rows, cm, wc = rows_from(d_max, c_f44, w0)
    return rows, cm, wc, cell_C, c_f44, d_max


def run_json(path, timeout):
    t = time.time()
    try:
        p = subprocess.run([sys.executable, str(path)], capture_output=True, text=True,
                           timeout=timeout, cwd=str(ROOT))
    except Exception as e:
        return None, 'error %s' % e, round(time.time() - t, 2)
    lines = p.stdout.splitlines()
    idx = [i for i, ln in enumerate(lines) if ln.startswith('PASS:') or ln.startswith('FAIL:')]
    dt = round(time.time() - t, 2)
    if not idx:
        return None, 'no status line rc=%s stderr=%s' % (p.returncode, p.stderr[-300:]), dt
    k = idx[-1]
    try:
        rep = json.loads(chr(10).join(lines[:k]))
    except Exception as e:
        return None, 'parse error %s' % e, dt
    return (rep if p.returncode == 0 else None), lines[k][:300], dt


def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest() if f.exists() else None


def emit(rep, ok_line):
    print(json.dumps(rep, indent=1, default=str))
    if FAILS:
        print('FAIL: RT-C1.1 | %s' % ','.join(FAILS))
        return 1
    print(ok_line)
    return 0


def main():
    t0 = time.time()
    pins = {'C1': sha(C1), 'RT-D2.1': sha(RTD21), 'RT-D2.2': sha(RTD22)}
    if not ck('pinned_files_present', all(pins.values()), pins):
        return emit({'pins_sha256': pins, 'checks': CHECKS, 'failures': FAILS}, '')

    w0 = works0()

    # 1. independent rederivation from archived cells
    rows_a, cm_a, wc_a, cellC_a, cf44_a, dmax_a = derive(ARCHIVED, w0)
    ck('archived_cells_reproduce_c1_1613_1800', rows_a['FA'] == C1_FA and rows_a['FE'] == C1_FE,
       rows_a)

    # 2. headroom of the frozen C1 rows
    d_comp_fa = Fr(C1_FA) * CAP / w0['FA']
    d_f11_fa = LIMIT / ((BLOCK // C1_FA) * HEAD)
    d_head_fa = min(d_comp_fa, d_f11_fa)
    d_head_fe = Fr(C1_FE) * CAP / w0['FE']
    eps = Fr(1, 10 ** 6)
    ck('fa_headroom_tight_z3', lemma({'FA': C1_FA}, corrected(w0, d_comp_fa), False) == 'unsat'
       and lemma({'FA': C1_FA}, corrected(w0, d_comp_fa * (1 + eps)), False) == 'sat')
    ck('fe_headroom_tight_z3', lemma({'FE': C1_FE}, corrected(w0, d_head_fe), False) == 'unsat'
       and lemma({'FE': C1_FE}, corrected(w0, d_head_fe * (1 + eps)), False) == 'sat')

    # 3. live reruns, unchanged
    live, runs = {}, []
    ok21 = ok22 = 0
    for i in range(REP21):
        rep, status, dt = run_json(RTD21, 200)
        v = (rep or {}).get('verdict') or {}
        good = 'd_rel_distinct64' in v and 'd_rel_blockN' in v
        runs.append({'gate': 'RT-D2.1', 'i': i, 'ok': good, 'status': status, 's': dt})
        if good:
            ok21 += 1
            live['rtd21_r%d_distinct64' % i] = Fr(str(v['d_rel_distinct64'])) + UP5
            live['rtd21_r%d_blockN' % i] = Fr(str(v['d_rel_blockN'])) + UP5
    for i in range(REP22):
        rep, status, dt = run_json(RTD22, 200)
        v = (rep or {}).get('verdict') or {}
        good = 'd_rel_blockN_random' in v and 'd_rel_blockG_ground' in v
        runs.append({'gate': 'RT-D2.2', 'i': i, 'ok': good, 'status': status, 's': dt})
        if good:
            ok22 += 1
            live['rtd22_r%d_blockN_random' % i] = Fr(str(v['d_rel_blockN_random'])) + UP5
            live['rtd22_r%d_blockG_ground' % i] = Fr(str(v['d_rel_blockG_ground'])) + UP5
    ck('all_rtd21_reruns_pass', ok21 == REP21, runs)
    ck('all_rtd22_reruns_pass', ok22 == REP22, runs)

    # 4. C1 unchanged + independent recheck of its own rows
    c1rep, c1status, c1dt = run_json(C1, 220)
    c1_rows = (c1rep or {}).get('C1_rows_wu')
    ck('c1_runs_unchanged_and_passes', c1rep is not None and isinstance(c1_rows, dict), c1status)
    c1_recheck = None
    if c1rep and isinstance(c1_rows, dict):
        rr, _, _ = rows_from(Fr(str(c1rep['d_rel_max_used'])), int(c1rep['C_F_after_D4_4']), w0)
        c1_recheck = rr
        ck('c1_rows_rederive_independently', abs(rr['FA'] - int(c1_rows['FA'])) <= 1
           and abs(rr['FE'] - int(c1_rows['FE'])) <= 1, (rr, c1_rows))

    # 5. verdict over archived + live cells
    cells = dict(ARCHIVED)
    cells.update(live)
    rows_n, cm_n, wc_n, cellC_n, cf44_n, dmax_n = derive(cells, w0)
    c1t = {'FA': C1_FA, 'FE': C1_FE, 'ML': ML_ROW, 'SLH': SLH_ROW}
    z_c1 = [lemma(c1t, wc_n, True), lemma(c1t, wc_n, False)]
    c1_holds = z_c1 == ['unsat', 'unsat'] and rows_n['FA'] <= C1_FA and rows_n['FE'] <= C1_FE
    new_rows = {'FA': max(C1_FA, rows_n['FA']), 'FE': max(C1_FE, rows_n['FE']),
                'ML': ML_ROW, 'SLH': SLH_ROW}
    z_new = [lemma(new_rows, wc_n, True), lemma(new_rows, wc_n, False)]
    ck('final_rows_composite_unsat', z_new == ['unsat', 'unsat'], (new_rows, z_new))
    ck('composite_fa_minimal', lemma({'FA': cm_n['FA']}, wc_n, False) == 'unsat'
       and lemma({'FA': cm_n['FA'] - 1}, wc_n, False) == 'sat', cm_n)
    ck('ml_slh_rows_still_cover', ML_ROW >= cm_n['ML'] and SLH_ROW >= cm_n['SLH'], cm_n)
    ck('fe_ge_additive_carry', new_rows['FE'] >= new_rows['FA'] + (FE_FROZEN - C_FROZEN), new_rows)
    ck('raise_only', new_rows['FA'] >= C1_FA and new_rows['FE'] >= C1_FE, new_rows)

    measured = {k: v for k, v in cells.items() if k != 'D3_archived_upper_bound'}
    lo, hi = min(measured.values()), max(measured.values())
    above_fa = sorted(k for k, v in cells.items() if v > d_head_fa)
    live_max = max(live.values()) if live else None
    margin = d_head_fa / dmax_a - 1

    if not c1_holds:
        token = 'RTC11_LIVE_CELL_BREACHES_C1_RAISE_REQUIRED'
    elif margin < Fr(5, 1000):
        token = 'RTC11_C1_HOLDS_ON_RERUNS_THIN_MARGIN'
    else:
        token = 'RTC11_C1_HOLDS_ON_RERUNS'
    if FAILS:
        token = 'RTC11_GATE_FAILED'

    f6 = lambda x: None if x is None else round(float(x), 6)
    rep = {
        'gate': 'RT-C1.1 (headroom of SIT-BIP-0002 C1 Falcon rows under live reruns)',
        'pins_sha256': pins,
        'runs': runs,
        'c1_status': c1status, 'c1_runtime_s': c1dt,
        'c1_reported_rows': c1_rows, 'c1_rows_independent_recheck': c1_recheck,
        'archived_rederivation': {'rows': rows_a, 'composite_c_min': cm_a, 'C_F44': cf44_a,
                                  'd_max': f6(dmax_a)},
        'headroom': {
            'FA_1613_composite_d_max': f6(d_comp_fa),
            'FA_1613_F1_1_d_max': f6(d_f11_fa),
            'FA_1613_binding_d_max': f6(d_head_fa),
            'FE_1800_composite_d_max': f6(d_head_fe),
            'margin_over_worst_archived_cell_pct': round(float(margin) * 100, 4)},
        'cells_rounded_up': {k: f6(v) for k, v in cells.items()},
        'cell_prices_F1_1': cellC_n,
        'measured_cell_span': [f6(lo), f6(hi), round(float(hi / lo), 5)],
        'live_max_d_rel': f6(live_max),
        'cells_above_FA_headroom': above_fa,
        'z3_c1_table_with_all_cells': z_c1,
        'rows_required_all_cells': rows_n,
        'composite_c_min_all_cells': cm_n,
        'raise_only_rows': new_rows,
        'falcon_checks_per_block': BLOCK // new_rows['FA'],
        'demands': {
            'RT-C1.1a': 'C1 may cite 1,613/1,800 WU only while every D1-compliant median cell stays <= %.5f (FA) and FE-1 work stays <= %.5f x its archived model (FE). Any rerun above that raises the row through C1.3.' % (float(d_head_fa), float(d_head_fe)),
            'RT-C1.1b': 'RT-D2.2c pass bar: FE-1 (0xc4) distinct+ground block panel must show FE d_rel (FE-1 verify / ML-DSA-44, applied to the archived FE work model) <= %.5f, or FE-1 rises above 1,800 WU.' % float(d_head_fe),
            'RT-C1.1c': 'Stop the noise ratchet: an open-ended max() over every receipt ever filed drifts upward with sample count, with no new cost information behind it. Freeze the Falcon price as max over a pre-registered cell set (3 pinned cores x {distinct64, blockN, blockG}) run once per release, with the C1 headroom reported next to it.'},
        'scope': 'One host; RT-D2.1/RT-D2.2 unchanged on their pinned core; archived RT-A1X/A3 work table scaled by measured d_rel. Medians are priced, as in D4.4/C1. 0 consensus bytes.',
        'veto_effect': 'R6.5 veto stands: physical arm64/apple_m/riscv64 sit-z9-report/1 panels and the FE-1 own panel remain open.',
        'checks': CHECKS,
        'checks_passed': sum(1 for v in CHECKS.values() if v),
        'checks_total': len(CHECKS),
        'failures': FAILS,
        'token': token,
        'runtime_s': round(time.time() - t0, 2),
    }
    line = 'PASS: RT-C1.1 | %s | FA1613 head d<=%.5f FE1800 head d<=%.5f | worst archived %.5f live max %s | rows FA=%d FE=%d | %d/%d checks' % (
        token, float(d_head_fa), float(d_head_fe), float(dmax_a),
        'n/a' if live_max is None else '%.5f' % float(live_max),
        new_rows['FA'], new_rows['FE'], len(CHECKS), len(CHECKS))
    return emit(rep, line)


if __name__ == '__main__':
    sys.exit(main())
