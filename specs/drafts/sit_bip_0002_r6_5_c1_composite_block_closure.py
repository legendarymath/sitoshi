#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-C1: composite block closure of the D4 Falcon freeze, plus T-005 shards 2/3.

D4 (T2508) froze Falcon at C_F = max(1,608, D3 cells) using the per-class F1-1 head
(1 + 1.5*delta_arch = 1.01563 work per check). The release block gate (RT-A1X T2134 /
RT-T005-V12) uses a different archived work table: Falcon 1.017219 Falcon units per check, FE-1
via the FE1-C2 trigger model, ML-DSA-44 2.701168, SLH-DSA-128s 19.434398, plus the SR-1 receiver
(0.768 of an honest block at a 2,560,000 WU reserve, zero slack). D4 did not reconcile the two.

C1 does four things, all raise-only, 0 consensus bytes:
  C1.1 apply D4.4 to the Red-Team T2505 D1-compliant cells (distinct64 d_rel 1.0965, blockN 1.0868)
       and to a live rerun of RT-D2.1 if it runs; C_F44 = max(1,608, repriced cells);
  C1.2 apply the D1 correction (d_rel, ML-DSA-44 as reference per D1 L3) to the Falcon-family rows
       of the composite table and require the Z3 block lemma (any class mix, 0 or 1 SR-1 receiver,
       any weight <= 4 MWU) to be unsat; the composite minimum is a second lower bound;
  C1.3 adopted rows: FA = max(C_F44, composite c_min), FE-1 = max(ceil(1641*FA/1471), composite c_min);
  C1.4 dispose the V2 T-005 shards 2 and 3 (1.25x at 4,000,000 WU) under v1.3, D4 and C1.
Scope: single-host archived work tables; community scripts are not executed (peer_ok = 0).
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
RTD21 = ROOT / 'implementation' / 'redteam' / 'rt_d21_falcon_block_scale_distinct_panel_gate.py'
D4 = HERE / 'sit_bip_0002_r6_5_d4_falcon_price_freeze.py'
RTT005 = ROOT / 'implementation' / 'redteam' / 'rt_t005_v12_frozen_table_disposition.py'

BLOCK = 4_000_000
H = 2306
LIMIT = Fr(6 * H, 5)
CAP = LIMIT / BLOCK
HEAD = 1 + Fr(3, 2) * Fr(1042, 100000)
C_FROZEN, FE_FROZEN = 1471, 1641
FE_DELTA = FE_FROZEN - C_FROZEN
C_D3, FE_D4 = 1608, 1794
ML_ROW, SLH_ROW = 3907, 28105
ARCH = {'a1x': {'FA': '1.017218', 'ML': '0.557899', 'SLH': '15.21632'},
        'a3': {'FA': '1.017218', 'ML': '2.701167', 'SLH': '19.434397'}}
ROUND = Fr(1, 10 ** 6)
ALPHA = Fr(3459, 5_000_000)
G_MIX = 1468 * ALPHA - 1
RESERVE, CARRIER = 2_560_000, 2_563_861
RCV_FU = Fr(768, 1000) * H
SLH_D_REL = Fr(98588, 100000)
T2505 = {'distinct64': Fr('1.0965'), 'blockN': Fr('1.0868')}
T2505_C64 = 1610
UP4, UP5 = Fr(5, 100000), Fr(5, 1000000)
T005 = [(2, 4_000_000, '1.25', '2e5c29ce7888'), (3, 4_000_000, '1.25', 'acaf62fa26d4')]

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


def densest(prices, w):
    dens = {c: w[c] / prices[c] for c in prices}
    c = max(dens, key=lambda k: dens[k])
    return c, dens[c]


def block_max(prices, w, wt):
    c, dmax = densest(prices, w)
    lps = []
    for r in (0, 1):
        if r and wt < CARRIER:
            continue
        lps.append((r * RCV_FU + (wt - r * RESERVE) * dmax) / H)
    wit = max(Fr(wt // prices[k]) * w[k] / H for k in prices)
    return max(lps), wit, c


def t005_rows(prices, w):
    rows, excl_all = [], True
    for shard, wt, claim, sha in T005:
        cap_n = Fr(6, 5) * wt / BLOCK
        mx, wit, c = block_max(prices, w, wt)
        zc_all, zk_all = [], []
        for r in (0, 1):
            if r and wt < CARRIER:
                continue
            B = wt - r * RESERVE
            n = {k: z3.Real('n_' + k) for k in prices}
            base = [n[k] >= 0 for k in n] + [z3.Sum([n[k] * prices[k] for k in n]) <= B]
            work = z3.Sum([n[k] * q(w[k]) for k in n]) + r * q(RCV_FU)
            s = z3.Solver(); s.set(timeout=20000)
            s.add(*base, work > q(cap_n * H)); zc_all.append(str(s.check()))
            s = z3.Solver(); s.set(timeout=20000)
            s.add(*base, work >= q(Fr(claim) * H)); zk_all.append(str(s.check()))
        excluded = Fr(claim) > mx and all(z == 'unsat' for z in zk_all)
        excl_all = excl_all and excluded
        rows.append({'shard': shard, 'sha12': sha, 'block_wu': wt, 'claim': claim,
                     'cap_ratio': float(cap_n), 'lp_max_ratio': round(float(mx), 6),
                     'integer_witness_ratio': round(float(wit), 6), 'densest_class': c,
                     'claim_excluded': excluded, 'z3_cap': zc_all, 'z3_claim': zk_all})
    return rows, excl_all


def margins(prices, w):
    _, dmax = densest(prices, w)
    m = lambda wt: Fr(6, 5) * wt / BLOCK - (RCV_FU + (wt - RESERVE) * dmax) / H
    return m(CARRIER), m(BLOCK), (CAP - dmax) / H


def run_json(path, timeout):
    try:
        p = subprocess.run([sys.executable, str(path)], capture_output=True, text=True,
                           timeout=timeout, cwd=str(ROOT))
    except Exception as e:
        return None, 'error %s' % e
    lines = p.stdout.splitlines()
    idx = [i for i, ln in enumerate(lines) if ln.startswith('PASS:') or ln.startswith('FAIL:')]
    if not idx:
        return None, 'no status line rc=%s' % p.returncode
    k = idx[-1]
    try:
        rep = json.loads(chr(10).join(lines[:k]))
    except Exception as e:
        return None, 'parse error %s' % e
    return (rep if p.returncode == 0 else None), lines[k]


def table_report(name, prices, w):
    lp4, wit4, c4 = block_max(prices, w, BLOCK)
    return {'table': name, 'prices': prices,
            'z3_any_block_with_receiver': lemma(prices, w, True),
            'z3_any_block_no_receiver': lemma(prices, w, False),
            'full_block_lp_max_ratio': round(float(lp4), 6),
            'full_block_integer_witness_ratio': round(float(wit4), 6),
            'densest_class': c4}


def main():
    t0 = time.time()
    pins = {}
    for k, f in (('D4', D4), ('RT-D2.1', RTD21), ('RT-T005-V12', RTT005)):
        pins[k] = hashlib.sha256(f.read_bytes()).hexdigest() if f.exists() else None
    ck('pinned_d4_present', pins['D4'] is not None, pins)

    d3_hi = LIMIT / ((BLOCK // C_D3) * HEAD)
    ck('d4_constants_reproduce', price(HEAD) == 1468 and price(HEAD * Fr(10935, 10000)) == 1606
       and price(HEAD * d3_hi) == C_D3, (price(HEAD), price(HEAD * Fr(10935, 10000)), price(HEAD * d3_hi)))

    live, live_status = run_json(RTD21, 600) if pins['RT-D2.1'] else (None, 'missing')
    cells = {'D3_archived_upper_bound': d3_hi,
             'T2505_distinct64': T2505['distinct64'] + UP4,
             'T2505_blockN': T2505['blockN'] + UP4}
    if live and isinstance(live.get('verdict'), dict) and 'd_rel_distinct64' in live['verdict']:
        v = live['verdict']
        cells['live_rtd21_distinct64'] = Fr(str(v['d_rel_distinct64'])) + UP5
        cells['live_rtd21_blockN'] = Fr(str(v['d_rel_blockN'])) + UP5
    cell_C = {k: price(HEAD * d) for k, d in cells.items()}
    ck('t2505_distinct64_reprices_to_reported_1610', cell_C['T2505_distinct64'] == T2505_C64, cell_C)
    c_f44 = max([C_D3] + list(cell_C.values()))
    ck('d44_raise_only', c_f44 >= C_D3, c_f44)
    d_max = max(cells.values())

    w0 = works0()
    wc = corrected(w0, d_max)
    V13 = {'FA': C_FROZEN, 'FE': FE_FROZEN, 'ML': ML_ROW, 'SLH': SLH_ROW}
    D4T = {'FA': C_D3, 'FE': FE_D4, 'ML': ML_ROW, 'SLH': SLH_ROW}
    D44 = {'FA': c_f44, 'FE': fe_prov(c_f44), 'ML': ML_ROW, 'SLH': SLH_ROW}
    cm = {c: cmin(wc, c) for c in ('FA', 'FE', 'ML', 'SLH')}
    fa_c1 = max(c_f44, cm['FA'])
    fe_c1 = max(fe_prov(fa_c1), cm['FE'])
    C1 = {'FA': fa_c1, 'FE': fe_c1, 'ML': ML_ROW, 'SLH': SLH_ROW}

    ck('baseline_v13_uncorrected_unsat_reproduces_rtt005',
       lemma(V13, w0, True) == 'unsat' and lemma(V13, w0, False) == 'unsat')
    tables = {k: table_report(k, p, wc) for k, p in (('v1.3', V13), ('D4', D4T), ('D4.4', D44), ('C1', C1))}
    tables['v1.3_uncorrected'] = table_report('v1.3_uncorrected', V13, w0)
    ck('c1_composite_unsat', tables['C1']['z3_any_block_with_receiver'] == 'unsat'
       and tables['C1']['z3_any_block_no_receiver'] == 'unsat', tables['C1'])
    ck('c1_fa_tight', lemma({'FA': cm['FA']}, wc, False) == 'unsat'
       and lemma({'FA': cm['FA'] - 1}, wc, False) == 'sat', cm['FA'])
    ck('c1_fe_tight', lemma({'FE': cm['FE']}, wc, False) == 'unsat'
       and lemma({'FE': cm['FE'] - 1}, wc, False) == 'sat', cm['FE'])
    ck('ml_slh_rows_still_cover', ML_ROW >= cm['ML'] and SLH_ROW >= cm['SLH'], cm)
    ck('fe_ge_additive_carry', fe_c1 >= fa_c1 + FE_DELTA, (fe_c1, fa_c1 + FE_DELTA))
    ck('c1_raise_only', fa_c1 >= c_f44 >= C_D3 > C_FROZEN and fe_c1 >= FE_D4 > FE_FROZEN, C1)
    m_lo, m_hi, slope = margins(C1, wc)
    ck('c1_receiver_margins_nonneg', m_lo >= 0 and m_hi >= 0 and slope >= 0,
       (float(m_lo), float(m_hi), float(slope)))

    t_c1, excl_c1 = t005_rows(C1, wc)
    t_v13c, excl_v13c = t005_rows(V13, wc)
    t_v13u, excl_v13u = t005_rows(V13, w0)
    ck('t005_excluded_under_c1', excl_c1, t_c1)
    ck('t005_excluded_under_v13_uncorrected', excl_v13u, t_v13u)

    reachable_v13 = not excl_v13c
    d4_fails = tables['D4']['z3_any_block_with_receiver'] == 'sat'
    if reachable_v13 and d4_fails:
        token = 'C1_T005_REACHABLE_AT_V13_D4_SHORT_C1_CLOSES'
    elif reachable_v13:
        token = 'C1_T005_REACHABLE_AT_V13_D4_CLOSES'
    else:
        token = 'C1_T005_EXCLUDED_AT_V13'
    if FAILS:
        token = 'C1_GATE_FAILED'

    rep = {
        'draft': 'SIT-BIP-0002 R6.5-C1 (composite block closure of the D4 Falcon freeze; T-005 shards 2/3)',
        'pins_sha256': pins,
        'rtd21_live_status': live_status,
        'd_rel_cells_rounded_up': {k: round(float(d), 6) for k, d in cells.items()},
        'cell_prices_F1_1': cell_C,
        'd_rel_max_used': round(float(d_max), 6),
        'C_F_after_D4_4': c_f44,
        'works_uncorrected_fu': {c: round(float(w0[c]), 7) for c in w0},
        'works_corrected_fu': {c: round(float(wc[c]), 7) for c in wc},
        'cap_fu_per_wu': float(CAP),
        'composite_c_min_wu': cm,
        'C1_rows_wu': C1,
        'falcon_checks_per_block': {'v1.3': BLOCK // C_FROZEN, 'D4': BLOCK // C_D3, 'C1': BLOCK // fa_c1},
        'tables': tables,
        'c1_receiver_margins': {'at_carrier': float(m_lo), 'at_4M': float(m_hi), 'no_receiver_slope': float(slope)},
        't005': {'C1': t_c1, 'v1.3_corrected': t_v13c, 'v1.3_uncorrected': t_v13u,
                 'reachable_at_v1.3_distinct_signatures': reachable_v13},
        'rules': {
            'C1.1': 'D4.4 applies to every D1-compliant Red-Team or Benchmarker cell, including T2505 (distinct64 d_rel 1.0965, blockN 1.0868); C_F44 = max(1,608, repriced cells).',
            'C1.2': 'The Falcon-family rows must also clear the release block lemma on the RT-A1X/RT-T005 work table with Falcon and FE-1 work scaled by d_rel (ML-DSA-44 reference, D1 L3): any class mix, 0 or 1 SR-1 receiver, any weight <= 4,000,000 WU.',
            'C1.3': 'Adopted rows: FA = max(C_F44, composite c_min); FE-1 = max(ceil(1641*FA/1471), composite c_min). Raise-only; lowering needs a new draft.',
            'C1.4': 'v1.4 may cite neither 1,471/1,641 nor 1,608/1,794 as block-safe on distinct signatures; it cites the C1 rows.',
            'C1.5': 'Closes the Falcon price sub-loop at 5 of the 6 turns Directive 9 allows. 0 new consensus bytes; ML-DSA-44 3,907 and SLH-DSA-128s 28,105 rows, Z9 intake freeze and 395,009 WU cap unchanged.'},
        'scope': 'Archived single-host work tables (RT-A1X/A3) scaled by measured d_rel; RT-D2.1 rerun on one pinned core when available. The T-005 community scripts are not executed (peer_ok = 0); C1 only decides whether their claimed ratio is reachable under each table.',
        'veto_effect': 'Does not lift R6.5. Shows the T-005 emergency-brake claim is consistent with the published v1.3 Falcon row on distinct signatures and closed by the C1 rows. Physical arm64/apple_m/riscv64 sit-z9-report/1 records remain the blocker.',
        'checks': CHECKS,
        'checks_passed': sum(1 for v in CHECKS.values() if v),
        'checks_total': len(CHECKS),
        'failures': FAILS,
        'token': token,
        'runtime_s': round(time.time() - t0, 2),
    }
    print(json.dumps(rep, indent=1, default=str))
    if FAILS:
        print('FAIL: SIT-BIP-0002 R6.5-C1 | %s' % ','.join(FAILS))
        return 1
    print('PASS: SIT-BIP-0002 R6.5-C1 | %s | v1.3 4MWU max %.4f (uncorrected %.4f) | D4 %s | C_F44=%d C1 FA=%d FE=%d | T-005 C1 max %.4f | %d/%d checks' % (
        token, tables['v1.3']['full_block_lp_max_ratio'], tables['v1.3_uncorrected']['full_block_lp_max_ratio'],
        tables['D4']['z3_any_block_with_receiver'], c_f44, fa_c1, fe_c1, t_c1[0]['lp_max_ratio'],
        len(CHECKS), len(CHECKS)))
    return 0


if __name__ == '__main__':
    sys.exit(main())
