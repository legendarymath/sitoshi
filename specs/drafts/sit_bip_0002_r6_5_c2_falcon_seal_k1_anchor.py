#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-C2: seal the C1 Falcon rows against T2510/T2511 and normalize the K1 report anchor.

C1 (T2512) set Falcon-padded-512 at FA = 1,613 WU and FE-1 (0xc4) at 1,800 WU. Two D1-compliant cells
arrived afterwards:
  T2510 (Surveyor)  512 distinct keys x 1 message: d_rel 1.084197 (rounded up) -> 1,592 WU; matched layouts 1,581 WU.
  T2511 (RT-D2.2)   2,719 ground checks, slowest of 32 re-signs: d_relN 1.0857, d_relG 1.0859, gainF = gainML = 1.0005.

C2 rules (0 consensus bytes):
  C2.1 D4.4/C1.1 apply to both cells; C_F44 = max over every D1-compliant cell, never below 1,608.
  C2.2 Grinding is stacked conservatively: d_used = d_max * max(1, d_relG/d_relN, gainF/gainML).
  C2.3 Rows FA, FE recomputed by C1.3 on the stacked composite table; raise-only versus C1 (1,613 / 1,800).
  C2.4 K1 anchor: the K1 kit hardcodes FA_W = 1,471 and reports ceil(1471*r*phi). At intake, a sit-z9-report/1
       record whose values carry no anchor tag is mapped once to v' = ceil(v*FA/1471) and tagged anchor_wu = FA.
       Already-tagged records pass unchanged; any other anchor is rejected. The Z8/Z9 decision code is untouched.
  C2.5 K1's Falcon reference blocks cycle 1,024 (spread) and 256 (dense) signatures across 2,719 checks. That
       violates D1, but it biases the other rows' ratios upward (conservative), so it is recorded and not repriced.
  C2.6 Seal: the Falcon price sub-loop ends here (Directive 9). Later D1-compliant reruns raise rows only through
       the D4.4 max(); any lowering, or any change to the work model, needs a new draft outside R6.5.
Scope: archived C1 work tables, receipt values from T2505/T2510/T2511, and static reads of the pinned K1 source.
No new timing in this file.
'''
import hashlib
import importlib.util
import json
import math
import random
import re
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

import z3

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
C1P = HERE / 'sit_bip_0002_r6_5_c1_composite_block_closure.py'
PINS = {
    'C1': C1P,
    'D4': HERE / 'sit_bip_0002_r6_5_d4_falcon_price_freeze.py',
    'D3': HERE / 'sit_bip_0002_r6_5_d3_falcon_multicore_distinct_key_price.py',
    'K1': HERE / 'sit_bip_0002_r6_5_k1_cross_cpu_reporter_kit.py',
    'Z9': HERE / 'sit_bip_0002_r6_5_z9_intake_freeze_report_schema.py',
    'RT-D2.1': ROOT / 'implementation' / 'redteam' / 'rt_d21_falcon_block_scale_distinct_panel_gate.py',
    'RT-D2.2': ROOT / 'implementation' / 'redteam' / 'rt_d22_falcon_ground_signature_block_gate.py',
    'T2510': ROOT / 'implementation' / 'crypto' / 'falcon_distinct_payment_price_replay.py',
}
REQUIRED_PINS = ('C1', 'D4', 'K1', 'Z9')
C1_FA, C1_FE = 1613, 1800
K1_ANCHOR = 1471
T2510 = {'k512_d_rel': Fr(1084197, 1000000), 'k512_wu': 1592, 'matched_wu': 1581}
T2511 = {'d_relN': Fr('1.0857'), 'd_relG': Fr('1.0859'), 'gainF': Fr('1.0005'), 'gainML': Fr('1.0005'), 'CG': 1594}
D3_MEDIAN = Fr('1.0921')

CHECKS, FAILS = {}, []


def ck(name, ok, detail=None):
    CHECKS[name] = bool(ok)
    if not ok:
        FAILS.append(name if detail is None else '%s: %s' % (name, str(detail)[:240]))
    return bool(ok)


def load_c1():
    spec = importlib.util.spec_from_file_location('c1_for_c2', str(C1P))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def z3_rescale(fa, a=K1_ANCHOR):
    x, v, cy, cz = z3.Real('x'), z3.Int('v'), z3.Int('cy'), z3.Int('cz')
    V, CY, CZ = z3.ToReal(v), z3.ToReal(cy), z3.ToReal(cz)
    base = [x > 0, V >= a * x, V < a * x + 1,
            CY * a >= V * fa, CY * a < V * fa + a,
            CZ >= fa * x, CZ < fa * x + 1]
    out = {}
    for name, extra in (('below_exact', cy < cz), ('above_plus2', cy > cz + 2), ('plus1_reachable', cy == cz + 1)):
        s = z3.Solver()
        s.set(timeout=20000)
        s.add(*base, extra)
        out[name] = str(s.check())
    return out


def normalize(rec, fa):
    out = json.loads(json.dumps(rec))
    tgt = out['own'] if isinstance(out.get('own'), dict) else out
    anchor = tgt.get('anchor_wu')
    if anchor == fa:
        return out, 'already_normalized'
    if anchor is not None and anchor != K1_ANCHOR:
        return None, 'unknown_anchor'
    for f in ('ref', 'first'):
        if isinstance(tgt.get(f), dict):
            tgt[f] = {r: math.ceil(Fr(int(val)) * fa / K1_ANCHOR) for r, val in tgt[f].items()}
    tgt['anchor_wu'] = fa
    return out, 'normalized'


def main():
    pins = {k: (hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None) for k, p in PINS.items()}
    if not ck('required_pins_present', all(pins[k] for k in REQUIRED_PINS), pins):
        return finish(pins, {}, 'C2_GATE_FAILED')
    C1 = load_c1()

    # C2.1 cells
    cells = {
        'D3_archived_upper_bound': C1.LIMIT / ((C1.BLOCK // C1.C_D3) * C1.HEAD),
        'T2505_distinct64': C1.T2505['distinct64'] + C1.UP4,
        'T2505_blockN': C1.T2505['blockN'] + C1.UP4,
        'T2510_k512': T2510['k512_d_rel'],
        'T2511_blockN': T2511['d_relN'] + C1.UP4,
        'T2511_blockG': T2511['d_relG'] + C1.UP4,
    }
    cell_C = {k: C1.price(C1.HEAD * d) for k, d in cells.items()}
    ck('t2505_reprices_to_1610', cell_C['T2505_distinct64'] == 1610, cell_C)
    ck('t2510_k512_reprices_within_1', abs(cell_C['T2510_k512'] - T2510['k512_wu']) <= 1, cell_C['T2510_k512'])
    ck('t2511_blockG_reprices_within_1', abs(cell_C['T2511_blockG'] - T2511['CG']) <= 1, cell_C['T2511_blockG'])
    new_cells_below = all(cell_C[k] <= cell_C['T2505_distinct64'] for k in ('T2510_k512', 'T2511_blockN', 'T2511_blockG'))
    ck('new_cells_do_not_exceed_c1_max_cell', new_cells_below, cell_C)
    c_f44 = max([C1.C_D3] + list(cell_C.values()))
    ck('d44_raise_only', c_f44 >= C1.C_D3, c_f44)
    ck('d45_reopen_not_triggered', T2511['d_relG'] <= Fr(21, 20) * D3_MEDIAN, float(T2511['d_relG']))

    # C2.2 grind stacking
    g = max(Fr(1), T2511['d_relG'] / T2511['d_relN'], T2511['gainF'] / T2511['gainML'])
    ck('grind_factor_small', Fr(1) <= g <= Fr(1001, 1000), float(g))
    d_max = max(cells.values())
    d_used = d_max * g

    # C2.3 rows
    w0 = C1.works0()
    wc = C1.corrected(w0, d_used)
    cm = {c: C1.cmin(wc, c) for c in ('FA', 'FE', 'ML', 'SLH')}
    fa = max(c_f44, cm['FA'])
    fe = max(C1.fe_prov(fa), cm['FE'])
    rows = {'FA': fa, 'FE': fe, 'ML': C1.ML_ROW, 'SLH': C1.SLH_ROW}
    ck('c2_raise_only_vs_c1', fa >= C1_FA and fe >= C1_FE, rows)
    z_rcv, z_no = C1.lemma(rows, wc, True), C1.lemma(rows, wc, False)
    ck('c2_composite_unsat', z_rcv == 'unsat' and z_no == 'unsat', [z_rcv, z_no])
    ck('c2_fa_tight', C1.lemma({'FA': cm['FA']}, wc, False) == 'unsat'
       and C1.lemma({'FA': cm['FA'] - 1}, wc, False) == 'sat', cm['FA'])
    ck('ml_slh_rows_still_cover', C1.ML_ROW >= cm['ML'] and C1.SLH_ROW >= cm['SLH'], cm)
    ck('fe_ge_additive_carry', fe >= fa + C1.FE_DELTA, (fe, fa + C1.FE_DELTA))
    m_lo, m_hi, slope = C1.margins(rows, wc)
    ck('receiver_margins_nonneg', m_lo >= 0 and m_hi >= 0 and slope >= 0, (float(m_lo), float(m_hi), float(slope)))
    t005, excl = C1.t005_rows(rows, wc)
    ck('t005_excluded_under_c2', excl, t005)
    lp4, wit4, dens = C1.block_max(rows, wc, C1.BLOCK)

    # C2.4 / C2.5 K1 anchor audit (static)
    src = PINS['K1'].read_text(encoding='utf-8')
    m_a = re.search(r"FA_ALG, FA_W = 'Falcon-padded-512', (\d+)", src)
    m_s = re.search(r'FA_SPREAD_KEYS, DENSE_SIGS, SPREAD_CAP, ROUNDS = (\d+), (\d+), (\d+), (\d+)', src)
    k1_anchor = int(m_a.group(1)) if m_a else None
    ck('k1_anchor_found', k1_anchor is not None)
    k1_stale = k1_anchor == K1_ANCHOR and fa != K1_ANCHOR
    spread_keys, dense_sigs = (int(m_s.group(1)), int(m_s.group(2))) if m_s else (None, None)
    fa_n = C1.BLOCK // K1_ANCHOR
    ck('k1_reference_shapes_found', spread_keys is not None, m_s is not None)
    k1_repeats = {'checks': fa_n,
                  'spread_distinct_sigs': spread_keys, 'spread_repeat_factor': round(fa_n / spread_keys, 3) if spread_keys else None,
                  'dense_distinct_sigs': dense_sigs, 'dense_repeat_factor': round(fa_n / dense_sigs, 3) if dense_sigs else None,
                  'd1_compliant': bool(spread_keys and dense_sigs and spread_keys >= fa_n and dense_sigs >= fa_n)}
    understatement = 1 - Fr(K1_ANCHOR, fa)

    zr = z3_rescale(fa)
    ck('z3_rescale_never_below_exact', zr['below_exact'] == 'unsat', zr)
    ck('z3_rescale_at_most_plus2', zr['above_plus2'] == 'unsat', zr)
    rng = random.Random(2513)
    worst = 0
    ok_grid = True
    for _ in range(20000):
        x = Fr(rng.randint(1, 10 ** 7), 10 ** 6) * rng.choice([1, 10, 100])
        v = math.ceil(K1_ANCHOR * x)
        y = math.ceil(Fr(v) * fa / K1_ANCHOR)
        e = math.ceil(fa * x)
        ok_grid = ok_grid and e <= y <= e + 2 and y >= v
        worst = max(worst, y - e)
    ck('grid_rescale_bounds_and_raise_only', ok_grid, worst)

    rec = {'schema': 'sit-z9-report/1', 'cpu_class': 'arm64', 'agent': 'synthetic-control',
           'own': {'cpu_class': 'arm64', 'submitter': 'synthetic-control',
                   'ref': {'OV-Ip': 1146, 'MAYO-2': 1041, 'MAYO-1': 1997},
                   'first': {'OV-Ip': 321441, 'MAYO-2': 3171, 'MAYO-1': 1997}}}
    n1, s1 = normalize(rec, fa)
    n2, s2 = normalize(n1, fa) if n1 else (None, 'skip')
    bad = json.loads(json.dumps(rec))
    bad['own']['anchor_wu'] = 1500
    n3, s3 = normalize(bad, fa)
    raised = n1 and all(n1['own'][f][r] >= rec['own'][f][r] for f in ('ref', 'first') for r in rec['own'][f])
    ck('normalize_raise_only_and_tagged', s1 == 'normalized' and raised and n1['own']['anchor_wu'] == fa, n1)
    ck('normalize_idempotent', s2 == 'already_normalized' and n2 == n1, s2)
    ck('normalize_rejects_unknown_anchor', n3 is None and s3 == 'unknown_anchor', s3)

    unchanged = fa == C1_FA and fe == C1_FE
    if FAILS:
        token = 'C2_GATE_FAILED'
    elif unchanged and k1_stale:
        token = 'C2_FALCON_ROWS_SEALED_K1_ANCHOR_NORMALIZED'
    elif unchanged:
        token = 'C2_FALCON_ROWS_SEALED'
    else:
        token = 'C2_FALCON_ROWS_RAISED_AND_SEALED'

    rep = {
        'draft': 'SIT-BIP-0002 R6.5-C2 (seal C1 Falcon rows vs T2510/T2511; K1 anchor normalization)',
        'pins_sha256': pins,
        'd_rel_cells': {k: round(float(d), 6) for k, d in cells.items()},
        'cell_prices_F1_1': cell_C,
        'C_F_after_D4_4': c_f44,
        'd_max': round(float(d_max), 6), 'grind_factor': round(float(g), 6), 'd_used': round(float(d_used), 6),
        'composite_c_min_wu': cm,
        'C2_rows_wu': rows, 'C1_rows_wu': {'FA': C1_FA, 'FE': C1_FE},
        'falcon_checks_per_block': {'v1.3': C1.BLOCK // 1471, 'C2': C1.BLOCK // fa},
        'z3_block_lemma': {'with_receiver': z_rcv, 'no_receiver': z_no},
        'full_block_lp_max_ratio': round(float(lp4), 6), 'densest_class': dens,
        'receiver_margins': {'at_carrier': float(m_lo), 'at_4M': float(m_hi), 'no_receiver_slope': float(slope)},
        't005_under_c2': t005,
        'k1_audit': {'anchor_wu': k1_anchor, 'adopted_FA': fa, 'stale_anchor': k1_stale,
                     'unscaled_report_understatement': round(float(understatement), 5),
                     'falcon_reference_repeats': k1_repeats,
                     'z3_rescale': zr, 'grid_worst_excess_wu': worst},
        'rules': {
            'C2.1': 'D4.4 applies to T2510 (k512 1,592 WU) and T2511 (blockN/blockG); C_F44 = max over all D1-compliant cells, >= 1,608.',
            'C2.2': 'd_used = d_max * max(1, d_relG/d_relN, gainF/gainML): measured grinding stacked onto the worst cell.',
            'C2.3': 'FA = max(C_F44, composite c_min at d_used); FE-1 = max(ceil(1641*FA/1471), composite c_min). Raise-only vs C1.',
            'C2.4': 'Intake maps an untagged sit-z9-report/1 value v to ceil(v*FA/1471) once and tags anchor_wu = FA; tagged records pass; other anchors rejected. Z8/Z9 decision code unchanged.',
            'C2.5': 'K1 Falcon reference blocks repeat signatures (not D1-compliant); bias is upward for other rows, so recorded, not repriced.',
            'C2.6': 'Falcon price sub-loop sealed (Directive 9). Only D4.4 max() raises from new D1-compliant reruns; lowering needs a new draft outside R6.5.'},
        'scope': 'Archived C1 work tables scaled by receipt d_rel values; static K1 source audit; no new timings. Community T-005 scripts not executed.',
        'veto_effect': 'Does not lift R6.5. Seals the Falcon rows for v1.4 and keeps physical K1 reports comparable to the adopted anchor. Blocker remains Z9.3 physical arm64/apple_m/riscv64 records.',
    }
    return finish(pins, rep, token, (fa, fe, c_f44, float(g), float(understatement)))


def finish(pins, rep, token, extra=None):
    rep = dict(rep) if rep else {'pins_sha256': pins}
    rep.update({'checks': CHECKS, 'checks_passed': sum(1 for v in CHECKS.values() if v),
                'checks_total': len(CHECKS), 'failures': FAILS, 'token': token,
                'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(rep, indent=1, default=str))
    if FAILS:
        print('FAIL: SIT-BIP-0002 R6.5-C2 | %s' % ','.join(FAILS))
        return 1
    fa, fe, cf, g, u = extra
    print('PASS: SIT-BIP-0002 R6.5-C2 | %s | FA=%d FE=%d C_F44=%d grind=%.5f | K1 unscaled understatement %.2f%% | %d/%d checks' % (
        token, fa, fe, cf, g, 100 * u, len(CHECKS), len(CHECKS)))
    return 0


if __name__ == '__main__':
    sys.exit(main())
