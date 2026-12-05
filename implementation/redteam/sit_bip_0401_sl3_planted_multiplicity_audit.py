#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0401 R24 / SL-3 (Turn 873): count-weighted snapshot multiplicity.

R24 caps a shared P2PK script S at K_S * cap per block, where K_S counts coins at S
with creation height <= H_SNAP and value >= F_COMPLETE = 2,240 sat. Every qualifying
coin adds a full cap, whatever its value.

Attack RT-SL3-P (planting). H_SNAP is not yet frozen and the draft is public. Anyone
can pay k coins of 2,240 sat to a dormant 50 BTC P2PK script now. Once the rule text
freezes they are buried below H_SNAP and K_S becomes k + 1. A CRQC attacker who later
recovers the key also recovers the planted coins, so the outlay is temporary. Honest
history amplifies in the same way: a 50 BTC coin plus one old 100,000 sat coin at one
script drains at twice the 50 BTC rate.

Defect RT-SL3-D (definition split). R24 counts coins in the activation-block UTXO set
with creation height <= H_SNAP. Turn 880 (release_dormant_snapshot_history_z3.py)
counts the UTXO set at the H_SNAP block, so a coin spent between H_SNAP and
activation counts under one reading and not the other.

Counter-design SL-4 (for R25): keep SL-3's qualifying set and its one subtraction per
script. Add one monotone integer W_S per script: the cumulative positive net decrease
since activation. Sort qualifying snapshot values ascending as v_1..v_K and let
T_j = v_1 + ... + v_j + (K - j) * v_j. The multiplicity is
K_eff = max(1, K - #{j : W_S >= T_j}). That equals the number of coins still unspent
under a parallel per-outpoint drain. A planted 2,240 sat coin stops counting once
the pool has released K * 2,240 sat. Equal-value scripts are unchanged from SL-3.
Nothing depends on time, so dormant owners lose nothing by waiting.
Offline model; no funds at risk; consensus, R22 and v0.7 text unchanged.
'''
import bisect
import hashlib
import importlib.util
import itertools
import json
import sys
import time
from pathlib import Path

T0 = time.time()
SRC = Path(__file__).resolve()
ROOT = SRC.parents[2]
R24_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0401_r24_snapshot_script_lineage.py'
T880_PATH = ROOT / 'implementation' / 'formal' / 'release_dormant_snapshot_history_z3.py'


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R24 = load('r24_for_sl3_planted_audit', R24_PATH)
F = R24.F
DC = R24.DC
V50 = R24.V50
CAP50 = R24.CAP50
CAP851 = R24.CAP851
H_ORIG, H_SNAP, H_ACT = R24.H_ORIG, R24.H_SNAP, R24.H_ACT
H_PLANT = 900

CHECKS = {}


def check(name, cond):
    CHECKS[name] = bool(cond)


def thresholds(vals):
    vs = sorted(vals)
    k = len(vs)
    out, pre = [], 0
    for j, v in enumerate(vs):
        pre += v
        out.append(pre + (k - j - 1) * v)
    return out


def drain_sim(qual_vals, extra, c, mode):
    '''Greedy max-speed drain identical to R23 count_steps, with SL-3 or SL-4 multiplicity.'''
    T = thresholds(qual_vals) if mode == 'SL4' else []
    K = max(1, len(qual_vals))
    P = sum(qual_vals) + extra
    W = 0
    n = 0
    while P > 0:
        if mode == 'SL4':
            e = bisect.bisect_right(T, W)
            k = max(1, K - e)
            nxt = T[e] if e < len(T) else None
        else:
            k, nxt = K, None
        A = k * c
        full = max(A, F)
        if P <= full:
            return n + 1, 0
        M = max(full + 1, A + DC)
        jumps = (P - M) // A + 1 if P >= M else 0
        if nxt is not None:
            jumps = min(jumps, -(-(nxt - W) // A))
        if jumps >= 1:
            P -= jumps * A
            W += jumps * A
            n += jumps
            continue
        d = min(A, P - DC)
        if d < 1:
            return n, P
        P -= d
        W += d
        n += 1
    return n, 0


def run_z3():
    from z3 import Ints, Solver, And, If, Sum, Xor

    def solve(*cs):
        s = Solver()
        s.add(*cs)
        return str(s.check())

    def keff3(v, W):
        T = [3 * v[0], v[0] + 2 * v[1], v[0] + v[1] + v[2]]
        e = Sum([If(W >= t, 1, 0) for t in T])
        return If(3 - e < 1, 1, 3 - e)

    v = Ints('v1 v2 v3')
    W1, W2, V, B, c, d, P = Ints('W1 W2 V B c d P')
    asc = [v[0] >= F, v[1] >= v[0], v[2] >= v[1]]
    res = {}
    res['sl3_planted_99_exit_within_4002'] = solve(B >= 1, B <= 4002, B * 100 * CAP50 >= V50 + 99 * F)
    res['sl4_release_raises_multiplicity'] = solve(*asc, W1 >= 0, W2 >= W1, keff3(v, W2) > keff3(v, W1))
    res['sl4_equal_values_differs_from_sl3'] = solve(v[0] == V, v[1] == V, v[2] == V, V >= F,
                                                     W1 >= 0, W1 < 3 * V, keff3(v, W1) != 3)
    res['sl4_exhausted_floor_coin_still_counts'] = solve(*asc, v[0] == F, W1 >= 3 * F, keff3(v, W1) == 3)
    res['r24_text_vs_turn880_verdict_split'] = solve(c >= 1, P > F, d > c, d <= 2 * c, d <= P,
                                                     Xor(d <= 1 * c, d <= 2 * c))
    expect = {k: 'unsat' for k in res}
    expect['sl3_planted_99_exit_within_4002'] = 'sat'
    expect['r24_text_vs_turn880_verdict_split'] = 'sat'
    return res, expect


def main():
    out = {'schema': 'sitoshi/redteam-sit-bip-0401-sl3-planted-multiplicity/1',
           'attacks': ['RT-SL3-P planted floor coins raise K_S', 'RT-SL3-H honest mixed-value history raises K_S',
                       'RT-SL3-D R24 text and Turn 880 count different coin sets'],
           'inputs_sha256': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                             for p in (R24_PATH, T880_PATH)}}

    planted = []
    max_sim_diff = 0
    for k in (0, 1, 9, 99, 999):
        qual = [V50] + [F] * k
        P = sum(qual)
        sl3, left3 = R24.drain(P, k + 1, CAP50)
        sim3, sleft3 = drain_sim(qual, 0, CAP50, 'SL3')
        sl4, left4 = drain_sim(qual, 0, CAP50, 'SL4')
        per = R24.per_outpoint_blocks(qual, CAP50)
        max_sim_diff = max(max_sim_diff, abs(sim3 - sl3))
        check('planted_%d_all_close' % k, left3 == 0 and sleft3 == 0 and left4 == 0)
        check('planted_%d_sl4_within_k_plus_2_of_per_outpoint' % k, per is not None and sl4 >= per - (k + 1) - 2)
        planted.append({'planted_coins': k, 'planted_value_sat': F, 'outlay_sat': k * F, 'k_s_sl3': k + 1,
                        'sl3_blocks': sl3, 'sl4_blocks': sl4, 'per_outpoint_blocks': per,
                        'sl3_speedup_vs_per_outpoint': round(per / sl3, 2) if per else None})
    out['planted_floor_coins_50btc_cap_12500'] = planted
    PL = {r['planted_coins']: r for r in planted}
    check('baseline_400000_all', PL[0]['sl3_blocks'] == PL[0]['sl4_blocks'] == PL[0]['per_outpoint_blocks'] == 400000)
    check('sl3_one_plant_halves_exit', PL[1]['sl3_blocks'] <= 200001)
    check('sl3_99_plants_under_4100', PL[99]['sl3_blocks'] < 4100)
    check('sl3_999_plants_under_500', PL[999]['sl3_blocks'] < 500)
    check('sl4_never_below_399000', all(r['sl4_blocks'] >= 399000 for r in planted))

    qual_b = [V50] + [12500] * 99
    b3 = R24.drain(sum(qual_b), 100, CAP50)
    b4 = drain_sim(qual_b, 0, CAP50, 'SL4')
    out['planted_99x12500'] = {'outlay_sat': 99 * 12500, 'sl3_blocks': b3[0], 'sl4_blocks': b4[0],
                               'per_outpoint_blocks': R24.per_outpoint_blocks(qual_b, CAP50)}
    check('b_sl3_under_4100', b3[0] < 4100 and b3[1] == 0)
    check('b_sl4_at_least_399900', b4[0] >= 399900 and b4[1] == 0)

    honest = []
    cases = (('one_50btc', [V50], CAP50), ('two_50btc', [V50, V50], CAP50),
             ('ten_2240', [F] * 10, CAP851), ('three_100000', [100000] * 3, CAP851))
    for name, vals, c in cases:
        sl3 = R24.drain(sum(vals), len(vals), c)[0]
        sim3 = drain_sim(vals, 0, c, 'SL3')[0]
        sl4, l4 = drain_sim(vals, 0, c, 'SL4')
        max_sim_diff = max(max_sim_diff, abs(sim3 - sl3))
        honest.append({'case': name, 'cap_sat': c, 'sl3_blocks': sl3, 'sl4_blocks': sl4})
        check('honest_%s_sl4_equals_sl3' % name, sl4 == sl3 and l4 == 0)
    mixed = [V50, 100000]
    m3 = R24.drain(sum(mixed), 2, CAP50)[0]
    m4 = drain_sim(mixed, 0, CAP50, 'SL4')[0]
    mper = R24.per_outpoint_blocks(mixed, CAP50)
    honest.append({'case': 'mixed_50btc_plus_100000', 'cap_sat': CAP50, 'sl3_blocks': m3, 'sl4_blocks': m4,
                   'per_outpoint_blocks': mper})
    out['honest_cases'] = honest
    check('honest_mixed_sl3_amplified', m3 <= 200010)
    check('honest_mixed_sl4_near_per_outpoint', m4 >= mper - 4)

    sl4_viol = sl3_viol = strand = n = 0
    for c in (165, 500, 2240, 12500):
        for size in (1, 2, 3):
            for vals in itertools.combinations_with_replacement((2240, 3000, 10000, 50000, 200000), size):
                vals = list(vals)
                per = R24.per_outpoint_blocks(vals, c)
                if per is None:
                    continue
                n += 1
                s3, l3 = R24.drain(sum(vals), len(vals), c)
                s4, l4 = drain_sim(vals, 0, c, 'SL4')
                strand += (l4 != 0)
                sl4_viol += s4 < per - len(vals) - 2
                sl3_viol += s3 < per - len(vals) - 2
                sim3 = drain_sim(vals, 0, c, 'SL3')[0]
                max_sim_diff = max(max_sim_diff, abs(sim3 - s3))
    out['grid'] = {'cases': n, 'sl3_faster_than_per_outpoint_by_over_k_plus_2': sl3_viol,
                   'sl4_faster_than_per_outpoint_by_over_k_plus_2': sl4_viol, 'sl4_stranded': strand,
                   'max_sim_vs_r23_count_steps_diff_blocks': max_sim_diff}
    check('grid_sl3_has_violations', sl3_viol > 0)
    check('grid_sl4_no_violations', sl4_viol == 0)
    check('grid_sl4_never_strands', strand == 0)
    check('simulator_matches_r23_count_steps', max_sim_diff == 0)

    coins = [{'born': 500, 'value': V50, 'spent': None}, {'born': 600, 'value': V50, 'spent': 2000}]
    k_text = max(1, sum(1 for x in coins if x['born'] <= H_SNAP and x['value'] >= F
                        and (x['spent'] is None or x['spent'] > H_ACT)))
    k_t880 = max(1, sum(1 for x in coins if x['born'] <= H_SNAP and x['value'] >= F
                        and (x['spent'] is None or x['spent'] > H_SNAP)))
    d = 20000
    P = V50
    out['definition_split'] = {'h_snap': H_SNAP, 'h_act': H_ACT, 'coin_spent_between_at': 2000,
                               'k_r24_text': k_text, 'k_turn880': k_t880, 'release_sat': d,
                               'r24_text_accepts': R24.sl3_ok(P, d, k_text, CAP50),
                               'turn880_accepts': R24.sl3_ok(P, d, k_t880, CAP50)}
    ds = out['definition_split']
    check('definition_split_verdicts_differ', k_text == 1 and k_t880 == 2 and ds['r24_text_accepts'] != ds['turn880_accepts'])

    z, expect = run_z3()
    for k, v in z.items():
        check('z3_' + k, v == expect[k])
    out['z3'] = z
    out['z3_expected'] = expect

    out['sl4_rule_text'] = ('SL-4: K_S and the qualifying set as in R24, counted in the activation-block UTXO set. Per script keep '
                            'W_S = cumulative max(0, d_S) since activation. With qualifying values sorted ascending, '
                            'T_j = v_1+...+v_j + (K_S-j)*v_j and K_eff = max(1, K_S - #{j: W_S(h-1) >= T_j}). Block h is valid '
                            'for S iff d_S <= 0, or 1 <= d_S <= K_eff*cap, or d_S = P_S <= F_COMPLETE. W_S never decreases.')
    out['checks'] = CHECKS
    out['result'] = 'PASS' if all(CHECKS.values()) else 'FAIL'
    out['scope'] = ('Offline model over the R24 draft code and R23 greedy drain. Symbolic heights (planting 900, H_SNAP 1000, '
                    'activation 3000). Attacker drains at full allowance. R22 global allowance not simulated. Mainnet count of '
                    'P2PK scripts with mixed-value pre-snapshot coins is unmeasured. SL-4 storage (one integer per script plus '
                    'sorted snapshot values) needs Core review. No funds at risk.')
    out['verify_cmd'] = 'python3 implementation/redteam/sit_bip_0401_sl3_planted_multiplicity_audit.py'
    out['source_sha256'] = hashlib.sha256(SRC.read_bytes()).hexdigest()
    out['wall_seconds'] = round(time.time() - T0, 2)
    print(json.dumps(out, indent=1, sort_keys=True))
    failed = [k for k, v in CHECKS.items() if not v]
    if failed:
        print('FAIL RT-SL3: ' + ', '.join(failed))
        return 1
    print('PASS RT-SL3: 50 BTC + 99x2240 planted SL-3 %d / SL-4 %d / per-outpoint %d blocks; 999 planted SL-3 %d; '
          'mixed honest SL-3 %d vs per-outpoint %d; grid SL-3 violations %d, SL-4 %d; K split %d vs %d; z3 %d/%d; %.2fs'
          % (PL[99]['sl3_blocks'], PL[99]['sl4_blocks'], PL[99]['per_outpoint_blocks'], PL[999]['sl3_blocks'],
             m3, mper, sl3_viol, sl4_viol, k_text, k_t880, sum(1 for k in z if z[k] == expect[k]), len(z),
             time.time() - T0))
    return 0


if __name__ == '__main__':
    sys.exit(main())
