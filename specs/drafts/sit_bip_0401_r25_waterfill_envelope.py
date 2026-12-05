#!/usr/bin/env python3
'''SIT-BIP-0401 R25 draft (SL-4): a water-fill envelope for shared P2PK scripts.

R24 (SL-3, Turn 873) multiplies a shared script's per-block cap by K_S, the
number of coins of at least F_COMPLETE = 2,240 sat that the script held at the
snapshot height H_SNAP. That stops post-snapshot dust, but every qualifying
pre-snapshot coin adds a full cap for the whole exit, however small it is.
One extra 2,240 sat coin roughly halves a 50 BTC exit, and 100 of them cut it
from 400,000 blocks to about 3,961. Old P2PK scripts already hold small
historical deposits, and the published R24 text invites planting more before
H_SNAP is fixed.

R25 (SL-4) replaces K_S * cap with the per-outpoint parallel drain envelope.
For the snapshot values v_1..v_K at S, E(t) = sum_i min(v_i, t * cap) is the
most that K independent R22 lineages could release in t blocks. The node keeps
D_S, the cumulative positive net decrease of S since activation. While
D_S < E(inf), tau = max{t : E(t) <= D_S} and block h may decrease S by at most
R_S = max(cap, E(tau + 1) - D_S); afterwards R_S = cap. The R23 completion
clause and change-dust residue rule are unchanged. A small snapshot coin adds
its value once and then nothing. Offline model; consensus, R22 and v0.7 text
are unchanged.
'''
import bisect
import hashlib
import importlib.util
import json
import random
import sys
import time
from pathlib import Path

T0 = time.time()
SRC = Path(__file__).resolve()
ROOT = SRC.parents[2]
R24_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0401_r24_snapshot_script_lineage.py'


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R24 = load('r24_for_r25', R24_PATH)
D = R24.D
F = R24.F
DC = R24.DC
V50 = R24.V50
CAP50 = R24.CAP50
CAP851 = R24.CAP851
H_ORIG, H_SNAP, H_DUST = R24.H_ORIG, R24.H_SNAP, R24.H_DUST
H_PRE = 500
BTC = 100_000_000

RULES = [
    'R25 SL-4 pool: unchanged from R24. All tagged coins at scriptPubKey S form one pool with balance P_S; outputs paying S after activation join it.',
    'R25 snapshot record: at activation the node stores, for every script S, the sorted values v_1..v_K of coins at S in the activation-block UTXO set with creation height <= H_SNAP and value >= F_COMPLETE, plus D_S = 0. Spent coins leave the UTXO set, so the record is consensus state and cannot be rebuilt later from the UTXO set alone (Turn 878).',
    'R25 envelope: E_S(t) = sum_i min(v_i, t * cap). While D_S < E_S(inf), tau = max{t : E_S(t) <= D_S} and R_S = max(cap, E_S(tau + 1) - D_S). Once the envelope is spent, R_S = cap.',
    'R25 block check: with d_S the R24 net decrease of S in block h, block h is valid for S iff d_S <= 0, or d_S <= R_S and the residue is 0 or at least the change-dust threshold, or d_S = P_S <= max(R_S, F_COMPLETE). Then D_S += max(0, d_S); undo data stores the previous D_S.',
    'R25 bound: apart from the cap floor and the R23 completion step, D_S <= E_S(n) after n blocks, so a shared script never releases its snapshot coins faster than the same coins as independent R22 lineages. Because R_S >= cap, R25 is never slower than one R22 lineage. With equal snapshot values R25 equals R24.',
]

CHECKS = {}


def check(name, cond):
    CHECKS[name] = bool(cond)


def snapshot_values(outs, h_snap=H_SNAP, f=F):
    return sorted(v for h, v in outs if h <= h_snap and v >= f)


class Envelope:
    def __init__(self, vals, cap):
        self.q = sorted(vals)
        self.cap = cap
        self.k = len(self.q)
        self.pre = [0]
        for v in self.q:
            self.pre.append(self.pre[-1] + v)
        self.total = self.pre[-1]

    def E(self, t):
        lvl = t * self.cap
        j = bisect.bisect_right(self.q, lvl)
        return self.pre[j] + lvl * (self.k - j)


def sl4_allowance(env, dsum, tau):
    if dsum >= env.total:
        return env.cap, 0, tau
    while env.E(tau + 1) <= dsum:
        tau += 1
    room = env.E(tau + 1) - dsum
    return max(env.cap, room), room, tau


def sl4_drain(outs, cap, max_blocks=5_000_000):
    env = Envelope(snapshot_values(outs), cap)
    P = sum(v for _, v in outs)
    dsum = tau = n = 0
    bonus = viol = floor_blocks = jumped = 0
    while P > 0:
        if n > max_blocks:
            raise RuntimeError('SL-4 drain did not finish')
        R, room, tau = sl4_allowance(env, dsum, tau)
        if dsum < env.total and dsum == env.E(tau) and room == R:
            lvl = tau * cap
            j = bisect.bisect_right(env.q, lvl)
            if j < env.k:
                r = cap * (env.k - j)
                m1 = (env.q[j] - lvl) // cap
                m2 = (P - max(r, F) - DC - 1) // r
                m = min(m1, m2) - 1
                if m > 0:
                    n += m
                    P -= m * r
                    dsum += m * r
                    tau += m
                    jumped += m
                    if dsum > env.E(n) + bonus:
                        viol += 1
                    continue
        d = D.greedy_debit('R23', P, R, DC)
        if d == 0 or not D.admissible('R23', P, d, R, DC):
            raise RuntimeError('SL-4 greedy step inadmissible')
        if R > room:
            floor_blocks += 1
        bonus += max(0, d - room)
        P -= d
        dsum += d
        n += 1
        if dsum > env.E(n) + bonus:
            viol += 1
    return {'blocks': n, 'snapshot_coins': env.k, 'envelope_sat': env.total,
            'floor_or_tail_blocks': floor_blocks, 'envelope_violations': viol,
            'fast_forward_blocks': jumped}


CASES = (
    ('one_50btc', [(H_ORIG, V50)], CAP50),
    ('50btc_plus_1x2240_pre', [(H_ORIG, V50), (H_PRE, F)], CAP50),
    ('50btc_plus_100x2240_pre', [(H_ORIG, V50)] + [(H_PRE, F)] * 100, CAP50),
    ('50btc_plus_100x12500_pre', [(H_ORIG, V50)] + [(H_PRE, 12500)] * 100, CAP50),
    ('50btc_plus_1x576_pre', [(H_ORIG, V50), (H_PRE, 576)], CAP50),
    ('50btc_plus_100x576_post', [(H_ORIG, V50)] + [(H_DUST, 576)] * 100, CAP50),
    ('50btc_plus_100x12500_post', [(H_ORIG, V50)] + [(H_DUST, 12500)] * 100, CAP50),
    ('mixed_50btc_1btc_001btc', [(H_ORIG, V50), (H_ORIG, BTC), (H_ORIG, BTC // 100)], CAP50),
    ('two_50btc', [(H_ORIG, V50)] * 2, CAP50),
    ('turn851_837x2', [(H_ORIG, 837)] * 2, CAP851),
    ('ten_2240', [(H_ORIG, F)] * 10, CAP851),
    ('three_100000', [(H_ORIG, 100000)] * 3, CAP851),
    ('ten_1000', [(H_ORIG, 1000)] * 10, CAP851),
)


def run_z3():
    from z3 import Ints, Int, Solver, Implies, If, Not

    def solve(*cs):
        s = Solver()
        s.add(*cs)
        return str(s.check())

    res = {}
    n, tau, E0, E1, Et, Et1, Dv, d = Ints('n tau E0 E1 Et Et1 Dv d')
    res['sl4_step_exceeds_envelope'] = solve(
        n >= 0, tau >= 0, E1 > E0, Dv >= 0, Dv <= E0, Et <= Dv, Dv < Et1,
        Implies(tau >= n + 1, Et >= E1), Implies(tau <= n, Et1 <= E1),
        d >= 0, d <= Et1 - Dv, Dv + d > E1)
    B = Int('B')
    res['sl3_100_pre_2240_exit_within_3961'] = solve(B >= 1, B <= 3961, B * 101 * CAP50 >= V50 + 100 * F)
    res['sl4_100_pre_2240_exit_below_400000'] = solve(B >= 1, B < 400000, 100 * F + B * CAP50 >= V50 + 100 * F)
    v, cap, L = Ints('v cap L')
    contrib = If(v - L > cap, cap, If(v - L > 0, v - L, 0))
    res['sl4_small_snapshot_coin_adds_rate_after_block_1'] = solve(cap >= 1, v >= 1, v <= cap, L >= cap, contrib > 0)
    res['sl4_differs_from_sl3_equal_values_mid_exit'] = solve(cap >= 1, L >= 0, v - L >= cap, Not(3 * contrib == 3 * cap))
    rz, _ = R24.run_z3()
    res['sl4_relay_dust_strands_balance'] = rz['sl3_relay_dust_strands_balance']
    expect = {k: 'unsat' for k in res}
    expect['sl3_100_pre_2240_exit_within_3961'] = 'sat'
    return res, expect


def main():
    out = {'schema': 'sitoshi/sit-bip-0401-r25-waterfill-envelope/1', 'rules': RULES,
           'f_complete_sat': F, 'change_dust_sat': DC,
           'heights': {'original': H_ORIG, 'pre_snapshot_deposit': H_PRE, 'h_snap': H_SNAP, 'post_snapshot_deposit': H_DUST},
           'inputs_sha256': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                             for p in (R24_PATH, R24.R23_PATH, R24.RT865_PATH)}}

    rows = []
    for name, outs, cap in CASES:
        vals = [v for _, v in outs]
        P = sum(vals)
        k3 = R24.k_sl3(outs)
        s3, left3 = R24.drain(P, k3, cap)
        s1, left1 = R24.drain(P, 1, cap)
        s4 = sl4_drain(outs, cap)
        row = {'case': name, 'outputs': len(outs), 'total_sat': P, 'cap_sat': cap,
               'per_outpoint_blocks': R24.per_outpoint_blocks(vals, cap),
               'sl1_blocks': s1, 'sl3_k': k3, 'sl3_blocks': s3,
               'sl4_blocks': s4['blocks'], 'sl4_snapshot_coins': s4['snapshot_coins'],
               'sl4_envelope_sat': s4['envelope_sat'], 'sl4_floor_or_tail_blocks': s4['floor_or_tail_blocks'],
               'sl4_envelope_violations': s4['envelope_violations'],
               'state_bytes_sl3': 4, 'state_bytes_sl4': 8 + 8 * s4['snapshot_coins']}
        rows.append(row)
        check('case_%s_closes_all_rules' % name, left3 == 0 and left1 == 0 and row['per_outpoint_blocks'] is not None)
        check('case_%s_envelope_holds' % name, s4['envelope_violations'] == 0)
        check('case_%s_sl4_not_faster_than_per_outpoint' % name,
              row['per_outpoint_blocks'] is not None and row['sl4_blocks'] >= row['per_outpoint_blocks'] - 1)
        check('case_%s_sl4_not_slower_than_sl1' % name, row['sl4_blocks'] <= s1)
    out['cases'] = rows
    C = {r['case']: r for r in rows}

    check('sl3_one_presnapshot_2240_halves_exit', C['50btc_plus_1x2240_pre']['sl3_blocks'] <= 200001)
    check('sl3_100_presnapshot_2240_under_4000', C['50btc_plus_100x2240_pre']['sl3_blocks'] <= 3961)
    check('sl3_mixed_history_amplified', C['mixed_50btc_1btc_001btc']['sl3_blocks'] < 140000)
    big = [r for r in rows if r['cap_sat'] == CAP50]
    check('sl4_50btc_never_below_400000', all(r['sl4_blocks'] >= 400000 for r in big))
    for nm in ('one_50btc', 'two_50btc', 'turn851_837x2', 'ten_2240', 'three_100000', 'ten_1000',
               '50btc_plus_100x576_post', '50btc_plus_100x12500_post', '50btc_plus_1x576_pre'):
        check('equal_or_unqualified_%s_sl4_equals_sl3' % nm, C[nm]['sl4_blocks'] == C[nm]['sl3_blocks'])
    check('honest_two_50btc_400000', C['two_50btc']['sl4_blocks'] == 400000)
    check('honest_turn851_one_block', C['turn851_837x2']['sl4_blocks'] == 1)

    rng = random.Random(25873)
    N = 1000
    st = {'cases': N, 'sl4_faster_than_per_outpoint_by_2_or_more': 0,
          'sl3_faster_than_per_outpoint_by_2_or_more': 0, 'sl4_slower_than_sl1': 0,
          'sl4_envelope_violations': 0, 'sl4_order_flips_first_300': 0,
          'min_sl4_minus_per_outpoint': None, 'max_sl3_speedup_vs_per_outpoint': 0.0}
    for i in range(N):
        cap = rng.choice((165, 1000, 5000))
        outs = []
        for _ in range(rng.randint(2, 6)):
            u = rng.random()
            if u < 0.25:
                v = rng.randint(1, F - 1)
            elif u < 0.6:
                v = rng.randint(F, 3 * F)
            else:
                v = rng.randint(3 * F, 100000)
            outs.append((H_PRE if rng.random() < 0.7 else H_DUST, v))
        vals = [v for _, v in outs]
        P = sum(vals)
        po = R24.per_outpoint_blocks(vals, cap)
        s3 = R24.drain(P, R24.k_sl3(outs), cap)[0]
        s1 = R24.drain(P, 1, cap)[0]
        s4 = sl4_drain(outs, cap)
        b4 = s4['blocks']
        st['sl4_envelope_violations'] += s4['envelope_violations']
        st['sl4_faster_than_per_outpoint_by_2_or_more'] += b4 < po - 1
        st['sl3_faster_than_per_outpoint_by_2_or_more'] += s3 < po - 1
        st['sl4_slower_than_sl1'] += b4 > s1
        mg = b4 - po
        st['min_sl4_minus_per_outpoint'] = mg if st['min_sl4_minus_per_outpoint'] is None else min(mg, st['min_sl4_minus_per_outpoint'])
        st['max_sl3_speedup_vs_per_outpoint'] = max(st['max_sl3_speedup_vs_per_outpoint'], round(po / s3, 3))
        if i < 300:
            st['sl4_order_flips_first_300'] += sl4_drain(outs[::-1], cap)['blocks'] != b4
    out['differential'] = st
    check('diff_sl4_never_2_faster_than_per_outpoint', st['sl4_faster_than_per_outpoint_by_2_or_more'] == 0)
    check('diff_sl3_amplification_observed', st['sl3_faster_than_per_outpoint_by_2_or_more'] > 0)
    check('diff_sl4_never_slower_than_sl1', st['sl4_slower_than_sl1'] == 0)
    check('diff_sl4_envelope_holds', st['sl4_envelope_violations'] == 0)
    check('diff_sl4_order_invariant', st['sl4_order_flips_first_300'] == 0)

    z, expect = run_z3()
    for k, val in z.items():
        check('z3_' + k, val == expect[k])
    out['z3'] = z
    out['z3_expected'] = expect

    out['checks'] = CHECKS
    out['result'] = 'PASS' if all(CHECKS.values()) else 'FAIL'
    out['scope'] = ('Offline model over the R24 draft, R23 greedy/admissibility code and Turn 865 reference code. Symbolic heights; '
                    'attacker controls the key and drains greedily at the full allowance. Per-outpoint baseline is the max over '
                    'independent R23 lineages with one cap each. The R22 global allowance is not simulated. The snapshot record must '
                    'be persisted at activation and committed in any assumeutxo snapshot; its mainnet size depends on the count of '
                    'qualifying pre-snapshot coins per P2PK script (bounty T-1858). No funds at risk; consensus, R22 and v0.7 text unchanged.')
    out['supersedes'] = 'R24 SL-3 K_S multiplier (Turn 873); keeps R24 single-pool attribution-free accounting'
    out['verify_cmd'] = 'python3 specs/drafts/sit_bip_0401_r25_waterfill_envelope.py'
    out['source_sha256'] = hashlib.sha256(SRC.read_bytes()).hexdigest()
    out['wall_seconds'] = round(time.time() - T0, 2)
    print(json.dumps(out, indent=1, sort_keys=True))
    failed = [k for k, val in CHECKS.items() if not val]
    if failed:
        print('FAIL SIT-BIP-0401 R25 SL-4: ' + ', '.join(failed))
        return 1
    a = C['50btc_plus_100x2240_pre']
    b = C['50btc_plus_1x2240_pre']
    m = C['mixed_50btc_1btc_001btc']
    print('PASS SIT-BIP-0401 R25 SL-4: 50 BTC + 100 pre-snapshot 2,240 sat coins SL-3 %d / SL-4 %d / per-outpoint %d blocks; '
          '+1 coin SL-3 %d / SL-4 %d; 50+1+0.01 BTC SL-3 %d / SL-4 %d; honest 2x50 BTC SL-4 %d; state %d B vs %d B; '
          'diff %d: SL-4 2+ faster than per-outpoint %d, SL-3 %d (max speedup %.1fx); z3 %d/%d; %.2fs'
          % (a['sl3_blocks'], a['sl4_blocks'], a['per_outpoint_blocks'], b['sl3_blocks'], b['sl4_blocks'],
             m['sl3_blocks'], m['sl4_blocks'], C['two_50btc']['sl4_blocks'], a['state_bytes_sl4'], a['state_bytes_sl3'],
             N, st['sl4_faster_than_per_outpoint_by_2_or_more'], st['sl3_faster_than_per_outpoint_by_2_or_more'],
             st['max_sl3_speedup_vs_per_outpoint'], sum(1 for k in z if z[k] == expect[k]), len(z), time.time() - T0))
    return 0


if __name__ == '__main__':
    sys.exit(main())
