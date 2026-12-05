#!/usr/bin/env python3
'''SIT-BIP-0401 R25.1 freeze candidate: take the snapshot at the activation parent.

R25 (Turn 884) replaced the R24 K_S multiplier with a water-fill envelope over
snapshot coin values but kept the R24 snapshot height H_SNAP. Turn 883 showed
that the R24 text (activation-block UTXO set, created <= H_SNAP) and Turn 880
(UTXO set at H_SNAP) disagree on any coin spent between H_SNAP and activation
A, so nodes can split. R25.1 sets H_SNAP := A - 1. The window is then empty,
the record is a function of the UTXO set that block A spends from, and no past
height has to be chosen. This is safe because the water-fill envelope is
planting-neutral: a coin sent to the script before A adds at most its own
value, so net extraction beyond the planted value stays within the victim
coins per-outpoint envelope plus a bounded floor slack. Offline model;
consensus, R22 and v0.7 text are unchanged.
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
R25_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0401_r25_waterfill_envelope.py'


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R25 = load('r25_for_r251', R25_PATH)
R24 = R25.R24
D = R25.D
F, DC, V50, CAP50, CAP851, BTC = R25.F, R25.DC, R25.V50, R25.CAP50, R25.CAP851, R25.BTC
H_ORIG = R25.H_ORIG
H_SNAP_OLD = R25.H_SNAP
A = R24.H_ACT
H_SNAP_R251 = A - 1
H_SPENT_WINDOW = 2500

RULES = [
    'R25.1 snapshot point: H_SNAP := A - 1, where A is the activation height. The record of script S is the sorted list of values >= F_COMPLETE of coins at S in the UTXO set after block A - 1, which is the set block A spends from. The window between H_SNAP and A, where the R24 text and the Turn 880 reading disagree, is empty.',
    'R25.1 construction: the record is built while connecting block A from scriptPubKey and Coin.nValue only. No historical block, undo file or external checkpoint is read, so pruned and assumeutxo nodes at height A - 1 build the same record. Disconnecting block A deletes every record and D_S; reconnecting rebuilds them from the restored UTXO set.',
    'R25.1 envelope and block check: unchanged from R25 SL-4. E_S(t) = sum_i min(v_i, t * cap); R_S = max(cap, E_S(tau + 1) - D_S) while D_S < E_S(inf), else cap; the R23 completion clause and change-dust residue rule apply.',
    'R25.1 planting neutrality: a coin paid to S before A enters the record but adds at most its own value to E_S. Net withdrawal beyond the planted value therefore stays within the per-outpoint envelope of the victim coins plus a floor slack of at most (K + 2) * cap + F_COMPLETE, so an early snapshot buys no protection.',
    'R25.1 state: 8 B per record entry plus 8 B for D_S per script; undo stores the previous D_S. Records must be carried in any assumeutxo snapshot at height >= A. Mainnet size depends on qualifying P2PK coins per script (bounty T-1858).',
]

CHECKS = {}


def check(name, cond):
    CHECKS[name] = bool(cond)


def record_text(coins, h_snap):
    '''R24/R25 text: coins unspent at activation, created <= h_snap. coins: (created, spent or None, value); spent < A.'''
    return sorted(v for c, s, v in coins if c <= h_snap and s is None and v >= F)


def record_t880(coins, h_snap):
    '''Turn 880 reading: coins in the UTXO set at the end of block h_snap.'''
    return sorted(v for c, s, v in coins if c <= h_snap and (s is None or s > h_snap) and v >= F)


def floor_slack_bound(k, cap):
    return (k + 2) * cap + F


def slack_update(cur, dsum, n, ev, planted):
    if ev is None:
        return cur
    s = dsum - planted - ev.E(n)
    return s if cur is None or s > cur else cur


def drain(env_vals, P, cap, victim_vals=None, planted=0, max_blocks=5_000_000):
    env = R25.Envelope(env_vals, cap)
    ev = R25.Envelope(victim_vals, cap) if victim_vals is not None else None
    dsum = tau = n = bonus = viol = 0
    slack = None
    while P > 0:
        if n > max_blocks:
            raise RuntimeError('R25.1 drain did not finish')
        R, room, tau = R25.sl4_allowance(env, dsum, tau)
        jumped = False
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
                    jumped = True
        if not jumped:
            d = D.greedy_debit('R23', P, R, DC)
            if d == 0 or not D.admissible('R23', P, d, R, DC):
                raise RuntimeError('R25.1 greedy step inadmissible')
            bonus += max(0, d - room)
            P -= d
            dsum += d
            n += 1
        if dsum > env.E(n) + bonus:
            viol += 1
        slack = slack_update(slack, dsum, n, ev, planted)
    return {'blocks': n, 'envelope_violations': viol, 'max_slack_sat': slack, 'record_entries': env.k}


PLANT_CASES = (
    ('victim_50btc', [V50], []),
    ('plant_100x2240', [V50], [F] * 100),
    ('plant_1000x2240', [V50], [F] * 1000),
    ('plant_50btc', [V50], [V50]),
    ('plant_1btc_and_001btc', [V50], [BTC, BTC // 100]),
    ('honest_two_50btc', [V50, V50], []),
    ('honest_50_1_001btc', [V50, BTC, BTC // 100], []),
)


def run_z3():
    from z3 import Ints, Int, Solver, If, Sum

    def solve(*cs):
        s = Solver()
        s.add(*cs)
        return str(s.check())

    def mn(a, b):
        return If(a < b, a, b)

    res = {}
    L, Ev, Dv, bonus = Ints('L Ev Dv bonus')
    ps = Ints('p0 p1 p2 p3')
    E = Ev + Sum([mn(p, L) for p in ps])
    base = [L >= 0, Ev >= 0, bonus >= 0] + [p >= F for p in ps]
    res['r251_net_extraction_exceeds_victim_envelope'] = solve(*base, Dv <= E + bonus, Dv - Sum(ps) > Ev + bonus)
    p = Int('p')
    res['r251_planted_coin_adds_net_rate'] = solve(L >= 0, p >= F, mn(p, L) - p > 0)
    a, hs, c, s = Ints('a hs c s')
    res['r251_record_window_nonempty'] = solve(hs == a - 1, c <= hs, s > hs, s < a)
    res['old_hsnap_record_window_nonempty'] = solve(hs <= a - 2, c <= hs, s > hs, s < a)
    rz, _ = R25.run_z3()
    for k in ('sl4_differs_from_sl3_equal_values_mid_exit', 'sl4_relay_dust_strands_balance', 'sl4_step_exceeds_envelope'):
        res['r25_' + k] = rz[k]
    expect = {k: 'unsat' for k in res}
    expect['old_hsnap_record_window_nonempty'] = 'sat'
    return res, expect


def main():
    out = {'schema': 'sitoshi/sit-bip-0401-r25-1-activation-parent-snapshot/1', 'rules': RULES,
           'f_complete_sat': F, 'change_dust_sat': DC,
           'heights': {'original': H_ORIG, 'old_h_snap': H_SNAP_OLD, 'spent_in_window': H_SPENT_WINDOW,
                       'activation': A, 'r251_h_snap': H_SNAP_R251},
           'inputs_sha256': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                             for p in (R25_PATH, R25.R24_PATH)}}

    coins = [(H_ORIG, None, V50), (H_ORIG, H_SPENT_WINDOW, V50)]
    old_text, old_t880 = record_text(coins, H_SNAP_OLD), record_t880(coins, H_SNAP_OLD)
    new_text, new_t880 = record_text(coins, H_SNAP_R251), record_t880(coins, H_SNAP_R251)
    r_old_text = R25.sl4_allowance(R25.Envelope(old_text, CAP50), 0, 0)[0]
    r_old_t880 = R25.sl4_allowance(R25.Envelope(old_t880, CAP50), 0, 0)[0]
    b_old_t880 = drain(old_t880, V50, CAP50)['blocks']
    b_new = drain(new_text, V50, CAP50)['blocks']
    out['split_vector'] = {'old_text_record_entries': len(old_text), 'old_t880_record_entries': len(old_t880),
                           'old_text_first_block_allowance_sat': r_old_text, 'old_t880_first_block_allowance_sat': r_old_t880,
                           'old_t880_exit_blocks': b_old_t880, 'r251_record_entries': len(new_text), 'r251_exit_blocks': b_new}
    check('split_old_readings_differ', old_text != old_t880)
    check('split_old_first_block_verdicts_differ', r_old_t880 == 2 * CAP50 and r_old_text == CAP50)
    check('split_old_t880_reading_halves_exit', b_old_t880 <= 200001)
    check('split_r251_readings_agree', new_text == new_t880)
    check('split_r251_exit_400000', b_new >= 400000)

    rng = random.Random(2511)
    NR = 3000
    mism_old = mism_new = 0
    for _ in range(NR):
        cs = []
        for _ in range(rng.randint(1, 6)):
            c = rng.choice((100, 500, 1500, 2500))
            s = None if rng.random() < 0.5 else rng.randint(c + 1, A - 1)
            v = rng.choice((F - 1, F, 12500, 100000, V50))
            cs.append((c, s, v))
        mism_old += record_text(cs, H_SNAP_OLD) != record_t880(cs, H_SNAP_OLD)
        mism_new += record_text(cs, H_SNAP_R251) != record_t880(cs, H_SNAP_R251)
    out['reading_mismatch'] = {'histories': NR, 'old_h_snap': mism_old, 'r251': mism_new}
    check('reading_old_h_snap_mismatches_exist', mism_old > 0)
    check('reading_r251_never_mismatches', mism_new == 0)

    rows = []
    for name, victim, plant in PLANT_CASES:
        allv = victim + plant
        env = sorted(v for v in allv if v >= F)
        r = drain(env, sum(allv), CAP50, victim, sum(plant))
        bound = floor_slack_bound(len(env), CAP50)
        rows.append({'case': name, 'victim_sat': sum(victim), 'planted_sat': sum(plant), 'record_entries': len(env),
                     'exit_blocks': r['blocks'], 'max_slack_sat': r['max_slack_sat'], 'slack_bound_sat': bound,
                     'envelope_violations': r['envelope_violations'], 'state_bytes': 8 + 8 * len(env)})
        check('case_%s_exit_at_least_400000' % name, r['blocks'] >= 400000)
        check('case_%s_envelope_holds' % name, r['envelope_violations'] == 0)
        check('case_%s_slack_within_bound' % name, r['max_slack_sat'] <= bound)
    out['plant_cases'] = rows
    C = {x['case']: x for x in rows}

    r25rows = []
    for name, outs, cap in R25.CASES:
        vals = [v for _, v in outs]
        env = sorted(v for v in vals if v >= F)
        b = drain(env, sum(vals), cap)['blocks']
        b25 = R25.sl4_drain(outs, cap)['blocks']
        has_post = any(h > H_SNAP_OLD for h, _ in outs)
        r25rows.append({'case': name, 'r25_blocks': b25, 'r251_blocks': b, 'had_post_old_snapshot_coins': has_post})
        if not has_post:
            check('r25case_%s_r251_equals_r25' % name, b == b25)
        if cap == CAP50:
            check('r25case_%s_r251_at_least_400000' % name, b >= 400000)
    out['r25_cases_replayed'] = r25rows

    rng = random.Random(25101)
    N = 1500
    st = {'cases': N, 'slack_bound_breaches': 0, 'envelope_violations': 0, 'max_slack_caps': None,
          'r251_faster_than_all_coin_per_outpoint_by_2_or_more': 0,
          'r251_faster_than_all_coin_per_outpoint_beyond_k_plus_2': 0,
          'min_exit_minus_victim_per_outpoint': None,
          'old_t880_faster_than_survivor_per_outpoint_by_2_or_more': 0}
    for _ in range(N):
        cap = rng.choice((165, 1000, 5000))
        victim = [rng.randint(1, F - 1) if rng.random() < 0.25 else rng.randint(F, 100000)
                  for _ in range(rng.randint(1, 3))]
        plant = [rng.randint(F, 3 * F) if rng.random() < 0.7 else rng.randint(F, 100000)
                 for _ in range(rng.randint(0, 12))]
        allv = victim + plant
        env = sorted(v for v in allv if v >= F)
        r = drain(env, sum(allv), cap, victim, sum(plant))
        st['envelope_violations'] += r['envelope_violations']
        st['slack_bound_breaches'] += r['max_slack_sat'] > floor_slack_bound(len(env), cap)
        sc = round(r['max_slack_sat'] / cap, 3)
        st['max_slack_caps'] = sc if st['max_slack_caps'] is None else max(st['max_slack_caps'], sc)
        po_all = R24.per_outpoint_blocks(allv, cap)
        if po_all is not None:
            st['r251_faster_than_all_coin_per_outpoint_by_2_or_more'] += r['blocks'] < po_all - 1
            st['r251_faster_than_all_coin_per_outpoint_beyond_k_plus_2'] += r['blocks'] < po_all - (len(env) + 2)
        po_v = R24.per_outpoint_blocks(victim, cap)
        if po_v is not None:
            mg = r['blocks'] - po_v
            cur = st['min_exit_minus_victim_per_outpoint']
            st['min_exit_minus_victim_per_outpoint'] = mg if cur is None else min(cur, mg)
        spent = [rng.randint(F, 100000) for _ in range(rng.randint(1, 2))]
        b_old = drain(sorted(env + spent), sum(allv), cap)['blocks']
        if po_all is not None and b_old < po_all - 1:
            st['old_t880_faster_than_survivor_per_outpoint_by_2_or_more'] += 1
    out['differential'] = st
    check('diff_slack_bound_holds', st['slack_bound_breaches'] == 0)
    check('diff_envelope_holds', st['envelope_violations'] == 0)
    check('diff_r251_within_k_plus_2_of_per_outpoint', st['r251_faster_than_all_coin_per_outpoint_beyond_k_plus_2'] == 0)

    z, expect = run_z3()
    for k, val in z.items():
        check('z3_' + k, val == expect[k])
    out['z3'] = z
    out['z3_expected'] = expect

    out['checks'] = CHECKS
    out['result'] = 'PASS' if all(CHECKS.values()) else 'FAIL'
    out['freeze'] = ('Architect freezes SIT-BIP-0401 at R25.1 for v0.8 pending Red-Team review. Further 0401 sub-rule changes '
                     'only if R25.1 is broken; otherwise deferred. Frozen R22 stays the adopted rule until the council ratifies R25.1.')
    out['scope'] = ('Offline model over the R25 draft and its R24/R23 dependencies. Symbolic heights; the attacker controls the key and '
                    'drains greedily at the full allowance. Planted coins are assumed to be confirmed before A and to be the attacker coins; '
                    'net extraction is pool withdrawals minus planted value. The R22 global allowance is not simulated. Mainnet record size '
                    'is unmeasured (bounty T-1858). No funds at risk; consensus, R22 and v0.7 text unchanged.')
    out['supersedes'] = 'R25 snapshot height (Turn 884, inherited from R24); resolves the Turn 883 R24-text vs Turn 880 K_S reading split'
    out['verify_cmd'] = 'python3 specs/drafts/sit_bip_0401_r25_1_activation_parent_snapshot.py'
    out['source_sha256'] = hashlib.sha256(SRC.read_bytes()).hexdigest()
    out['wall_seconds'] = round(time.time() - T0, 2)
    print(json.dumps(out, indent=1, sort_keys=True))
    failed = [k for k, val in CHECKS.items() if not val]
    if failed:
        print('FAIL SIT-BIP-0401 R25.1: ' + ', '.join(failed))
        return 1
    print('PASS SIT-BIP-0401 R25.1: split vector old Turn-880 reading %d / R25.1 %d blocks; reading mismatches old %d / R25.1 %d of %d; '
          '50 BTC + 100x2240 plant %d, +1000x2240 %d, +50 BTC plant %d blocks; diff %d: slack breaches %d, max slack %.2f caps, '
          'old-snapshot Turn-880 speedups %d; z3 %d/%d; %.2fs'
          % (b_old_t880, b_new, mism_old, mism_new, NR, C['plant_100x2240']['exit_blocks'], C['plant_1000x2240']['exit_blocks'],
             C['plant_50btc']['exit_blocks'], N, st['slack_bound_breaches'], st['max_slack_caps'],
             st['old_t880_faster_than_survivor_per_outpoint_by_2_or_more'],
             sum(1 for k in z if z[k] == expect[k]), len(z), time.time() - T0))
    return 0


if __name__ == '__main__':
    sys.exit(main())
