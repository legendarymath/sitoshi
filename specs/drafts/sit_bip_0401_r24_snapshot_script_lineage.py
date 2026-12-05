#!/usr/bin/env python3
'''SIT-BIP-0401 R24 draft (SL-3): script lineages with a snapshot multiplicity.

Turn 865 showed that R23 does not say which original-output lineage owns change
when several original P2PK outputs share one scriptPubKey, so four readings of
R23 disagree on one transaction. The Red-Team fix SL-2 keys the lineage by
script and caps it at n_S * cap, with n_S counted at activation.

Defect in SL-2: anyone can pay a victim's P2PK script before activation. Each
extra output raises n_S, and a CRQC attacker who later recovers the key also
recovers the extra outputs, so the outlay is temporary. Per-outpoint lineages
do not have this problem, because a lineage can never be credited more than it
held, but they need the attribution search Turn 865 measured.

R24 (SL-3) keeps SL-2's one-subtraction check and changes only the multiplier:
K_S counts coins at S that existed at a past snapshot height H_SNAP and hold at
least F_COMPLETE = 2,240 sat. Outputs created after H_SNAP join the pool but
cannot raise its cap. Offline model; consensus, R22 and v0.7 text unchanged.
'''
import functools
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
R23_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0401_r23_dust_floor_completion.py'
RT865_PATH = ROOT / 'implementation' / 'redteam' / 'sit_bip_0401_r23_shared_script_lineage_audit.py'


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


D = load('r23_draft_r24', R23_PATH)
RT = load('rt865_r24', RT865_PATH)
F = D.F_COMPLETE
DC = D.DC_U
V50 = 5_000_000_000
CAP50 = 12_500
CAP851 = 165
H_ORIG, H_SNAP, H_DUST, H_ACT = 100, 1_000, 2_000, 3_000

RULES = [
    'R24 SL-3 lineage key: all tagged coins at scriptPubKey S form one lineage L_S with balance P_S. Outputs paying S after activation are tagged and join L_S (R3/R22 net-decrease accounting).',
    'R24 snapshot multiplicity: K_S = max(1, number of coins at S in the activation-block UTXO set with creation height <= H_SNAP and value >= F_COMPLETE). H_SNAP is a consensus constant naming a block already buried when the rule text is frozen. K_S is fixed at activation and read from Coin.nHeight and Coin.nValue only.',
    'R24 block check: d_S(h) = sum of values of coins at S spent in block h minus sum of values of outputs paying S created in block h. Block h is valid for S iff d_S <= 0, or 1 <= d_S <= K_S * cap, or d_S = P_S(h-1) and P_S(h-1) <= F_COMPLETE.',
    'R24 determinism: the check reads only per-script block totals, so input order, transaction order and transaction splitting cannot change the verdict. No attribution between outputs is defined or needed.',
    'R24 carry-over: d_S counts in full against the R22 global per-block allowance; R23-W1 and R23-C are unchanged. For a script with one original output R24 equals R23.',
]

CHECKS = {}


def check(name, cond):
    CHECKS[name] = bool(cond)


def k_sl2(outs):
    return max(1, len(outs))


def k_sl2f(outs, f=F):
    return max(1, sum(1 for _, v in outs if v >= f))


def k_sl3(outs, h_snap=H_SNAP, f=F):
    return max(1, sum(1 for h, v in outs if h <= h_snap and v >= f))


def sl3_ok(P, d, K, c, f=F):
    if d <= 0:
        return True
    return d <= P and (d <= K * c or (d == P and P <= f))


@functools.lru_cache(maxsize=None)
def drain(P, K, c):
    return D.count_steps('R23', P, K * c, DC)


def per_outpoint_blocks(values, c):
    worst = 0
    for v in values:
        n, left = drain(v, 1, c)
        if left:
            return None
        worst = max(worst, n)
    return worst


def run_z3():
    from z3 import Ints, Int, Solver, And, Or, Not, If, ForAll, Xor, Sum

    def solve(*cs):
        s = Solver()
        s.add(*cs)
        return str(s.check())

    def mx(a, b):
        return If(a > b, a, b)

    res = {}
    K, K2, h, v, Hs, Ha, f = Ints('K K2 h v Hs Ha f')
    res['sl3_post_snapshot_output_raises_k'] = solve(
        K >= 1, f >= 1, Hs < Ha, h >= Ha, v >= 0, K2 == K + If(And(h <= Hs, v >= f), 1, 0), K2 != K)

    P, d, KC, c, DCv = Ints('P d KC c DC')

    def sl3(Pv, dv, kc, fv):
        return Or(dv <= 0, And(dv >= 1, dv <= Pv, Or(dv <= kc, And(dv == Pv, Pv <= fv))))

    res['sl3_release_above_pooled_bound'] = solve(
        KC >= 1, f >= 1, P >= 1, d >= 1, d <= P, sl3(P, d, KC, f), d > mx(KC, f))

    hs = Ints('h1 h2 h3')
    vs = Ints('v1 v2 v3')
    qual_cap = Sum([If(And(hi <= Hs, vi >= f), c, 0) for hi, vi in zip(hs, vs)])
    sl2 = Or(d == 0, And(d >= 1, d <= 3 * c), And(d == P, P <= f))
    sl3e = Or(d == 0, And(d >= 1, d <= P, Or(d <= qual_cap, And(d == P, P <= f))))
    cons = [c >= 1, f >= 1, P == Sum(vs), d >= 0, d <= P] + [hi <= Hs for hi in hs] + [vi >= f for vi in vs]
    res['sl3_differs_from_sl2_when_all_outputs_qualify'] = solve(*cons, Xor(sl2, sl3e))

    B = Int('B')
    res['sl2_one_576_dust_exit_within_200001'] = solve(B >= 1, B <= 200001, B * 25000 >= V50 + 576)
    res['sl3_post_snapshot_dust_exit_below_400000'] = solve(B >= 1, B < 400000, B * CAP50 >= V50 + 576)
    res['sl3_relay_dust_strands_balance'] = solve(KC >= 1, DCv >= 1, f >= DCv, P >= 1, ForAll([d], Not(And(
        d >= 1, d <= P, Or(And(d <= KC, Or(P - d == 0, P - d >= DCv)), And(d == P, P <= mx(KC, f)))))))
    expect = {k: 'unsat' for k in res}
    expect['sl2_one_576_dust_exit_within_200001'] = 'sat'
    return res, expect


def main():
    out = {'schema': 'sitoshi/sit-bip-0401-r24-snapshot-script-lineage/1', 'rules': RULES,
           'f_complete_sat': F, 'change_dust_sat': DC,
           'inputs_sha256': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                             for p in (R23_PATH, RT865_PATH)}}

    dust = []
    for k in (0, 1, 10, 100):
        for v in ((576,) if k == 0 else (576, 2240, 12500)):
            outs = [(H_ORIG, V50)] + [(H_DUST, v)] * k
            P = V50 + k * v
            row = {'dust_outputs': k, 'dust_value_sat': v if k else 0, 'outlay_sat': k * v}
            for name, KK in (('sl2', k_sl2(outs)), ('sl2_floor', k_sl2f(outs)), ('sl3', k_sl3(outs))):
                n, left = drain(P, KK, CAP50)
                row[name + '_k'] = KK
                row[name + '_blocks'] = n
                check('dust_%d_%d_%s_closes' % (k, v, name), left == 0)
            row['per_outpoint_blocks'] = per_outpoint_blocks([V50] + [v] * k, CAP50)
            dust.append(row)
    out['dust_amplification_50btc_cap_12500'] = dust

    def find(k, v):
        return [r for r in dust if r['dust_outputs'] == k and r['dust_value_sat'] == v][0]

    base = dust[0]
    check('baseline_all_rules_400000',
          base['sl2_blocks'] == base['sl3_blocks'] == base['per_outpoint_blocks'] == 400000)
    check('per_outpoint_never_amplified', all(r['per_outpoint_blocks'] == 400000 for r in dust))
    check('sl3_never_amplified', all(r['sl3_k'] == 1 and r['sl3_blocks'] >= 400000 for r in dust))
    check('sl2_one_576_dust_halves_exit', find(1, 576)['sl2_blocks'] <= 200001)
    check('sl2_100_dust_under_4000_blocks', find(100, 12500)['sl2_blocks'] < 4000)
    check('sl2_floor_ignores_576_dust', all(r['sl2_floor_blocks'] >= 400000 for r in dust if r['dust_value_sat'] == 576))
    check('sl2_floor_still_amplified_at_2240', find(100, 2240)['sl2_floor_blocks'] < 4000)

    honest = []
    cases = (('one_50btc', [V50], CAP50), ('two_50btc', [V50, V50], CAP50),
             ('turn851_837x2', [837, 837], CAP851), ('ten_2240', [F] * 10, CAP851),
             ('three_100000', [100000] * 3, CAP851), ('ten_1000', [1000] * 10, CAP851))
    for name, vals, c in cases:
        outs = [(H_ORIG, v) for v in vals]
        P = sum(vals)
        row = {'case': name, 'outputs': len(vals), 'value_each_sat': vals[0], 'cap_sat': c}
        for rn, KK in (('sl1', 1), ('sl2', k_sl2(outs)), ('sl3', k_sl3(outs))):
            n, left = drain(P, KK, c)
            row[rn + '_k'] = KK
            row[rn + '_blocks'] = n
            check('honest_%s_%s_closes' % (name, rn), left == 0)
        row['per_outpoint_blocks'] = per_outpoint_blocks(vals, c)
        honest.append(row)
    out['honest_exit_blocks'] = honest
    H = {r['case']: r for r in honest}
    check('honest_one_50btc_400000', H['one_50btc']['sl3_blocks'] == 400000)
    check('honest_two_50btc_sl3_400000_sl1_800000',
          H['two_50btc']['sl3_blocks'] == 400000 and H['two_50btc']['sl1_blocks'] == 800000)
    check('honest_turn851_one_block', H['turn851_837x2']['sl3_blocks'] == 1)
    check('honest_sl3_equals_sl2_when_all_qualify',
          all(H[n]['sl3_blocks'] == H[n]['sl2_blocks'] for n in ('one_50btc', 'two_50btc', 'ten_2240', 'three_100000')))
    check('honest_sub_floor_history_slower_under_sl3', H['ten_1000']['sl3_blocks'] > H['ten_1000']['sl2_blocks'])

    v1_outs = [(H_ORIG, 2000), (H_ORIG, 100000)]
    v1_P = 102000
    v1_C = 99835
    v1 = {'sl3_k': k_sl3(v1_outs), 'sl3_accepts': sl3_ok(v1_P, v1_P - v1_C, k_sl3(v1_outs), CAP851),
          'sl2_accepts': RT.sl2_ok([2000, 100000], v1_C, CAP851)}
    out['turn865_vector_v1'] = v1
    check('v1_single_verdict_reject', v1['sl3_k'] == 1 and not v1['sl3_accepts'] and not v1['sl2_accepts'])

    rng = random.Random(24856)
    N = 20000
    flips_ff = flips_sl3 = mism_sl2 = over = n_allq = acc = 0
    for _ in range(N):
        mm = rng.randint(2, 5)
        Ps = [rng.randint(1, F) if rng.random() < 0.5 else rng.randint(F + 1, 200000) for _ in range(mm)]
        C = rng.randint(0, sum(Ps))
        rev = Ps[::-1]
        K3 = k_sl3([(H_ORIG, p) for p in Ps])
        PS = sum(Ps)
        d = PS - C
        a = sl3_ok(PS, d, K3, CAP851)
        b = sl3_ok(sum(rev), sum(rev) - C, k_sl3([(H_ORIG, p) for p in rev]), CAP851)
        acc += a
        flips_sl3 += a != b
        ffa = RT.valid(Ps, RT.first_fit(Ps, C), CAP851)
        ffb = RT.valid(rev, RT.first_fit(rev, C), CAP851)
        flips_ff += ffa != ffb
        if all(p >= F for p in Ps):
            n_allq += 1
            mism_sl2 += a != RT.sl2_ok(Ps, C, CAP851)
        if a and d > max(K3 * CAP851, F):
            over += 1
    out['differential'] = {'cases': N, 'sl3_accepts': acc, 'sl3_order_flips': flips_sl3,
                           'first_fit_order_flips': flips_ff, 'all_qualifying_cases': n_allq,
                           'sl3_vs_sl2_mismatch_all_qualifying': mism_sl2, 'sl3_release_over_bound': over}
    check('diff_sl3_order_invariant', flips_sl3 == 0)
    check('diff_first_fit_still_flips', flips_ff > 0)
    check('diff_sl3_equals_sl2_all_qualifying', n_allq > 0 and mism_sl2 == 0)
    check('diff_sl3_release_within_bound', over == 0)

    strand = states = 0
    for KK in (1, 2, 3):
        for c in range(1, 121):
            e = D.exitable_table('R23', KK * c, DC, KK * 3200)
            strand += sum(1 for bb in range(1, KK * 3200 + 1) if not e[bb])
            states += KK * 3200
    out['sl3_grid'] = {'k_s': [1, 2, 3], 'caps': [1, 120], 'states': states, 'stranded': strand}
    check('sl3_grid_never_strands', strand == 0)

    z, expect = run_z3()
    for k, v in z.items():
        check('z3_' + k, v == expect[k])
    out['z3'] = z
    out['z3_expected'] = expect

    out['checks'] = CHECKS
    out['result'] = 'PASS' if all(CHECKS.values()) else 'FAIL'
    out['scope'] = ('Offline model over the R23 draft and Turn 865 reference code. Heights are symbolic '
                    '(original 100, H_SNAP 1000, dust 2000, activation 3000). The attacker is assumed to control the key '
                    'and to drain at the full per-block allowance with greedy steps; relay dust uses the 672 sat '
                    'uncompressed P2PK threshold. The R22 global allowance is not simulated. Mainnet count of P2PK '
                    'scripts with several pre-snapshot outputs of at least 2,240 sat is unmeasured (bounty T-1858). '
                    'H_SNAP selection and K_S storage cost need Core review. No funds at risk; consensus, R22 and v0.7 '
                    'text unchanged.')
    out['supersedes'] = 'Turn 865 SL-2 multiplicity rule; resolves Turn 865 R23 attribution ambiguity'
    out['verify_cmd'] = 'python3 specs/drafts/sit_bip_0401_r24_snapshot_script_lineage.py'
    out['source_sha256'] = hashlib.sha256(SRC.read_bytes()).hexdigest()
    out['wall_seconds'] = round(time.time() - T0, 2)
    print(json.dumps(out, indent=1, sort_keys=True))
    failed = [k for k, v in CHECKS.items() if not v]
    if failed:
        print('FAIL SIT-BIP-0401 R24 SL-3: ' + ', '.join(failed))
        return 1
    print('PASS SIT-BIP-0401 R24 SL-3: 50 BTC exit with 1x576 dust SL-2 %d / SL-3 %d blocks; 100x12500 dust SL-2 %d / '
          'SL-2F %d / SL-3 %d / per-outpoint %d; honest 2x50 BTC SL-3 %d vs single-cap %d; order flips SL-3 %d vs '
          'first-fit %d; stranded %d; z3 %d/%d; %.2fs'
          % (find(1, 576)['sl2_blocks'], find(1, 576)['sl3_blocks'], find(100, 12500)['sl2_blocks'],
             find(100, 12500)['sl2_floor_blocks'], find(100, 12500)['sl3_blocks'],
             find(100, 12500)['per_outpoint_blocks'], H['two_50btc']['sl3_blocks'], H['two_50btc']['sl1_blocks'],
             flips_sl3, flips_ff, strand, sum(1 for k in z if z[k] == expect[k]), len(z), time.time() - T0))
    return 0


if __name__ == '__main__':
    sys.exit(main())
