#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0401 R23 (Turn 856): which lineage owns change when old outputs share a script?

R23 caps the net decrease of each original-output lineage per block and lets a
lineage close outright when its whole remaining principal is at most
F_COMPLETE = 2,240 sat. R3 tags change by scriptPubKey, not by outpoint. When
two or more original P2PK outputs pay the same key, a transaction that spends
them and returns change to that script does not say which lineage the change
belongs to. R23 states no attribution rule, and the Turn 851 harness avoided
the case by requiring distinct scripts.

This audit implements four attributions a node could derive from the text:
input-order first fit, reversed-order first fit, pro rata, and 'valid if any
attribution works' (existential). They disagree on the same transaction, so
R23 as drafted can split the chain. The attribution-free reading needs a
subset-sum style search per script.

Proposed fix SL-2 keys lineages by scriptPubKey, the key R3 already tags.
P_S is the tagged value at S. The per-block cap is n_S * cap, where n_S counts
original tagged outputs at S at activation. Closure stays at F_COMPLETE per
script. Each script then needs one subtraction, and no balance strands.
Offline model; no funds at risk; consensus, R22 and v0.7 text unchanged.
'''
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
DRAFT_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0401_r23_dust_floor_completion.py'
R3_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0401_r3_block_aggregate_cap.py'
HARNESS_851 = ROOT / 'implementation' / 'regtest' / 'legacy_p2pk_pooled_payout_residue.py'
CAP = 165
CHECKS = {}


def check(name, cond):
    CHECKS[name] = bool(cond)


def load_draft():
    spec = importlib.util.spec_from_file_location('r23_draft', DRAFT_PATH)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


D = load_draft()
F = D.F_COMPLETE
DC = D.DC_U


def ok_rule(P, d, c, f=F):
    '''R23 rule text for one lineage: untouched, decrease at most cap, or close when P <= F_COMPLETE.'''
    return d == 0 or (1 <= d <= min(c, P)) or (d == P and P <= f)


def first_fit(Ps, C):
    x, rem = [], C
    for P in Ps:
        a = min(P, rem)
        x.append(a)
        rem -= a
    return x if rem == 0 else None


def pro_rata(Ps, C):
    T = sum(Ps)
    if T == 0 or C > T:
        return None
    x = [C * P // T for P in Ps]
    x[0] += C - sum(x)
    return x if x[0] <= Ps[0] else None


def valid(Ps, x, c, f=F):
    return x is not None and all(0 <= xi <= P and ok_rule(P, P - xi, c, f) for P, xi in zip(Ps, x))


def spread(S, w):
    acc, span = S, 1
    while span < w + 1:
        step = min(span, w + 1 - span)
        acc |= acc << step
        span += step
    return acc


def existential(Ps, C, c, f=F):
    '''Valid iff some split of change C across the lineages satisfies every per-lineage R23 bound.'''
    if C < 0 or C > sum(Ps):
        return False
    mask = (1 << (C + 1)) - 1
    R = 1
    for P in Ps:
        lo = max(P - c, 0)
        nr = spread(R << lo, P - lo) & mask
        if P <= f and lo > 0:
            nr |= R
        R = nr
        if R == 0:
            return False
    return (R >> C) & 1 == 1


def allowed(P, c, f):
    xs = {P - d for d in range(0, min(c, P) + 1)}
    if P <= f:
        xs.add(0)
    return xs


def existential_set(Ps, C, c, f):
    reach = {0}
    for P in Ps:
        reach = {r + x for r in reach for x in allowed(P, c, f) if r + x <= C}
    return C in reach


def sl2_ok(Ps, C, c, f=F):
    '''SL-2: one lineage per scriptPubKey, pooled cap n_S * c, one closure at F_COMPLETE.'''
    PS = sum(Ps)
    d = PS - C
    if d < 0:
        return False
    return d == 0 or 1 <= d <= len(Ps) * c or (d == PS and PS <= f)


def verdicts(Ps, C, c):
    return {
        'existential': existential(Ps, C, c),
        'first_fit_input_order': valid(Ps, first_fit(Ps, C), c),
        'first_fit_reversed_order': valid(Ps[::-1], first_fit(Ps[::-1], C), c),
        'pro_rata': valid(Ps, pro_rata(Ps, C), c),
        'sl2_script_lineage': sl2_ok(Ps, C, c),
    }


def run_z3():
    from z3 import Ints, Solver, And, Or, Not, If, ForAll, Xor
    P1, P2, c, f, C, x1, x2, d, K, P, DCv = Ints('P1 P2 c f C x1 x2 d K P DC')

    def ok(Pv, dv, cv, fv):
        return Or(dv == 0, And(dv >= 1, dv <= cv, dv <= Pv), And(dv == Pv, Pv <= fv))

    def mx(a, b):
        return If(a > b, a, b)

    def solve(*cs):
        s = Solver()
        s.add(*cs)
        return str(s.check())

    real = [c == CAP, f == F, P1 >= 1, P2 >= 1, C >= 0]
    exist = And(x1 >= 0, x1 <= P1, x2 >= 0, x2 <= P2, x1 + x2 == C,
                ok(P1, P1 - x1, c, f), ok(P2, P2 - x2, c, f))
    a1 = If(C < P1, C, P1)
    a2 = C - a1
    ff_a = And(a2 <= P2, ok(P1, P1 - a1, c, f), ok(P2, P2 - a2, c, f))
    b2 = If(C < P2, C, P2)
    b1 = C - b2
    ff_b = And(b1 <= P1, ok(P2, P2 - b2, c, f), ok(P1, P1 - b1, c, f))
    res = {
        'firstfit_rejects_tx_some_attribution_accepts': solve(*real, exist, Not(ff_a)),
        'firstfit_verdict_flips_with_input_order': solve(*real, Not(ff_a), ff_b),
        'per_outpoint_block_release_above_sl2_bound': solve(*real, C == 0, exist, P1 + P2 > mx(2 * c, f)),
        'sl2_release_above_max_pooled_cap_f': solve(K >= 1, f >= 1, P >= 1, d >= 1, d <= P,
                                                    Or(d <= K, And(d == P, P <= f)), d > mx(K, f)),
        'sl2_relay_dust_strands_balance': solve(K >= 1, DCv >= 1, f >= DCv, P >= 1, ForAll([d], Not(And(
            d >= 1, d <= P, Or(And(d <= K, Or(P - d == 0, P - d >= DCv)), And(d == P, P <= mx(K, f))))))),
        'sl2_single_output_differs_from_r23': solve(c >= 1, f >= 1, P >= 1, d >= 0, d <= P,
                                                    Xor(Or(d <= c, And(d == P, P <= f)), ok(P, d, c, f))),
    }
    expect = {k: 'unsat' for k in res}
    for k in ('firstfit_rejects_tx_some_attribution_accepts', 'firstfit_verdict_flips_with_input_order',
              'per_outpoint_block_release_above_sl2_bound'):
        expect[k] = 'sat'
    return res, expect


def main():
    out = {'schema': 'sitoshi/redteam-0401-r23-shared-script-lineage/1',
           'target': 'Turn 856 SIT-BIP-0401 R23 per-original-output lineage accounting',
           'draft_sha256': hashlib.sha256(DRAFT_PATH.read_bytes()).hexdigest(),
           'f_complete_sat': F, 'cap_sat': CAP}

    rules_text = ' '.join(D.RULES).lower()
    check('r23_rules_define_no_shared_script_attribution',
          not any(w in rules_text for w in ('attribut', 'same scriptpubkey', 'shared script', 'same script')))
    check('turn851_harness_requires_distinct_scripts', 'lineages need distinct scripts' in HARNESS_851.read_text())
    max_inputs = None
    for line in R3_PATH.read_text().splitlines():
        if line.startswith('TURN85_P2PK_DRAIN_INPUTS'):
            max_inputs = int(line.split('=')[1].strip())
    check('r3_block_input_bound_8770', max_inputs == 8770)

    mism = tested = 0
    for c in (1, CAP, DC, F, 3000):
        for P in range(1, 3001, 7):
            ds = set(range(0, P + 1, 5)) | {0, 1, P - 1, P, min(c, P), min(c + 1, P)}
            for dd in ds:
                if dd < 0:
                    continue
                tested += 1
                mism += ok_rule(P, dd, c) != (dd == 0 or D.admissible('R23', P, dd, c, 0))
    check('rule_text_matches_draft_admissible_without_dust', mism == 0)
    out['rule_crosscheck'] = {'tested': tested, 'mismatches': mism}

    rng = random.Random(85601)
    bad = 0
    for _ in range(3000):
        mm, cc = rng.randint(1, 4), rng.randint(1, 6)
        Ps = [rng.randint(1, 20) for _ in range(mm)]
        C = rng.randint(0, sum(Ps))
        bad += existential(Ps, C, cc, 10) != existential_set(Ps, C, cc, 10)
    check('existential_bitset_matches_set_search', bad == 0)

    v1 = verdicts([2000, 100000], 99835, CAP)
    out['vector_v1'] = {'lineages_sat': [2000, 100000], 'change_to_shared_script_sat': 99835,
                        'payout_principal_sat': 2165, 'verdicts': v1}
    check('v1_existential_accepts', v1['existential'])
    check('v1_first_fit_input_order_rejects', not v1['first_fit_input_order'])
    check('v1_first_fit_reversed_accepts', v1['first_fit_reversed_order'])
    check('v1_pro_rata_rejects', not v1['pro_rata'])
    check('v1_sl2_rejects_above_pooled_cap_330', not v1['sl2_script_lineage'])

    rng = random.Random(856)
    N = 20000
    keys = ['first_fit_input_order', 'first_fit_reversed_order', 'pro_rata', 'sl2_script_lineage']
    disagree = {k: 0 for k in keys}
    order_flip = unsound = accepted = sl2_over = 0
    for _ in range(N):
        mm = rng.randint(2, 5)
        Ps = [rng.randint(1, F) if rng.random() < 0.5 else rng.randint(F + 1, 200000) for _ in range(mm)]
        if rng.random() < 0.5:
            xs = []
            for P in Ps:
                if P <= F and rng.random() < 0.5:
                    xs.append(0)
                else:
                    xs.append(P - rng.randint(0, min(CAP, P)))
            C = sum(xs)
        else:
            C = rng.randint(0, sum(Ps))
        v = verdicts(Ps, C, CAP)
        accepted += v['existential']
        for k in keys:
            disagree[k] += v[k] != v['existential']
        order_flip += v['first_fit_input_order'] != v['first_fit_reversed_order']
        unsound += any(v[k] and not v['existential'] for k in keys[:3])
        if v['sl2_script_lineage']:
            sl2_over += (sum(Ps) - C) > max(len(Ps) * CAP, F)
    out['differential'] = {'cases': N, 'existential_accepts': accepted, 'disagree_with_existential': disagree,
                           'first_fit_order_flips': order_flip, 'witness_scheme_unsound': unsound,
                           'sl2_release_over_bound': sl2_over}
    check('diff_first_fit_disagrees', disagree['first_fit_input_order'] > 0)
    check('diff_pro_rata_disagrees', disagree['pro_rata'] > 0)
    check('diff_first_fit_order_flip', order_flip > 0)
    check('diff_witness_schemes_never_accept_what_existential_rejects', unsound == 0)
    check('diff_sl2_release_within_max_pooled_cap_f', sl2_over == 0)

    def max_release_outpoint(Ps, c):
        return sum(P if P <= max(c, F) else min(c, P) for P in Ps)

    def max_release_sl2(Ps, c):
        PS, K = sum(Ps), len(Ps) * c
        return PS if PS <= max(K, F) else K

    rel = {}
    for k in (1, 2, 10, 100):
        Ps = [F] * k
        rel[str(k)] = {'per_outpoint_sat': max_release_outpoint(Ps, CAP), 'sl2_sat': max_release_sl2(Ps, CAP)}
    out['one_block_release_k_outputs_of_2240_sat'] = rel
    check('release_k1_equal_2240', rel['1']['per_outpoint_sat'] == rel['1']['sl2_sat'] == F)
    check('release_k100_per_outpoint_224000', rel['100']['per_outpoint_sat'] == 224000)
    check('release_k100_sl2_16500', rel['100']['sl2_sat'] == 16500)

    honest = []
    for k, V, c in ((1, 5000000000, 12500), (2, 5000000000, 12500), (2, 837, CAP), (10, F, CAP), (3, 100000, CAP)):
        po, lpo = D.count_steps('R23', V, c, DC)
        s2, ls2 = D.count_steps('R23', k * V, k * c, DC)
        honest.append({'outputs': k, 'value_sat': V, 'cap_sat': c, 'per_outpoint_blocks': po,
                       'sl2_blocks': s2, 'left_sat': [lpo, ls2]})
        check('honest_%d_%d_%d_closes_both' % (k, V, c), lpo == 0 and ls2 == 0)
    out['honest_exit_blocks'] = honest
    check('honest_50btc_400000_blocks_k1_k2',
          honest[0]['per_outpoint_blocks'] == honest[0]['sl2_blocks'] == 400000 and honest[1]['sl2_blocks'] == 400000)
    check('turn851_fixture_sl2_one_block', honest[2]['sl2_blocks'] == 1)

    strand = states = 0
    for n in (1, 2, 3):
        for c in range(1, 121):
            e = D.exitable_table('R23', n * c, DC, n * 3200)
            strand += sum(1 for b in range(1, n * 3200 + 1) if not e[b])
            states += n * 3200
    out['sl2_grid'] = {'n_s': [1, 2, 3], 'caps': [1, 120], 'states': states, 'stranded': strand}
    check('sl2_grid_never_strands', strand == 0)

    trng = random.Random(8561)
    timing = []
    for c in (1, CAP):
        for mm in (256, 1024, 2048):
            Ps = [trng.randint(1000, F) for _ in range(mm)]
            xs = [0 if trng.random() < 0.5 else P - trng.randint(0, c) for P in Ps]
            C = sum(xs)
            t0 = time.perf_counter()
            r = existential(Ps, C, c)
            dt = time.perf_counter() - t0
            t0 = time.perf_counter()
            sl2_ok(Ps, C, c)
            dt2 = time.perf_counter() - t0
            timing.append({'cap_sat': c, 'inputs': mm, 'existential_ms': round(dt * 1000, 2),
                           'existential_accepts': r, 'sl2_us': round(dt2 * 1e6, 2)})
    check('timing_existential_accepts_witnessed_txs', all(rec['existential_accepts'] for rec in timing))
    extrap = {}
    for c in (1, CAP):
        big = [rec for rec in timing if rec['cap_sat'] == c and rec['inputs'] == 2048][0]
        extrap[str(c)] = round(big['existential_ms'] / 2048 ** 2 * max_inputs ** 2 / 1000, 2)
    out['existential_timing'] = timing
    out['existential_extrapolated_s_at_block_inputs'] = {'inputs': max_inputs, 'by_cap_sat': extrap,
                                                         'model': 'quadratic in inputs; Python bigint reference'}

    z, expect = run_z3()
    for k, v in z.items():
        check('z3_' + k, v == expect[k])
    out['z3'] = z
    out['z3_expected'] = expect

    out['proposed_fix'] = ('SL-2: lineage = scriptPubKey S tagged under R3. P_S = tagged value at S before block h; '
                           'n_S = original tagged outputs at S at activation. Block h may reduce P_S by at most n_S*cap, '
                           'or by all of P_S when P_S <= F_COMPLETE. One closure per script.')
    out['checks'] = CHECKS
    out['result'] = 'PASS' if all(CHECKS.values()) else 'FAIL'
    out['scope'] = ('Offline model of R23 rule text without relay dust (dust used only for stranding grids). All lineages '
                    'of a script are spent in the modeled transaction; one transaction per script per block. Timing is a '
                    'Python bigint reference, extrapolated quadratically. Mainnet count of P2PK scripts with several '
                    'original outputs is unmeasured. No funds at risk; consensus, R22 and v0.7 text unchanged.')
    out['verify_cmd'] = 'python3 implementation/redteam/sit_bip_0401_r23_shared_script_lineage_audit.py'
    out['source_sha256'] = hashlib.sha256(SRC.read_bytes()).hexdigest()
    out['wall_seconds'] = round(time.time() - T0, 2)
    print(json.dumps(out, indent=1, sort_keys=True))
    failed = [k for k, v in CHECKS.items() if not v]
    if failed:
        print('FAIL Red-Team 0401 R23 shared-script lineage: ' + ', '.join(failed))
        return 1
    print('PASS Red-Team 0401 R23 shared-script lineage: V1 existential accept, first-fit reject, reversed accept, '
          'pro-rata reject; diff %d cases ff=%d pr=%d flips=%d; 100x2240 sat releases %d per-outpoint vs %d SL-2; '
          'existential est %ss/%ss at %d inputs (cap 1/165); SL-2 stranded %d; z3 %d/%d; %.2fs'
          % (N, disagree['first_fit_input_order'], disagree['pro_rata'], order_flip,
             rel['100']['per_outpoint_sat'], rel['100']['sl2_sat'], extrap['1'], extrap[str(CAP)], max_inputs,
             strand, sum(1 for k in z if z[k] == expect[k]), len(z), time.time() - T0))
    return 0


if __name__ == '__main__':
    sys.exit(main())
