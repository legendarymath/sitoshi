#!/usr/bin/env python3
'''SIT-BIP-0401 R23 draft: dust-floor completion for capped legacy P2PK withdrawals.

Problem (Turns 848 and 851). R22 caps how much each original P2PK output's
lineage may decrease per block. Bitcoin Core relays a partial withdrawal only
when the change returned to the lineage is at least that script's dust
threshold (672 sat for uncompressed P2PK, 330 sat for a P2TR payout, both
measured in Turn 848). If the per-lineage cap c is below the change threshold,
a lineage can step down to the threshold and then never move again: a further
partial withdrawal makes dust change and a full exit exceeds the cap. Turn
851's 837+837 sat fixture under a 165 sat cap ends at 672+672 sat that no
standard transaction can spend within the cap.

R23. A block may close a lineage outright (net decrease equals the whole
remaining principal) when that principal is at most F_COMPLETE = 2,240 sat,
the uncompressed-P2PK dust threshold at 10 sat/vB. Lineages above F_COMPLETE
follow R22 unchanged. Because splitting change never creates a new lineage,
the exemption releases at most F_COMPLETE - cap sat beyond the cap, once per
original output.
'''
import hashlib
import json
import sys
import time
from pathlib import Path

T0 = time.time()
SRC = Path(__file__).resolve()

DEFAULT_DUST_RELAY_SAT_PER_KVB = 3000   # Bitcoin Core DEFAULT_DUST_RELAY_TX_FEE
F_COMPLETE_RATE_SAT_PER_KVB = 10000     # 10 sat/vB


def compact_size_len(n):
    if n < 253:
        return 1
    return 3 if n <= 0xFFFF else 5


def dust_threshold(script_len, witness_program, sat_per_kvb=DEFAULT_DUST_RELAY_SAT_PER_KVB):
    '''Mirror of Bitcoin Core GetDustThreshold (src/policy/policy.cpp).'''
    size = 8 + compact_size_len(script_len) + script_len
    if witness_program:
        size += 32 + 4 + 1 + 107 // 4 + 4
    else:
        size += 32 + 4 + 1 + 107 + 4
    return size * sat_per_kvb // 1000


SCRIPTS = {'p2pk_uncompressed': (67, False), 'p2pk_compressed': (35, False), 'p2tr': (34, True)}
DUST = {k: dust_threshold(*v) for k, v in SCRIPTS.items()}
DC_U = DUST['p2pk_uncompressed']
DC_C = DUST['p2pk_compressed']
DP = DUST['p2tr']
F_COMPLETE = dust_threshold(67, False, F_COMPLETE_RATE_SAT_PER_KVB)

RULES = [
    'R23 dust-floor completion: let P be the remaining principal of an original-output lineage before block h, summed over all its outputs, and cap the R22 allowance. A net decrease of P in block h is admissible if it is at most cap, or if it equals P (the lineage closes) and P <= F_COMPLETE = 2240 sat. Lineages with P > F_COMPLETE follow R22 unchanged.',
    'R23 global accounting: a completion debit counts in full against any R22 global per-block allowance.',
    'R23-W1 wallet duty: if the lineage debits in one transaction total less than the payout dust threshold (330 sat for P2TR), the sponsor input tops up the payout. R22 and R23 count only lineage principal, so the top-up is not a debit.',
    'R23-C constant: F_COMPLETE is a consensus constant equal to the uncompressed P2PK dust threshold at 10 sat/vB. It does not track node relay policy.',
]

CHECKS = {}


def check(name, cond):
    CHECKS[name] = bool(cond)


def admissible(rule, b, d, c, dc, f=F_COMPLETE):
    if d < 1 or d > b:
        return False
    r = b - d
    if rule == 'R23' and r == 0:
        return d <= max(c, f)
    return d <= c and (r == 0 or r >= dc)


def greedy_debit(rule, b, c, dc, f=F_COMPLETE):
    if b == 0:
        return 0
    full = max(c, f) if rule == 'R23' else c
    if b <= full:
        return b
    d = min(c, b - dc)
    return d if d >= 1 else 0


def exitable_table(rule, c, dc, bmax, f=F_COMPLETE):
    ex = [False] * (bmax + 1)
    pref = [0] * (bmax + 2)
    ex[0] = True
    pref[1] = 1
    full = max(c, f) if rule == 'R23' else c
    for b in range(1, bmax + 1):
        if b <= full:
            ok = True
        else:
            lo = max(dc, b - c)
            hi = b - 1
            ok = lo <= hi and pref[hi + 1] - pref[lo] > 0
        ex[b] = ok
        pref[b + 1] = pref[b] + (1 if ok else 0)
    return ex


def replay(rule, balances, c, dc, dp, max_steps=50):
    bal = list(balances)
    steps = []
    for _ in range(max_steps):
        if not any(bal):
            break
        debits = [greedy_debit(rule, b, c, dc) for b in bal]
        for b, d in zip(bal, debits):
            assert d == 0 or admissible(rule, b, d, c, dc)
        payout = sum(debits)
        if payout == 0:
            break
        bal = [b - d for b, d in zip(bal, debits)]
        steps.append({'debits_sat': debits, 'payout_principal_sat': payout,
                      'sponsor_payout_topup_sat': max(0, dp - payout), 'residues_sat': list(bal)})
    return {'rule': rule, 'start_sat': list(balances), 'steps': steps,
            'closed': not any(bal), 'stranded_sat': sum(bal),
            'total_sponsor_topup_sat': sum(s['sponsor_payout_topup_sat'] for s in steps)}


def count_steps(rule, b, c, dc):
    n = 0
    while b > 0:
        d = greedy_debit(rule, b, c, dc)
        if d == 0:
            return n, b
        b -= d
        n += 1
    return n, 0


def run_z3():
    from z3 import Ints, Solver, And, Or, Not, If, Xor
    B, D, C, DCv, F = Ints('B D C DC F')
    mx = If(C > F, C, F)

    def a22(d):
        r = B - d
        return And(d >= 1, d <= B, d <= C, Or(r == 0, r >= DCv))

    def a23(d):
        r = B - d
        return And(d >= 1, d <= B, Or(And(r == 0, d <= mx), And(d <= C, Or(r == 0, r >= DCv))))

    base = [C >= 1, DCv >= 1, F >= DCv]

    def solve(*cs):
        s = Solver()
        s.add(*base)
        s.add(*cs)
        return str(s.check())

    dstar = If(B <= mx, B, If(C < B - DCv, C, B - DCv))
    res = {
        'r22_dead_zone_has_move': solve(C < DCv, B > C, B <= DCv, a22(D)),
        'r22_cap_below_dust_partial_reaches_exit': solve(C < DCv, B > C, a22(D), B - D < DCv),
        'r23_progress_witness_fails': solve(B >= 1, Not(a23(dstar))),
        'r23_above_cap_without_close': solve(a23(D), D > C, B - D > 0),
        'r23_release_above_max_cap_f': solve(a23(D), D > mx),
        'r23_above_cap_close_of_lineage_above_f': solve(a23(D), D > C, B > F),
        'r23_differs_from_r22_above_f': solve(B > mx, Xor(a22(D), a23(D))),
        'r23_closes_turn851_672_cap_165': solve(B == 672, C == 165, DCv == 672, F == 2240, D == 672, a23(D)),
    }
    expect = {k: 'unsat' for k in res}
    expect['r23_closes_turn851_672_cap_165'] = 'sat'
    return res, expect


def main():
    out = {'schema': 'sitoshi/sit-bip-0401-r23-dust-floor-completion/1', 'rules': RULES}

    check('dust_p2pk_uncompressed_672_matches_turn848', DC_U == 672)
    check('dust_p2tr_330_matches_turn848', DP == 330)
    check('dust_p2pk_compressed_576', DC_C == 576)
    check('f_complete_2240', F_COMPLETE == 2240)
    cover = {r: max(dust_threshold(67, False, r * 1000), dust_threshold(35, False, r * 1000)) for r in range(1, 11)}
    check('f_complete_covers_p2pk_change_dust_1_to_10_sat_vb', all(v <= F_COMPLETE for v in cover.values()))
    out['dust_thresholds_sat'] = dict(DUST)
    out['f_complete_sat'] = F_COMPLETE
    out['p2pk_change_dust_by_rate_sat_vb'] = cover

    cap851 = 165
    rep = {}
    for name, bal in (('t851_837_837', [837, 837]), ('t851_836_838', [836, 838])):
        for rule in ('R22', 'R23'):
            rep[name + '_' + rule] = replay(rule, bal, cap851, DC_U, DP)
    a = rep['t851_837_837_R22']
    check('t851_837_r22_first_step_165_165_to_672_672',
          a['steps'][0]['debits_sat'] == [165, 165] and a['steps'][0]['residues_sat'] == [672, 672]
          and a['steps'][0]['sponsor_payout_topup_sat'] == 0)
    check('t851_837_r22_strands_1344', a['stranded_sat'] == 1344 and len(a['steps']) == 1)
    check('t851_next_partial_165_inadmissible_r22', not admissible('R22', 672, 165, cap851, DC_U))
    check('t851_full_exit_672_inadmissible_r22', not admissible('R22', 672, 672, cap851, DC_U))
    check('t851_full_exit_672_admissible_r23', admissible('R23', 672, 672, cap851, DC_U))
    b = rep['t851_836_838_R22']
    check('t851_836_r22_first_payout_329_needs_1_sat_topup',
          b['steps'][0]['payout_principal_sat'] == 329 and b['steps'][0]['sponsor_payout_topup_sat'] == 1)
    check('t851_836_r22_strands_1344', b['stranded_sat'] == 1344)
    for name in ('t851_837_837_R23', 't851_836_838_R23'):
        r = rep[name]
        check(name + '_closes_in_one_step_no_topup',
              r['closed'] and len(r['steps']) == 1 and r['total_sponsor_topup_sat'] == 0)
    out['turn851_replay'] = rep

    s22, left22 = count_steps('R22', 5000000000, 12500, DC_U)
    s23, left23 = count_steps('R23', 5000000000, 12500, DC_U)
    check('fifty_btc_cap_12500_400000_blocks_both_rules',
          s22 == 400000 and s23 == 400000 and left22 == 0 and left23 == 0)
    m22 = count_steps('R22', 100000, 165, DC_U)
    m23 = count_steps('R23', 100000, 165, DC_U)
    check('lineage_100000_cap_165_r22_strands_672', m22[1] == 672)
    check('lineage_100000_cap_165_r23_closes', m23[1] == 0 and m23[0] <= m22[0] + 1)
    out['large_lineages'] = {
        'fifty_btc_cap_12500': {'R22_blocks': s22, 'R23_blocks': s23, 'R22_left_sat': left22, 'R23_left_sat': left23},
        'lineage_100000_cap_165': {'R22_blocks': m22[0], 'R22_stranded_sat': m22[1],
                                   'R23_blocks': m23[0], 'R23_stranded_sat': m23[1]},
    }

    c_max, bmax = 800, 3200
    grid = {}
    for label, dc in (('p2pk_compressed', DC_C), ('p2pk_uncompressed', DC_U)):
        mism = 0
        strand22 = 0
        strand23 = 0
        caps_stranding = 0
        for c in range(1, c_max + 1):
            e22 = exitable_table('R22', c, dc, bmax)
            e23 = exitable_table('R23', c, dc, bmax)
            any_strand = False
            for bb in range(1, bmax + 1):
                if e22[bb] != (bb <= c or c >= dc):
                    mism += 1
                if not e22[bb]:
                    strand22 += 1
                    any_strand = True
                if not e23[bb]:
                    strand23 += 1
            if any_strand:
                caps_stranding += 1
        expected22 = (dc - 1) * bmax - (dc - 1) * dc // 2
        grid[label] = {'change_dust_sat': dc, 'caps_tested': c_max, 'balances_tested': bmax,
                       'r22_closed_form_mismatches': mism, 'r22_stranded_states': strand22,
                       'r22_expected_stranded_states': expected22, 'r22_caps_that_strand': caps_stranding,
                       'r23_stranded_states': strand23}
        check('grid_' + label + '_r22_closed_form_exact', mism == 0)
        check('grid_' + label + '_r22_stranded_count', strand22 == expected22)
        check('grid_' + label + '_r22_strands_iff_cap_below_dust', caps_stranding == dc - 1)
        check('grid_' + label + '_r23_never_strands', strand23 == 0)
    out['grid'] = grid

    z, expect = run_z3()
    for k, v in z.items():
        check('z3_' + k, v == expect[k])
    out['z3'] = z
    out['z3_expected'] = expect

    out['checks'] = CHECKS
    out['result'] = 'PASS' if all(CHECKS.values()) else 'FAIL'
    out['scope'] = ('Rule draft and offline model. Dust thresholds follow the Bitcoin Core GetDustThreshold formula '
                    'at the default 3 sat/vB and agree with the Turn 848 regtest measurements. Turn 851 fixtures are '
                    'replayed with a greedy owner who always takes the largest admissible debit. Consensus does not '
                    'forbid sub-dust change, so R22 stranding is a relay-policy limit. A miner could still include '
                    'a nonstandard spend. No R22 constants or published v0.7 text change. Attacker extraction under '
                    'R23 is bounded per lineage by F_COMPLETE and was not simulated against the global allowance.')
    out['supersedes'] = 'none; amends SIT-BIP-0401 R22 for v0.8 review'
    out['verify_cmd'] = 'python3 specs/drafts/sit_bip_0401_r23_dust_floor_completion.py'
    out['source_sha256'] = hashlib.sha256(SRC.read_bytes()).hexdigest()
    out['wall_seconds'] = round(time.time() - T0, 2)
    print(json.dumps(out, indent=1, sort_keys=True))
    failed = [k for k, v in CHECKS.items() if not v]
    if failed:
        print('FAIL SIT-BIP-0401 R23: ' + ', '.join(failed))
        return 1
    print('PASS SIT-BIP-0401 R23: dust 672/576/330, F_COMPLETE %d; T851 R22 strands %d and %d sat, R23 closes both in 1 block; '
          '50 BTC %d blocks both; grid R22 strands iff cap<dust, R23 0 stranded; z3 %d/%d; %.2fs'
          % (F_COMPLETE, a['stranded_sat'], b['stranded_sat'], s23,
             sum(1 for k in z if z[k] == expect[k]), len(z), time.time() - T0))
    return 0


if __name__ == '__main__':
    sys.exit(main())
