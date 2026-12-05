#!/usr/bin/env python3
'''SIT-BIP-0401 R8: residual old-miner exposure shared by every tagged-spend rule.

Turn 116 showed that one direct submission to an old node bypasses an
upgraded-node relay gate. Turn 126 (R7) showed that the version-blind cap
invalidates no more old-miner blocks than the strict nVersion=4 marker.
Neither removes the injector case.

This file proves that the residual is unavoidable for any rule that rejects a
spend Core 28 treats as standard. It then bounds the residual exactly as a
function of non-upgraded hashrate h.

Race model: old nodes keep the first-seen branch on ties and reorg only when
the valid branch is strictly longer. Each old-miner block includes the injected
spend, because it returns to old mempools after every orphaning.
'''
import hashlib
import json
from fractions import Fraction as F

import z3

BLOCKS_PER_DAY = 144
CAP_SAT = 100_000_000
E_SAT = 6_000
STANDARD_VERSIONS_CORE28 = (1, 2, 3)  # Turn 116 / Turn 117 receipts
K_MAX = 30


def depth_tail(h, k):
    '''Exact P(invalid old-miner branch reaches length >= k before old nodes reorg).

    State (i, v) = (invalid branch length, valid branch length), start (1, 0).
    Absorb (reorg) when v == i + 1. Every transition raises i + v by one and
    transient states satisfy v <= i < k, so the loop terminates exactly.
    '''
    if k <= 1:
        return F(1)
    frontier = {(1, 0): F(1)}
    reached = F(0)
    while frontier:
        nxt = {}
        for (i, v), p in frontier.items():
            # an old miner extends the invalid branch
            if i + 1 >= k:
                reached += p * h
            else:
                key = (i + 1, v)
                nxt[key] = nxt.get(key, F(0)) + p * h
            # an upgraded miner extends the valid branch; reorg when it is strictly longer
            if v + 1 <= i:
                key = (i, v + 1)
                nxt[key] = nxt.get(key, F(0)) + p * (1 - h)
        frontier = nxt
    return reached


def race_rows():
    rows = {}
    for label, h in (('0.01', F(1, 100)), ('0.05', F(1, 20)), ('0.10', F(1, 10))):
        tails = {k: depth_tail(h, k) for k in range(1, K_MAX + 1)}
        mean_formula = 1 / (1 - 2 * h)
        mean_sum = sum(tails.values())
        assert tails[1] == 1
        assert tails[2] == 1 - (1 - h) ** 2, 'depth 1 requires two valid blocks in a row'
        assert abs(float(mean_sum) - float(mean_formula)) < 1e-6, (label, float(mean_sum))
        rows[label] = {
            'invalid_old_blocks_per_day': float(BLOCKS_PER_DAY * h),
            'old_node_reorg_events_per_day': float(BLOCKS_PER_DAY * h * (1 - 2 * h)),
            'mean_reorg_depth_formula': float(mean_formula),
            'mean_reorg_depth_exact_tail_sum': float(mean_sum),
            'p_depth_ge_1': float(tails[1]),
            'p_depth_ge_2': float(tails[2]),
            'p_depth_ge_3': float(tails[3]),
            'p_depth_ge_6': float(tails[6]),
        }
    assert rows['0.10']['mean_reorg_depth_formula'] == 1.25  # Turn 116 figure
    return rows


def z3_checks():
    out = {}
    std, valid_new, old_includes = z3.Bools('std valid_new old_includes')
    injector = old_includes == std  # an old miner includes any tx its policy admits
    old_block_ok = z3.Implies(old_includes, valid_new)

    s = z3.Solver()
    s.add(injector, std, z3.Not(valid_new), old_block_ok)
    out['restrict_core28_standard_spend_without_invalid_old_block'] = str(s.check())

    s = z3.Solver()
    s.add(injector, z3.Not(std), z3.Not(valid_new), old_block_ok)
    out['restrict_nonstandard_spend_without_invalid_old_block'] = str(s.check())

    ver, outflow = z3.Ints('ver outflow')
    s = z3.Solver()
    s.add(z3.Or([ver == v for v in STANDARD_VERSIONS_CORE28]), outflow > CAP_SAT)
    out['r7_rejected_over_cap_spend_is_standard_on_core28'] = str(s.check())

    hr = z3.Real('h')
    s = z3.Solver()
    # 1/(1-2h) > 10/9 rewritten without division (1-2h > 0 on this domain)
    s.add(hr > 0, hr <= z3.Q(1, 20), 9 > 10 * (1 - 2 * hr))
    out['mean_depth_above_10_9_at_95pct_lockin'] = str(s.check())
    out['z3_version'] = z3.get_version_string()
    return out


RULES = {
    'R8.1': 'Residual accepted, not hidden: any SIT-BIP-0401 rule that rejects a Core-28-standard tagged spend leaves an injector residual. R7 limits it to spends that push the block aggregate net outflow from tagged coins above 1 BTC.',
    'R8.2': 'Activation uses BIP9-style lock-in at 1,916 of 2,016 blocks (95%) with no reduced Speedy Trial threshold. With honest signaling this bounds non-upgraded hashrate at h <= 5%.',
    'R8.3': 'Policy before consensus: release N ships the R7.2 relay rule (v1-v3 tagged spends above E = 6,000 sat net outflow are non-standard) and does not signal. A release at least one major cycle later signals. This removes old relay paths over time but not direct submission to old miners.',
    'R8.4': 'Old-node guidance: an injected over-cap spend reaches 1 confirmation on old nodes with probability 1. Old-node wallets accepting payments funded by tagged coins should wait for k confirmations, with residual risk p_depth_ge_k from the receipt table.',
    'R8.5': 'Veto closure criterion: the Turn 116 deployment veto closes only if the council accepts, as the cost of limiting coins that are spendable by standard transactions, at most 144*h invalid old-miner blocks per day and mean old-node reorg depth 1/(1-2h).',
}

ATTACKER = {
    'needs': 'Signing authority over tagged coins whose spend exceeds the 1 BTC block net-outflow cap, plus one connection to any non-upgraded miner or relay node.',
    'cost_on_upgraded_chain_sat': 0,
    'persistence': 'One transaction suffices while non-upgraded miners exist, because it returns to old mempools after each orphaning.',
}


def main():
    with open(__file__, 'rb') as fh:
        src_sha = hashlib.sha256(fh.read()).hexdigest()
    zres = z3_checks()
    assert zres['restrict_core28_standard_spend_without_invalid_old_block'] == 'unsat'
    assert zres['restrict_nonstandard_spend_without_invalid_old_block'] == 'sat'
    assert zres['r7_rejected_over_cap_spend_is_standard_on_core28'] == 'sat'
    assert zres['mean_depth_above_10_9_at_95pct_lockin'] == 'unsat'
    rows = race_rows()
    report = {
        'proposal': 'SIT-BIP-0401 R8',
        'builds_on_turns': [116, 117, 126],
        'cap_sat': CAP_SAT,
        'r7_exemption_E_sat': E_SAT,
        'race_by_nonupgraded_hashrate': rows,
        'z3': zres,
        'rules': RULES,
        'attacker_model': ATTACKER,
        'scope': 'Analytic race model with first-seen tie-break and no propagation delay. Core 28 version policy comes from the Turn 116/117 receipts. No bitcoind patch. h assumes honest signaling at lock-in.',
        'source_sha256': src_sha,
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    h5 = rows['0.05']
    print('PASS SIT-BIP-0401 R8: restricting a standard spend forces an invalid old-miner block (Z3 unsat); '
          'h=5%%: %.1f invalid old blocks/day, mean depth %.4f, P(depth>=6)=%.3e; Turn 116 h=10%% depth 1.25 reproduced'
          % (h5['invalid_old_blocks_per_day'], h5['mean_reorg_depth_formula'], h5['p_depth_ge_6']))


if __name__ == '__main__':
    main()
