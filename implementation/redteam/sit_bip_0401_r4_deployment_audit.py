#!/usr/bin/env python3
# SIT-BIP-0401 R4 Red-Team audit (Agent 04).
# 1. Independent replay of Turn 96 credit scope: same-tx, same-script credit, per-tx zero floor.
# 2. Deployment: R4 limits spends that current Bitcoin Core policy relays and mines as standard
#    (P2PK scriptPubKey, push-only scriptSig). Non-upgraded miners therefore assemble blocks that
#    upgraded nodes reject. Modeled with a seeded mempool simulation.
# 3. Allowance pricing: the cap is a value resource, but Core ranks by fee per vbyte. A compact
#    1-in/1-out spend can take the whole 1 BTC allowance from a fragmented wallet.
import bisect
import json
import math
import random
from fractions import Fraction

from z3 import And, If, Int, Solver, Sum, get_version_string

COIN = 100_000_000
CAP = COIN
MIN_FLOW = COIN // 10
TEMPLATE_WU = 3_996_000


def p2pk_input_wu(der_len=71):
    script_sig = 1 + der_len + 1
    return 4 * (36 + 1 + script_sig + 4)


P2PK_OUT_WU = 4 * (8 + 1 + 35)
P2WPKH_OUT_WU = 4 * (8 + 1 + 22)
TX_OVERHEAD_WU = 4 * (4 + 1 + 1 + 4)


def tx_wu(n_in, out_wus):
    assert 0 < n_in < 253 and 0 < len(out_wus) < 253
    return TX_OVERHEAD_WU + n_in * p2pk_input_wu() + sum(out_wus)


def vbytes(wu):
    return (wu + 3) // 4


def coin(script, value, tagged):
    return {'script': script, 'value': value, 'tagged': tagged}


def r4_flows(tx):
    tagged_scripts = {c['script'] for c in tx['inputs'] if c['tagged']}
    t_in = sum(c['value'] for c in tx['inputs'] if c['tagged'])
    t_out = sum(o['value'] for o in tx['outputs'] if o['script'] in tagged_scripts)
    raw = t_in - t_out
    return max(0, raw), raw


def r4_valid(block):
    return sum(r4_flows(tx)[0] for tx in block) <= CAP


def v3_valid(block):
    return sum(r4_flows(tx)[1] for tx in block) <= CAP


def tagged_supply_drop(block):
    return sum(r4_flows(tx)[1] for tx in block)


def float_swap_replay():
    tx1 = {'inputs': [coin('A', 1 * COIN, True), coin('F', 49 * COIN, False)],
           'outputs': [{'script': 'A', 'value': 50 * COIN}]}
    tx2 = {'inputs': [coin('B', 50 * COIN, True)],
           'outputs': [{'script': 'W', 'value': 50 * COIN}]}
    block = [tx1, tx2]
    res = {
        'r4_flow_BTC': sum(r4_flows(t)[0] for t in block) / COIN,
        'r4_valid': r4_valid(block),
        'v3_valid': v3_valid(block),
        'tagged_supply_drop_BTC': tagged_supply_drop(block) / COIN,
        'liquid_released_from_B_BTC': 50.0,
        'note': 'R4 rejects; the harm V3 admits is theft latency, not tagged-supply loss',
    }
    assert res['r4_valid'] is False and res['v3_valid'] is True
    assert res['tagged_supply_drop_BTC'] == 1.0 and res['r4_flow_BTC'] == 50.0
    return res


def chained_change():
    tx1 = {'inputs': [coin('A', 2 * COIN, True)],
           'outputs': [{'script': 'W', 'value': 60_000_000}, {'script': 'A', 'value': 140_000_000}]}
    tx2 = {'inputs': [coin('A', 140_000_000, True)],
           'outputs': [{'script': 'W', 'value': 60_000_000}, {'script': 'A', 'value': 80_000_000}]}
    res = {
        'tx1_alone_valid': r4_valid([tx1]),
        'tx2_alone_valid': r4_valid([tx2]),
        'both_in_one_block_valid': r4_valid([tx1, tx2]),
        'block_flow_BTC': sum(r4_flows(t)[0] for t in [tx1, tx2]) / COIN,
    }
    assert res['tx1_alone_valid'] and res['tx2_alone_valid']
    assert res['both_in_one_block_valid'] is False
    return res


def allowance_pricing():
    pool = [
        {'name': 'attacker_compact_1in_1out', 'wu': tx_wu(1, [P2WPKH_OUT_WU]), 'fee': 7_750, 'flow': CAP},
        {'name': 'honest_change_1in_2out', 'wu': tx_wu(1, [P2WPKH_OUT_WU, P2PK_OUT_WU]), 'fee': 8_955, 'flow': CAP},
        {'name': 'honest_fragmented_20in_1out', 'wu': tx_wu(20, [P2WPKH_OUT_WU]), 'fee': 20_000, 'flow': CAP},
    ]
    for t in pool:
        t['vB'] = vbytes(t['wu'])
        t['sat_per_vB'] = round(t['fee'] / t['vB'], 3)
    assert [t['wu'] for t in pool] == [620, 796, 9284]
    assert [t['vB'] for t in pool] == [155, 199, 2321]
    legacy_flow = sum(t['flow'] for t in pool)
    ranked = sorted(pool, key=lambda t: Fraction(t['fee'], t['vB']), reverse=True)
    rem, greedy = CAP, []
    for t in ranked:
        if t['flow'] <= rem:
            rem -= t['flow']
            greedy.append(t['name'])
    greedy_fee = sum(t['fee'] for t in pool if t['name'] in greedy)
    best_fee, best = 0, []
    for mask in range(1, 1 << len(pool)):
        sel = [pool[i] for i in range(len(pool)) if (mask >> i) & 1]
        if sum(t['flow'] for t in sel) <= CAP and sum(t['wu'] for t in sel) <= TEMPLATE_WU:
            fee = sum(t['fee'] for t in sel)
            if fee > best_fee:
                best_fee, best = fee, [t['name'] for t in sel]
    att, frag = pool[0], pool[2]
    frag_min_fee_greedy = att['fee'] * frag['vB'] // att['vB'] + 1
    frag_min_fee_knapsack = att['fee'] + 1
    assert greedy == ['attacker_compact_1in_1out'] and greedy_fee == 7_750
    assert best == ['honest_fragmented_20in_1out'] and best_fee == 20_000
    assert legacy_flow == 3 * CAP
    assert frag_min_fee_greedy == 116_051
    return {
        'pool': pool,
        'flow_unaware_template_flow_BTC': legacy_flow / COIN,
        'flow_unaware_template_r4_valid': legacy_flow <= CAP,
        'flow_aware_feerate_greedy': greedy,
        'flow_aware_feerate_greedy_fee_sat': greedy_fee,
        'fee_optimal_selection': best,
        'fee_optimal_fee_sat': best_fee,
        'fragmented_min_fee_to_win_feerate_greedy_sat': frag_min_fee_greedy,
        'fragmented_min_fee_to_win_fee_optimal_sat': frag_min_fee_knapsack,
        'fee_ratio_greedy_over_optimal': round(frag_min_fee_greedy / frag_min_fee_knapsack, 2),
        'attacker_daily_monopoly_fee_sat_under_greedy': 144 * att['fee'],
        'attacker_daily_tagged_BTC_consumed': 144,
    }


def poisson(rng, lam):
    limit = math.exp(-lam)
    k, p = 0, 1.0
    while True:
        p *= rng.random()
        if p <= limit:
            return k
        k += 1


def simulate(lam, old_share=0.05, blocks=4000, seed=401, mempool_cap=5000):
    rng = random.Random(seed)
    pool = []
    seq = 0
    old_blocks = old_invalid = 0
    for _ in range(blocks):
        for _ in range(poisson(rng, lam)):
            seq += 1
            feerate = rng.randint(1, 100)
            flow = rng.randint(MIN_FLOW, CAP)
            bisect.insort(pool, (-feerate, seq, flow))
            if len(pool) > mempool_cap:
                pool.pop()
        if rng.random() < old_share:
            old_blocks += 1
            if sum(item[2] for item in pool) > CAP:
                old_invalid += 1
            else:
                pool = []
        else:
            rem, keep = CAP, []
            for idx, item in enumerate(pool):
                if rem < MIN_FLOW:
                    keep.extend(pool[idx:])
                    break
                if item[2] <= rem:
                    rem -= item[2]
                else:
                    keep.append(item)
            pool = keep
    return {
        'arrivals_per_block': lam,
        'mean_demand_BTC_per_block': round(lam * 0.55, 4),
        'non_upgraded_hashrate_share': old_share,
        'blocks': blocks,
        'non_upgraded_blocks': old_blocks,
        'non_upgraded_blocks_invalid': old_invalid,
        'old_miner_invalid_rate': round(old_invalid / old_blocks, 4) if old_blocks else None,
        'orphaned_share_of_all_blocks': round(old_invalid / blocks, 4),
        'final_backlog_tx': len(pool),
    }


def z3_queries():
    n = 3
    tin = [Int('tin%d' % i) for i in range(n)]
    tout = [Int('tout%d' % i) for i in range(n)]
    raw = [tin[i] - tout[i] for i in range(n)]
    flows = [If(raw[i] > 0, raw[i], 0) for i in range(n)]
    lim = 21_000_000 * COIN
    base = And(*[And(tin[i] >= 0, tout[i] >= 0, tin[i] <= lim, tout[i] <= lim) for i in range(n)])
    out = {}
    s = Solver()
    s.add(base, Sum(flows) <= CAP, Sum(raw) > CAP)
    out['r4_valid_and_tagged_drop_above_cap'] = str(s.check())
    s = Solver()
    s.add(base, *[flows[i] <= CAP for i in range(n)], Sum(flows) > CAP)
    out['individually_valid_txs_union_invalid'] = str(s.check())
    s = Solver()
    s.add(base, Sum(raw) <= CAP, Sum(flows) > CAP)
    out['v3_valid_and_r4_invalid'] = str(s.check())
    assert out['r4_valid_and_tagged_drop_above_cap'] == 'unsat'
    assert out['individually_valid_txs_union_invalid'] == 'sat'
    assert out['v3_valid_and_r4_invalid'] == 'sat'
    return out


def main():
    assert p2pk_input_wu() == 456 and P2PK_OUT_WU == 176 and P2WPKH_OUT_WU == 124
    swap = float_swap_replay()
    chain = chained_change()
    pricing = allowance_pricing()
    sims = [simulate(lam) for lam in (0.25, 0.5, 1.0, 2.0, 5.0)]
    assert all(s['non_upgraded_blocks'] > 0 for s in sims)
    assert sims[-1]['old_miner_invalid_rate'] >= 0.95
    assert sims[0]['old_miner_invalid_rate'] < sims[-1]['old_miner_invalid_rate']
    z = z3_queries()
    report = {
        'proposal': 'sit-bip-0401-exposed-key-rate-limit',
        'audited_revision': 'R4 (Turn 96)',
        'weights_WU': {'p2pk_input': p2pk_input_wu(), 'p2pk_output': P2PK_OUT_WU,
                       'p2wpkh_output': P2WPKH_OUT_WU, 'legacy_tx_overhead': TX_OVERHEAD_WU},
        'float_swap': swap,
        'chained_change': chain,
        'allowance_pricing': pricing,
        'deployment_split_model': sims,
        'z3': {'queries': z, 'z3_version': get_version_string()},
        'policy_premise': 'Bitcoin Core IsStandard accepts P2PK (TxoutType::PUBKEY) outputs and push-only scriptSigs; cited from policy source, not executed here',
        'scope': 'Independent Python model of R2 tagging and R4 flow. Mempool demand is synthetic (uniform 0.1-1 BTC flows, Poisson arrivals). No bitcoind patch.',
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS SIT-BIP-0401 R4 audit: credit scope holds (Z3), float swap and chained change rejected, standard-spend deployment split and feerate allowance pinning quantified')


if __name__ == '__main__':
    main()
