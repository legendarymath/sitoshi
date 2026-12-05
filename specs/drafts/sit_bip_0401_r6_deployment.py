#!/usr/bin/env python3
'''SIT-BIP-0401 R6: deployment and template rules for the tagged-outflow cap.

Consensus rules R5.1-R5.6 (Turn 103) are unchanged. R6 answers Red-Team Turn 101:
tagged P2PK spends are standard today, and the cap binds on value while miners
rank by feerate.

R6.1 Template objective. p = feerate (sat/vB) of the lowest-feerate untagged
     transaction in the candidate block, 0 if the block is not full. A tagged
     transaction's net value is fee - p*vsize. Within the 1 BTC flow budget,
     tagged transactions are ranked by net value per floored flow sat.
R6.2 Mempool ceiling (policy). An upgraded node keeps the floored flow of its
     tagged mempool at or below 1 BTC. A tagged transaction that does not fit
     may evict entries with strictly lower net value per flow sat.
R6.3 Withheld relay (policy). Upgraded nodes set a service bit and announce
     tagged spends only to peers that set it (precedent: BIP144 NODE_WITNESS).
R6.4 Activation. Version-bits signalling for R5 consensus enforcement starts
     no earlier than one release after R6.2 and R6.3 ship.

Model limits: synthetic demand (uniform 0.1-1 BTC flows, Poisson arrivals),
exponential 2 s hop latency, instant block propagation, an invalid block is
discarded without reorg, old miners include every tagged spend they hold,
old mempools never expire entries during the run.
'''
import heapq
import itertools
import json
import random

import z3

CAP = 100_000_000
BLOCK_S = 600.0
LAT_MEAN_S = 2.0
H_OLD = 0.05
MODES = ('r5_policy', 'ceiling', 'ceiling_withhold')
DEMANDS = (0.5, 0.9, 1.5)
SEEDS = (1, 2, 3)


def score(tx, p):
    return (tx['fee'] - p * tx['vsize']) / tx['flow']


def pinning():
    att_vb, att_fee, w_vb = 155, 7_750, 2_321
    feerate_req = att_fee * w_vb // att_vb + 1
    rows = {}
    for p in (0, 1, 2, 10, 50):
        req = att_fee + p * (w_vb - att_vb) + 1
        rows[str(p)] = {'net_value_required_sat': req,
                        'feerate_only_required_sat': feerate_req,
                        'pinning_premium_under_feerate_only_sat': feerate_req - req}
    assert feerate_req == 116_051
    assert rows['0']['net_value_required_sat'] == 7_751
    assert rows['50']['net_value_required_sat'] == 116_051
    assert rows['2']['net_value_required_sat'] == 12_083
    p = 2
    w_fee = rows['2']['net_value_required_sat']
    w_net = w_fee - p * w_vb
    a_net = att_fee - p * att_vb
    assert w_net == a_net + 1
    assert att_fee * w_vb > w_fee * att_vb
    return {'attacker': {'vsize_vB': att_vb, 'fee_sat': att_fee},
            'wallet_vsize_vB': w_vb,
            'by_marginal_feerate_sat_per_vB': rows,
            'miner_check_p2': {'wallet_net_sat': w_net, 'attacker_net_sat': a_net,
                               'feerate_only_template_picks': 'attacker',
                               'feerate_only_revenue_loss_sat': w_net - a_net},
            'turn101_ratio_reproduced': round(feerate_req / 7_751, 2)}


def z3_checks():
    K = 6
    f = [z3.Int('f%d' % i) for i in range(K)]
    A = [z3.Bool('a%d' % i) for i in range(K)]
    B = [z3.Bool('b%d' % i) for i in range(K)]
    S = [z3.Bool('s%d' % i) for i in range(K)]

    def tot(sel):
        return z3.Sum([z3.If(sel[i], f[i], 0) for i in range(K)])

    base = [z3.And(f[i] >= 0, f[i] <= CAP) for i in range(K)]
    r = {}
    s = z3.Solver()
    s.add(*base)
    s.add(tot(A) <= CAP)
    s.add(*[z3.Implies(S[i], A[i]) for i in range(K)])
    s.add(tot(S) > CAP)
    r['block_from_one_ceiling_mempool_over_cap'] = str(s.check())
    for bound, key in ((CAP, 'block_from_union_of_two_ceiling_mempools_over_cap'),
                       (2 * CAP, 'block_from_union_of_two_ceiling_mempools_over_2cap')):
        s = z3.Solver()
        s.add(*base)
        s.add(tot(A) <= CAP, tot(B) <= CAP)
        s.add(*[z3.Implies(S[i], z3.Or(A[i], B[i])) for i in range(K)])
        s.add(tot(S) > bound)
        r[key] = str(s.check())
    ok = True
    for p in (0, 1, 2, 10, 50):
        fa, va, vw, fw = z3.Ints('fa va vw fw')
        s = z3.Solver()
        s.add(fa >= 0, va >= 1, vw >= 1, fw == fa + p * (vw - va) + 1)
        s.add(z3.Not(fw - p * vw > fa - p * va))
        if str(s.check()) != 'unsat':
            ok = False
    r['net_value_threshold_fails_to_win'] = 'unsat' if ok else 'sat'
    r['z3_version'] = z3.get_version_string()
    return r


def simulate(demand_btc, mode, seed, n=40, deg=4, n_old=4, blocks=200, p=1, expiry=6):
    ceiling = mode != 'r5_policy'
    withhold = mode == 'ceiling_withhold'
    g = random.Random(seed)
    old = set(g.sample(range(n), n_old))
    peers = [set() for _ in range(n)]
    for a in range(n):
        while len(peers[a]) < deg:
            b = g.randrange(n)
            if b != a:
                peers[a].add(b)
                peers[b].add(a)
    btimes = []
    t = 0.0
    for _ in range(blocks):
        t += g.expovariate(1.0 / BLOCK_S)
        btimes.append(t)
    lam = demand_btc / 0.55 / BLOCK_S
    txs = []
    t = 0.0
    while True:
        t += g.expovariate(lam)
        if t >= btimes[-1]:
            break
        vs = g.randint(155, 2321)
        rate = g.randint(1, 50)
        txs.append({'id': len(txs), 't': t, 'flow': g.randint(CAP // 10, CAP),
                    'vsize': vs, 'fee': vs * rate, 'origin': g.randrange(n)})
    upgraded = [v for v in range(n) if v not in old]
    old_sorted = sorted(old)
    miners = [g.choice(old_sorted) if g.random() < H_OLD else g.choice(upgraded)
              for _ in range(blocks)]
    lat = random.Random(seed * 7919 + 17)
    Q = []
    seq = itertools.count()
    for tx in txs:
        heapq.heappush(Q, (tx['t'], next(seq), 'new', tx['id'], 0))
    for i, bt in enumerate(btimes):
        heapq.heappush(Q, (bt, next(seq), 'blk', i, 0))
    mem = [dict() for _ in range(n)]
    mflow = [0] * n
    confirmed = set()
    born = {}
    live = []
    st = {'samples': 0, 'old_over': 0, 'old_flow_sum': 0, 'old_mined': 0,
          'old_mined_invalid': 0, 'confirmed_flow': 0, 'max_up_flow': 0}

    def add(v, tx):
        mem[v][tx['id']] = tx
        mflow[v] += tx['flow']
        if v not in old:
            st['max_up_flow'] = max(st['max_up_flow'], mflow[v])

    def drop(v, tid):
        mflow[v] -= mem[v].pop(tid)['flow']

    def accept(v, tx):
        tid = tx['id']
        if tid in mem[v] or tid in confirmed:
            return False
        if v in old or not ceiling:
            add(v, tx)
            return True
        need = mflow[v] + tx['flow'] - CAP
        if need > 0:
            s_new = score(tx, p)
            freed = 0
            ev = []
            for c in sorted(mem[v].values(), key=lambda x: (score(x, p), x['id'])):
                if score(c, p) >= s_new:
                    break
                ev.append(c['id'])
                freed += c['flow']
                if freed >= need:
                    break
            if freed < need:
                return False
            for cid in ev:
                drop(v, cid)
        add(v, tx)
        return True

    def announce(v, tid, now):
        for w in peers[v]:
            if withhold and v not in old and w in old:
                continue
            heapq.heappush(Q, (now + lat.expovariate(1.0 / LAT_MEAN_S), next(seq), 'arr', w, tid))

    done = 0
    while Q:
        now, _, kind, a, b = heapq.heappop(Q)
        if kind == 'new':
            tx = txs[a]
            born[a] = done
            live.append(a)
            if accept(tx['origin'], tx):
                announce(tx['origin'], a, now)
        elif kind == 'arr':
            if accept(a, txs[b]):
                announce(a, b, now)
        else:
            for v in old_sorted:
                st['samples'] += 1
                st['old_flow_sum'] += mflow[v]
                if mflow[v] > CAP:
                    st['old_over'] += 1
            m = miners[a]
            if m in old:
                sel = list(mem[m].values())
                valid = sum(x['flow'] for x in sel) <= CAP
                st['old_mined'] += 1
                st['old_mined_invalid'] += 0 if valid else 1
            else:
                sel = []
                tot = 0
                for x in sorted(mem[m].values(), key=lambda x: (-score(x, p), x['id'])):
                    if tot + x['flow'] <= CAP:
                        sel.append(x)
                        tot += x['flow']
                assert tot <= CAP
                valid = True
            if valid:
                for x in sel:
                    confirmed.add(x['id'])
                    st['confirmed_flow'] += x['flow']
                    for v in range(n):
                        if x['id'] in mem[v]:
                            drop(v, x['id'])
            done += 1
            if a == blocks - 1:
                break
            live = [tid for tid in live if tid not in confirmed and done - born[tid] < expiry]
            for tid in live:
                tx = txs[tid]
                o = tx['origin']
                if tid in mem[o] or accept(o, tx):
                    announce(o, tid, now)
    return {'over_rate': st['old_over'] / st['samples'],
            'old_flow_mean': st['old_flow_sum'] / st['samples'],
            'old_mined': st['old_mined'], 'old_mined_invalid': st['old_mined_invalid'],
            'confirmed_per_block': st['confirmed_flow'] / blocks,
            'max_up_flow': st['max_up_flow'], 'txs': len(txs)}


def main():
    pin = pinning()
    z = z3_checks()
    assert z['block_from_one_ceiling_mempool_over_cap'] == 'unsat'
    assert z['block_from_union_of_two_ceiling_mempools_over_cap'] == 'sat'
    assert z['block_from_union_of_two_ceiling_mempools_over_2cap'] == 'unsat'
    assert z['net_value_threshold_fails_to_win'] == 'unsat'
    sims = {}
    for mode in MODES:
        sims[mode] = {}
        for d in DEMANDS:
            runs = [simulate(d, mode, s) for s in SEEDS]
            k = len(runs)
            over = sum(r['over_rate'] for r in runs) / k
            max_up = max(r['max_up_flow'] for r in runs)
            if mode != 'r5_policy':
                assert max_up <= CAP, (mode, d, max_up)
            sims[mode][str(d)] = {
                'old_template_over_cap_rate': round(over, 4),
                'expected_orphan_rate_at_5pct_old_hash': round(H_OLD * over, 5),
                'mean_old_mempool_tagged_flow_BTC': round(sum(r['old_flow_mean'] for r in runs) / k / 1e8, 3),
                'old_blocks_mined': sum(r['old_mined'] for r in runs),
                'old_blocks_invalid': sum(r['old_mined_invalid'] for r in runs),
                'tagged_BTC_confirmed_per_block': round(sum(r['confirmed_per_block'] for r in runs) / k / 1e8, 4),
                'max_upgraded_mempool_flow_BTC': round(max_up / 1e8, 4),
                'txs_total': sum(r['txs'] for r in runs)}
    out = {'proposal': 'sit-bip-0401-exposed-key-rate-limit', 'revision': 'R6',
           'consensus_rules': 'R5.1-R5.6 unchanged (Turn 103)',
           'pinning': pin, 'z3': z,
           'deployment_sim': {'nodes': 40, 'old_nodes': 4, 'min_degree': 4, 'blocks_per_run': 200,
                              'seeds': list(SEEDS), 'old_hashrate': H_OLD, 'p_sat_per_vB': 1,
                              'rebroadcast_expiry_blocks': 6, 'results': sims},
           'scope': 'Python policy and template model. No bitcoind patch. Demand is synthetic. Old-miner rates are counterfactual samples of every old node at every block time.'}
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS SIT-BIP-0401 R6: net-value template arithmetic, ceiling Z3 bounds, upgraded mempools never exceed 1 BTC, deployment orphan exposure measured for 3 relay modes')


if __name__ == '__main__':
    main()
