#!/usr/bin/env python3
# Red-Team audit of the SIT-BIP-0401 R5 blockers left open by Turn 101.
#
# Blocker A (allowance pinning): Core-style feerate greedy ranks by fee/vsize,
# so a small tagged spend can take the whole 1 BTC flow allowance. We test a
# multi-pass template: rank by fee/(vsize + lam*flow) for each lam in a grid
# that includes lam=0, keep the best valid template. Compared to brute force.
#
# Blocker B (deployment split): non-upgraded miners mine standard P2PK spends
# whose union breaks the cap. We model the orphan rate and old-node fork depth,
# then test a counter-rule: spends of tagged coins must use nVersion=4, which
# current Bitcoin Core policy treats as non-standard (premise cited, not
# executed), so policy-following old miners never see those spends.
import json
import random
from collections import deque
from functools import lru_cache

import numpy as np
import z3

CAP = 100_000_000
LAM_GRID = [0.0] + [10.0 ** (e / 4.0) for e in range(-32, 5)]
PIN = (155, CAP, 7_750)
WALLET_VB = 2_321


def greedy(txs, cap_v, lam, enforce_flow=True):
    order = sorted(range(len(txs)),
                   key=lambda i: -txs[i][2] / (txs[i][0] + lam * txs[i][1]))
    v = f = fee = 0
    sel = []
    for i in order:
        tv, tf, tfee = txs[i]
        if v + tv > cap_v:
            continue
        if enforce_flow and f + tf > CAP:
            continue
        v += tv
        f += tf
        fee += tfee
        sel.append(i)
    return fee, v, f, sel


def multipass(txs, cap_v):
    best = None
    for lam in LAM_GRID:
        r = greedy(txs, cap_v, lam)
        if best is None or r[0] > best[0]:
            best = r
    return best


def brute(txs, cap_v):
    n = len(txs)
    a = np.array(txs, dtype=np.int64)
    masks = ((np.arange(1 << n)[:, None] >> np.arange(n)) & 1).astype(np.int64)
    V = masks @ a[:, 0]
    F = masks @ a[:, 1]
    FEE = masks @ a[:, 2]
    ok = (V <= cap_v) & (F <= CAP)
    return int(FEE[ok].max())


def make_mempool(rng, n=14):
    txs = []
    for _ in range(n):
        v = rng.randint(10, 80)
        rate = rng.lognormvariate(3.0, 0.8)
        flow = rng.randint(10, 100) * 1_000_000 if rng.random() < 0.5 else 0
        txs.append((v, flow, max(1, int(v * rate))))
    return txs


def template_benchmark(instances=200, cap_v=300, seed=101):
    rng = random.Random(seed)
    wo_invalid = skip_eq = multi_eq = multi_beats = 0
    skip_r = []
    multi_r = []
    for _ in range(instances):
        txs = make_mempool(rng)
        opt = brute(txs, cap_v)
        w = greedy(txs, cap_v, 0.0, enforce_flow=False)
        if w[2] > CAP:
            wo_invalid += 1
        s = greedy(txs, cap_v, 0.0)
        m = multipass(txs, cap_v)
        assert s[2] <= CAP and m[2] <= CAP and s[1] <= cap_v and m[1] <= cap_v
        assert s[0] <= m[0] <= opt
        skip_eq += int(s[0] == opt)
        multi_eq += int(m[0] == opt)
        multi_beats += int(m[0] > s[0])
        skip_r.append(s[0] / opt)
        multi_r.append(m[0] / opt)
    return {
        'instances': instances, 'txs_per_instance': 14, 'weight_capacity_units': cap_v,
        'lam_passes': len(LAM_GRID),
        'weight_only_greedy_invalid': wo_invalid,
        'skip_greedy_equals_optimum': skip_eq,
        'multipass_equals_optimum': multi_eq,
        'multipass_strictly_beats_skip': multi_beats,
        'skip_fee_over_opt_mean': round(sum(skip_r) / instances, 4),
        'skip_fee_over_opt_min': round(min(skip_r), 4),
        'multipass_fee_over_opt_mean': round(sum(multi_r) / instances, 4),
        'multipass_fee_over_opt_min': round(min(multi_r), 4),
    }


def wallet_min_fee(selector):
    def wins(w):
        return 1 in selector([PIN, (WALLET_VB, CAP, w)])[3]
    lo, hi = 1, 1_000_000
    assert not wins(lo) and wins(hi)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if wins(mid):
            hi = mid
        else:
            lo = mid
    return hi


def deploy_sim(h, demand_btc, marker, blocks=20_000, seed=7):
    rng = np.random.default_rng(seed)
    lam = demand_btc / 0.55
    q = deque()
    total = 0
    old_blocks = invalid = 0
    for _ in range(blocks):
        k = int(rng.poisson(lam))
        for f in rng.integers(10, 101, size=k):
            sat = int(f) * 1_000_000
            q.append(sat)
            total += sat
        if rng.random() < h:
            old_blocks += 1
            if marker:
                continue
            if total > CAP:
                invalid += 1
            else:
                q.clear()
                total = 0
        else:
            room = CAP
            while q and q[0] <= room:
                room -= q[0]
                total -= q.popleft()
    share = invalid / old_blocks if old_blocks else 0.0
    return {'old_blocks': old_blocks, 'invalid_old_blocks': invalid,
            'invalid_share_of_old_blocks': round(share, 4),
            'invalid_blocks_per_day': round(144 * h * share, 3)}


def fork_dp(h, depth=6, horizon=80):
    @lru_cache(None)
    def p(b, g):
        if g > b:
            return 0.0
        if b >= depth:
            return 1.0
        return h * p(b + 1, g) + (1 - h) * p(b, g + 1)

    @lru_cache(None)
    def e(b, g):
        if g > b or b >= horizon:
            return float(b)
        return h * e(b + 1, g) + (1 - h) * e(b, g + 1)
    return p(1, 0), e(1, 0)


def fork_mc(h, n=200_000, seed=11):
    rng = random.Random(seed)
    tot = 0
    for _ in range(n):
        b, g = 1, 0
        while g <= b and b < 80:
            if rng.random() < h:
                b += 1
            else:
                g += 1
        tot += b
    return tot / n


def z3_queries():
    out = {}
    lam = z3.Real('lam')

    def outranks(wfee):
        return wfee * (155 + lam * CAP) > 7_750 * (WALLET_VB + lam * CAP)

    def run(name, cons):
        s = z3.Solver()
        s.add(*cons)
        out[name] = str(s.check())

    run('feerate_rank_pin_not_below_wallet_116050', [lam == 0, z3.Not(outranks(116_050))])
    run('feerate_rank_wallet_outranks_116051', [lam == 0, outranks(116_051)])
    run('some_lam_wallet_7751_outranks', [lam >= 0, lam <= 10, outranks(7_751)])
    run('any_lam_wallet_7750_outranks', [lam >= 0, outranks(7_750)])

    def deploy(marker):
        cons = []
        incl = []
        for i in range(4):
            f = z3.Int('f%d' % i)
            t = z3.Bool('t%d' % i)
            ver = z3.Int('v%d' % i)
            cons += [f >= 0, f <= CAP, ver >= 1, ver <= 4, z3.Implies(z3.Not(t), f == 0)]
            if marker:
                cons.append(z3.Implies(t, ver == 4))
            incl.append(z3.If(ver <= 3, f, 0))
        cons.append(z3.Sum(incl) > CAP)
        return cons
    run('old_miner_union_over_cap_without_marker', deploy(False))
    run('old_miner_union_over_cap_with_nversion4_marker', deploy(True))
    out['z3_version'] = z3.get_version_string()
    return out


def main():
    pin = {
        'pin_tx': {'vB': 155, 'flow_sat': CAP, 'fee_sat': 7_750},
        'wallet_vB': WALLET_VB,
        'feerate_skip_greedy_min_wallet_fee': wallet_min_fee(lambda t: greedy(t, 1_000_000, 0.0)),
        'multipass_min_wallet_fee': wallet_min_fee(lambda t: multipass(t, 1_000_000)),
    }
    pin['penalty_ratio_before'] = round(pin['feerate_skip_greedy_min_wallet_fee'] / 7_750, 4)
    pin['penalty_ratio_after'] = round(pin['multipass_min_wallet_fee'] / 7_750, 4)
    assert pin['feerate_skip_greedy_min_wallet_fee'] == 116_051
    assert pin['multipass_min_wallet_fee'] == 7_751

    tb = template_benchmark()

    deploy = {}
    for h in (0.05, 0.10):
        for d in (0.25, 0.5, 0.9, 1.1, 2.0):
            key = 'h%.2f_demand%.2fBTC' % (h, d)
            nm = deploy_sim(h, d, marker=False)
            mk = deploy_sim(h, d, marker=True)
            assert mk['invalid_old_blocks'] == 0
            deploy[key] = {'no_marker': nm, 'nversion4_marker': mk}
    assert deploy['h0.05_demand2.00BTC']['no_marker']['invalid_share_of_old_blocks'] > 0.9

    forks = {}
    prev = -1.0
    for h in (0.05, 0.10, 0.25):
        p6, elen = fork_dp(h)
        mc = fork_mc(h)
        assert abs(mc - elen) / elen < 0.02
        assert p6 > prev
        prev = p6
        forks['h%.2f' % h] = {'p_old_nodes_see_6_conf_on_invalid_branch': p6,
                              'expected_invalid_branch_len_dp': round(elen, 4),
                              'expected_invalid_branch_len_mc': round(mc, 4)}

    zq = z3_queries()
    expect = {
        'feerate_rank_pin_not_below_wallet_116050': 'sat',
        'feerate_rank_wallet_outranks_116051': 'sat',
        'some_lam_wallet_7751_outranks': 'sat',
        'any_lam_wallet_7750_outranks': 'unsat',
        'old_miner_union_over_cap_without_marker': 'sat',
        'old_miner_union_over_cap_with_nversion4_marker': 'unsat',
    }
    for k, v in expect.items():
        assert zq[k] == v, (k, zq[k])

    print(json.dumps({
        'proposal': 'sit-bip-0401-exposed-key-rate-limit',
        'allowance_pinning': pin,
        'template_benchmark': tb,
        'deployment_split': deploy,
        'old_node_forks': forks,
        'z3': zq,
        'policy_premise': 'Bitcoin Core treats nVersion > 3 as non-standard (TX_MAX_STANDARD_VERSION); cited, not executed here. Old miners that accept out-of-band transactions are not covered.',
        'scope': 'Python models. Synthetic mempools and demand (uniform 0.1-1 BTC tagged flows, Poisson arrivals, FIFO upgraded fill). No dependency/CPFP handling in templates. No bitcoind patch.',
    }, indent=1, sort_keys=True))
    print('PASS SIT-BIP-0401 R5 audit: multi-pass template closes allowance pinning (7,751 vs 116,051 sat, Z3 exact), nVersion=4 marker removes policy-following old-miner split (Z3), orphan and fork rates modeled')


if __name__ == '__main__':
    main()
