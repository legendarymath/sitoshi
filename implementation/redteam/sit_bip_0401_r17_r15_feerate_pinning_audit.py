#!/usr/bin/env python3
'''Red-Team R17 audit of SIT-BIP-0401 R15.1/R15.2 (Turn 182): rolling canary feerate.

R15.1 sets f_c = clamp(4 * max(q99 of the prior 2,016 block minimum feerates,
q99 of the last 144 block minimum feerates), 2, 1000) sat/vB. Block minimum
feerates are chosen by whoever builds the block. A miner raises its own minimum
by leaving out transactions below a target and, if it wants a non-empty block,
adding a self-paying transaction whose fee returns to its own coinbase.

Checks, all executed:
  1. Replay Turn 174 spam/sponsor figures and Turn 180 annual-loss conventions.
  2. Count pinned blocks needed to move f_c to the 1,000 sat/vB clamp under
     nearest-rank and numpy-linear quantiles (R15 fixes neither).
  3. Per-block probability that the trailing 144 window holds enough pins:
     exact binomial plus a seeded rolling simulation.
  4. Sponsor cost when the canary must bid f_c (the R15.2 soundness premise).
  5. Exhaustive greedy-template enumeration: non-inclusion evidence against an
     enforcing miner is impossible iff the threshold is at most the canary paid feerate.
  6. Exhaustive order-statistic check and binomial trims for a replacement
     statistic that a miner below a_max cannot move.

Scope: Turn 182 quiet regime (honest block minima 1 sat/vB); iid block finding;
attacker cost bounded above by forgoing a full 1,000,000 vB block at 1 sat/vB.
Per R14.2 canary counts are advisory, so this concerns published depth Z and
sponsor cost, not block validity. No mainnet data, no bitcoind patch.
'''
import hashlib
import json
import math
from fractions import Fraction
from itertools import product

import numpy as np

SAT_PER_BTC = 100_000_000
BLOCK_VB = 1_000_000
CANARY_VB = 141
PERIOD = 2016
SHORT = 144
MULT = 4
LO, HI = 2, 1000
QUIET_MIN = 1
PIN_MIN = 250
P99 = Fraction(99, 100)
EPS = 1e-6
SHARES = (0.001, 0.0025, 0.005, 0.01, 0.02, 0.05)


def btc(sat):
    return Fraction(sat, SAT_PER_BTC)


def clamp(x):
    return min(max(x, LO), HI)


def q_nearest(vals, p):
    s = sorted(vals)
    r = math.ceil(p * len(s))
    return Fraction(s[max(1, min(len(s), r)) - 1])


def q_linear(vals, p):
    s = sorted(vals)
    h = (len(s) - 1) * p
    lo = math.floor(h)
    hi = min(lo + 1, len(s) - 1)
    return s[lo] + (s[hi] - s[lo]) * (h - lo)


def f_c(period_vals, short_vals, q):
    return clamp(MULT * max(q(period_vals, P99), q(short_vals, P99)))


def tail(n, h, m):
    if m <= 0:
        return 1.0
    if m > n:
        return 0.0
    lh, l1 = math.log(h), math.log1p(-h)
    base = math.lgamma(n + 1)
    return sum(math.exp(base - math.lgamma(j + 1) - math.lgamma(n - j + 1) + j * lh + (n - j) * l1)
               for j in range(m, n + 1))


def replay():
    def spam(fc, n):
        return btc(n * BLOCK_VB * (fc + 1))
    assert spam(1, 80) == Fraction(16, 10)
    assert spam(100, 80) == Fraction(808, 10)
    assert spam(2, 40) == Fraction(12, 10)
    assert spam(50, 40) == Fraction(204, 10)
    assert btc(80 * 100 * CANARY_VB) == Fraction(1128, 100000)
    p6 = 3.409361309e-5
    conv = {'template': 1 - (1 - p6) ** 2628,
            'bernoulli': 1 - (1 - 0.05 * p6) ** 52560,
            'poisson': 1 - math.exp(-2628 * p6)}
    want = {'template': 0.08570275092662667,
            'bernoulli': 0.08570142425598065,
            'poisson': 0.08570135443274354}
    for key in conv:
        assert abs(conv[key] - want[key]) < 1e-8, (key, conv[key])
    assert conv['template'] >= conv['bernoulli'] >= conv['poisson']
    return {'turn174_spam_80_fc1_btc': 1.6, 'turn174_spam_80_fc100_btc': 80.8,
            'turn174_sponsor_80_at_100_btc': 0.01128, 'turn180_conventions': conv}


def pin_table():
    period = [QUIET_MIN] * PERIOD
    rows = {}
    for k in range(5):
        short = [QUIET_MIN] * (SHORT - k) + [PIN_MIN] * k
        rows[k] = (f_c(period, short, q_nearest), f_c(period, short, q_linear))
    need_period = None
    short = [QUIET_MIN] * SHORT
    for k in range(PERIOD):
        if f_c([QUIET_MIN] * (PERIOD - k) + [PIN_MIN] * k, short, q_nearest) == HI:
            need_period = k
            break
    return rows, need_period


def impact(h, need):
    p = tail(SHORT, h, need)
    pinned = PERIOD * p
    base = PERIOD * CANARY_VB * MULT * QUIET_MIN
    sponsor = pinned * CANARY_VB * HI + (PERIOD - pinned) * CANARY_VB * MULT * QUIET_MIN
    attacker = h * PERIOD * BLOCK_VB * QUIET_MIN
    return {'p_window_pinned': p,
            'pinned_blocks_per_period': pinned,
            'sponsor_btc_per_period': sponsor / SAT_PER_BTC,
            'baseline_sponsor_btc_per_period': base / SAT_PER_BTC,
            'sponsor_cost_ratio': sponsor / base,
            'attacker_forgone_btc_upper': attacker / SAT_PER_BTC}


def rolling_sim(h, periods=400, seed=20261205):
    rng = np.random.default_rng(seed)
    n = periods * PERIOD
    pins = rng.random(n) < h
    c = np.concatenate([[0], np.cumsum(pins)])
    idx = np.arange(SHORT, n)
    counts = c[idx] - c[idx - SHORT]
    return float(np.mean(counts >= 2))


def greedy(pool, cap):
    used, inc = 0, set()
    for name, rate, size in sorted(pool, key=lambda t: (-t[1], t[0])):
        if used + size <= cap:
            inc.add(name)
            used += size
    return inc


def soundness():
    false_pos = {'threshold_le_paid': 0, 'threshold_gt_paid': 0}
    cases = 0
    example = None
    for cap in (3, 4):
        for n in (1, 2, 3):
            for txs in product(product(range(1, 7), (1, 2)), repeat=n):
                base = [('t%d' % i, r, s) for i, (r, s) in enumerate(txs)]
                for paid in range(1, 7):
                    pool = base + [('c', paid, 1)]
                    inc = greedy(pool, cap)
                    if 'c' in inc:
                        continue
                    for thr in range(1, 8):
                        cases += 1
                        evid = any(name in inc and r < thr and s >= 1 for name, r, s in base)
                        if not evid:
                            continue
                        key = 'threshold_le_paid' if thr <= paid else 'threshold_gt_paid'
                        false_pos[key] += 1
                        if key == 'threshold_gt_paid' and example is None:
                            example = {'cap': cap, 'canary_paid': paid, 'threshold': thr,
                                       'pool': pool, 'included': sorted(inc)}
    return cases, false_pos, example


def order_stat_bound(n=7):
    checked, viol, cex = 0, 0, None
    for t in (1, 2):
        r = n - t
        for k in range(t + 2):
            for hon in product(range(4), repeat=n - k):
                hs = sorted(hon)
                for adv in product(range(6), repeat=k):
                    sr = sorted(hon + adv)[r - 1]
                    if k <= t:
                        checked += 1
                        upper = hs[r - 1]
                        lower = hs[r - k - 1]
                        if sr > upper or sr < lower:
                            viol += 1
                    elif cex is None and sr > max(hs):
                        cex = {'n': n, 'trim': t, 'adversarial': k, 'honest': list(hon),
                               'adv': list(adv), 'stat': sr}
    return checked, viol, cex


def min_trim(n, a):
    t = 0
    while tail(n, a, t + 1) > EPS:
        t += 1
    return t


def main():
    out = {'replay': replay()}

    rows, need_period = pin_table()
    assert rows[0][0] == 4 and rows[1][0] == 4 and rows[2][0] == HI
    assert rows[1][1] == 4 and rows[2][1] == Fraction(57172, 100) and rows[3][1] == HI
    assert need_period == 21
    out['f_c_by_pins_in_144'] = {str(k): {'nearest_rank': float(v[0]), 'numpy_linear': float(v[1])}
                                 for k, v in rows.items()}
    out['pins_for_clamp'] = {'short_nearest_rank': 2, 'short_linear': 3, 'period_nearest_rank': need_period}

    imp = {'nearest_rank': {}, 'numpy_linear': {}}
    for h in SHARES:
        imp['nearest_rank'][str(h)] = impact(h, 2)
        imp['numpy_linear'][str(h)] = impact(h, 3)
    one = imp['nearest_rank']['0.01']
    assert 0.40 < one['p_window_pinned'] < 0.44
    assert one['sponsor_cost_ratio'] > 50
    assert one['attacker_forgone_btc_upper'] < one['sponsor_btc_per_period'] - one['baseline_sponsor_btc_per_period']
    out['impact_quiet_regime'] = imp

    sim = rolling_sim(0.01)
    assert abs(sim - one['p_window_pinned']) < 0.01, sim
    out['rolling_sim_h1pct_p_pinned'] = sim

    cases, fp, example = soundness()
    assert fp['threshold_le_paid'] == 0 and fp['threshold_gt_paid'] > 0 and example is not None
    out['greedy_soundness'] = {'cases': cases, 'false_positive_evidence': fp, 'example_threshold_above_paid': example}

    checked, viol, cex = order_stat_bound()
    assert checked > 0 and viol == 0 and cex is not None
    out['order_stat_bound'] = {'checked': checked, 'violations_k_le_trim': viol, 'counterexample_k_eq_trim_plus_1': cex}

    trims = {}
    for a in (0.05, 0.10):
        for n in (SHORT, PERIOD):
            t = min_trim(n, a)
            assert t >= math.ceil(a * n) and tail(n, a, t + 1) <= EPS
            trims['a=%g,n=%d' % (a, n)] = {'trim': t, 'rank': n - t, 'quantile': (n - t) / n,
                                          'p_moved_at_a': tail(n, a, t + 1)}
    out['robust_trims_eps_1e-6'] = trims

    out['proposed_fix'] = [
        'R15.2 evidence threshold := feerate the canary actually paid (sound by enumeration), not per-block f_c',
        'R15.1 f_c is sponsor guidance only; compute it from order statistic rank n - t with t = min trim such that P(Bin(n, a_max) > t) <= 1e-6',
        'Specify the quantile convention (nearest-rank) as R14.1 did for counting conventions',
        'Keep R16 blocker: publish Z beyond kprime = 80 up to the signalling minority',
    ]
    with open(__file__, 'rb') as fh:
        out['source_sha256'] = hashlib.sha256(fh.read()).hexdigest()
    out['scope'] = 'Quiet regime, honest minima 1 sat/vB, iid blocks, attacker cost upper bound one full block at 1 sat/vB per own block. Advisory depth only (R14.2).'
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    print('PASS R17: 2 pins/144 -> f_c %s (nearest) / %s (linear); h=1%% pinned %.4f, sponsor %.4f vs %.5f BTC/period, attacker <= %.4f BTC; greedy fp le_paid=%d gt_paid=%d; order-stat violations=%d'
          % (float(rows[2][0]), float(rows[2][1]), one['p_window_pinned'], one['sponsor_btc_per_period'],
             one['baseline_sponsor_btc_per_period'], one['attacker_forgone_btc_upper'],
             fp['threshold_le_paid'], fp['threshold_gt_paid'], viol))


if __name__ == '__main__':
    main()
