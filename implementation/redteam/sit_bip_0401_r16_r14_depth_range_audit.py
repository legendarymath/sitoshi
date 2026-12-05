#!/usr/bin/env python3
# Red-Team R16: audit of SIT-BIP-0401 R14 (Turn 176).
# 1. Exact replay of the three annual-loss conventions (Turns 156/171/174/176)
#    and an exact-fraction check of the Bernoulli inequality behind R14.1.
# 2. Does R14's published depth table Z(k') cover the canary counts that
#    griefers and ordinary noise (honest empty / congested blocks) produce?
# 3. Turn 174 congestion blocker: R14.4 keeps the R13 inclusion rule, so the
#    spam-cost and dynamic-f_c comparison is re-stated here.
# Scope: binomial window model over 2,016 blocks, R13/R14 table used as a
# monotone step lower bound. No new race model; loss beyond k'=80 is unknown.
import json
import math
from fractions import Fraction

N_WIN = 2016
ALPHA = 0.025
BLOCKS_PER_YEAR = 52560
TEMPLATES = 2628
S_FLOOR = 0.05
P6 = 3.409361309e-5
P6_EXACT = Fraction(3409361309, 10 ** 14)
R13_Z = {0: 7, 5: 8, 10: 9, 20: 9, 40: 11, 80: 13}
TABLE_MAX_K = max(R13_Z)
CANARY_VB = 141
BLOCK_VB = 1000000
SAT = 100000000


def rel(a, b):
    return abs(a - b) / abs(b)


def z_lower(k):
    best = None
    for key in sorted(R13_Z):
        if key <= k:
            best = R13_Z[key]
    return best


def log_pmf(k, n, p):
    if p <= 0.0:
        return 0.0 if k == 0 else -math.inf
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)
            + k * math.log(p) + (n - k) * math.log1p(-p))


def pmf(n, p):
    return [math.exp(log_pmf(k, n, p)) for k in range(n + 1)]


def cdf(k, n, p):
    return sum(math.exp(log_pmf(i, n, p)) for i in range(k + 1))


def cp_upper(k, n=N_WIN, alpha=ALPHA):
    if k >= n:
        return 1.0
    lo, hi = k / n, 1.0
    for _ in range(100):
        mid = (lo + hi) / 2
        if cdf(k, n, mid) > alpha:
            lo = mid
        else:
            hi = mid
    return hi


def replay():
    poisson = -math.expm1(-TEMPLATES * P6)
    bern = -math.expm1(BLOCKS_PER_YEAR * math.log1p(-S_FLOOR * P6))
    template = -math.expm1(TEMPLATES * math.log1p(-P6))
    assert rel(poisson, 0.0857013544) < 1e-7, poisson
    assert rel(bern, 0.0857014242) < 1e-7, bern
    assert rel(template, 0.0857027509) < 1e-7, template
    assert template >= bern >= poisson
    # Exact Bernoulli inequality: (1 - P/20)^20 >= 1 - P, so one template
    # attempt at P6 is never safer than 20 per-block attempts at P6/20.
    lhs = (1 - P6_EXACT / 20) ** 20
    assert lhs >= 1 - P6_EXACT
    p0 = (1 - 0.005) ** N_WIN
    assert abs(p0 - 4.09e-5) < 1e-7, p0
    cost = lambda fc, blocks: blocks * (fc + 1) * BLOCK_VB / SAT
    assert abs(cost(1, 80) - 1.6) < 1e-12
    assert abs(cost(100, 80) - 80.8) < 1e-9
    return {'poisson': poisson, 'bernoulli': bern, 'template': template,
            'p_kprime0_empty_0p5pct': p0}


def window_stats(rate):
    probs = pmf(N_WIN, rate)
    total = sum(probs)
    cum = 0.0
    median_k = None
    for k, pr in enumerate(probs):
        cum += pr
        if cum >= 0.5 * total:
            median_k = k
            break
    beyond = sum(probs[TABLE_MAX_K + 1:]) / total
    ge = {}
    for z in (9, 11, 13):
        ge[str(z)] = sum(pr for k, pr in enumerate(probs) if z_lower(k) >= z) / total
    return {'median_k': median_k,
            'median_Z_lower': z_lower(median_k),
            'median_Z_published': median_k <= TABLE_MAX_K,
            'p_beyond_table': beyond,
            'p_Z_ge': ge}


def main():
    rep = replay()
    griefers = [0.0, 0.001, 0.005, 0.01, 0.02, 0.04, 0.05, 0.10]
    noises = [0.0, 0.005, 0.01, 0.02]
    grid = {}
    for noise in noises:
        row = {}
        prev = -1.0
        for m in griefers:
            st = window_stats(min(1.0, m + noise))
            assert st['p_beyond_table'] >= prev - 1e-12
            prev = st['p_beyond_table']
            row['%.3f' % m] = st
        grid['%.3f' % noise] = row

    g01 = grid['0.000']['0.001']
    g05 = grid['0.000']['0.005']
    assert g01['median_Z_lower'] == 7, g01
    assert g05['median_Z_lower'] == 9, g05
    p5 = grid['0.000']['0.050']['p_beyond_table']
    assert p5 > 0.9, p5
    p45 = grid['0.005']['0.040']['p_beyond_table']
    assert p45 > 0.75, p45

    keys = [0, 5, 10, 20, 40, 80, 101, 202]
    hu = {str(k): cp_upper(k) for k in keys}
    assert rel(hu['0'], 1 - ALPHA ** (1.0 / N_WIN)) < 1e-9
    assert hu['101'] > 0.05 and hu['202'] > 0.10

    minority = {}
    for thr in (0.95, 0.90):
        share = round(1 - thr, 2)
        k_med = window_stats(share)['median_k']
        h = cp_upper(k_med)
        minority['%.2f' % thr] = {'griefer_share': share, 'median_kprime': k_med,
                                  'h_U': h, 'extension_share_h_U_plus_s': h + S_FLOOR,
                                  'published_Z_exists': k_med <= TABLE_MAX_K}
        assert k_med > TABLE_MAX_K

    fc_table = {}
    for fc in (1, 10, 100):
        spam = (fc + 1) * BLOCK_VB / SAT
        sponsor = fc * CANARY_VB / SAT
        fc_table[str(fc)] = {'spam_btc_per_congested_block': spam,
                             'sponsor_btc_per_canary_inclusion': sponsor,
                             'griefer_miner_revenue_sat_per_inclusion': fc * CANARY_VB,
                             'spam_over_sponsor_ratio': spam / sponsor}

    out = {
        'replay': rep,
        'table_max_kprime': TABLE_MAX_K,
        'cp97_5_upper_by_kprime': hu,
        'grid_by_noise_then_griefer': grid,
        'signalling_minority_coverage': minority,
        'dynamic_fc_costs': fc_table,
        'blockers': [
            'B1 R14.4 keeps the R13 inclusion rule; Turn 174 congestion blocker open (no f_c rule)',
            'B2 Z published only for kprime<=80; publish Z(kprime) through the signalling-minority count and prove it finite',
            'B3 publish Z at the measured honest empty-block rate'],
        'scope': 'Binomial window, independent blocks, R13/R14 Z table as monotone step lower bound. No race-model extrapolation beyond kprime=80.'
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS R16: conventions replayed (template>=bernoulli>=poisson); median Z at 0.1%%/0.5%% griefer = %d/%d; P(kprime>80) at 5%% griefer = %.3f, at 4%%+0.5%% noise = %.3f; h_U(101)=%.4f h_U(202)=%.4f' % (
        g01['median_Z_lower'], g05['median_Z_lower'], p5, p45, hu['101'], hu['202']))


if __name__ == '__main__':
    main()
