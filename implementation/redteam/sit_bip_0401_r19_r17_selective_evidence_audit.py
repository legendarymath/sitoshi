#!/usr/bin/env python3
'''Red-Team R19 audit of SIT-BIP-0401 R17.3 (Turn 196).

R17.3 drops canary omissions that carry no R17.1 evidence and rescales the
remaining count to 2,016 blocks. A non-validating miner controls whether its
own blocks carry evidence: it only has to leave out transactions that pay less
per vbyte than the canary and are at least as large. Its blocks then leave both
the numerator and the denominator, and the estimated share falls to the honest
noise rate. This script measures the resulting advisory depth and expected
annual loss, and tests a counter-rule: count every omission (no exemption a
miner can trigger) and keep honest omissions rare by having the sponsor pay M
times the R17.2 guidance.

Scope: binomial 2,016-block window, independent blocks, Nakamoto catch-up,
annual count 2,628, depth rule Z(k) = least Z with annual loss at
CP_upper(k; 2016, 1e-3) + 5% <= 1e-3, cap 144 (beyond cap = full validation).
Honest stale-template omission rate 0.5%. Advisory depth only (R14.2).
'''
import hashlib
import json
import math
from pathlib import Path

import numpy as np
from numpy.lib.stride_tricks import sliding_window_view

N = 2016
ALPHA = 1e-3
FLOOR = 0.05
ANNUAL = 2628
TARGET = 1e-3
ZCAP = 144
KMAX = 800
NOISE = 0.005
CANARY_VB = 141
QUIET_PAID = 4
BLOCK_VB = 1_000_000
GUIDE_RANK = 110
WIN = 144
R16_Z0 = 8
R16_Z80 = 13
R16_KCAP = 588


def attack_p(q, z):
    if q <= 0.0:
        return 0.0
    p = 1.0 - q
    if q >= p:
        return 1.0
    r = q / p
    lam = z * r
    terms = [math.exp(-lam)]
    for k in range(1, z + 400):
        terms.append(terms[-1] * lam / k)
    tail = math.fsum(terms[z + 1:])
    head = math.fsum(terms[k] * r ** (z - k) for k in range(z + 1))
    return min(1.0, tail + head)


def annual(pr):
    if pr >= 1.0:
        return 1.0
    return -math.expm1(ANNUAL * math.log1p(-pr))


J = np.arange(N + 1)
LOGC = np.array([math.lgamma(N + 1) - math.lgamma(j + 1) - math.lgamma(N - j + 1) for j in range(N + 1)])


def binom_pmf(n, p):
    j = np.arange(n + 1)
    logc = np.array([math.lgamma(n + 1) - math.lgamma(i + 1) - math.lgamma(n - i + 1) for i in range(n + 1)])
    if p <= 0.0:
        out = np.zeros(n + 1)
        out[0] = 1.0
        return out
    return np.exp(logc + j * math.log(p) + (n - j) * math.log1p(-p))


def cp_upper(ks):
    ks = np.asarray(ks, dtype=np.int64)
    lo = ks / N
    hi = np.ones(len(ks))
    top = int(ks.max()) + 1
    jj = J[:top]
    lc = LOGC[:top]
    mask = jj[None, :] <= ks[:, None]
    for _ in range(64):
        mid = (lo + hi) / 2.0
        lp = lc[None, :] + jj[None, :] * np.log(mid)[:, None] + (N - jj)[None, :] * np.log1p(-mid)[:, None]
        cdf = np.where(mask, np.exp(lp), 0.0).sum(axis=1)
        big = cdf > ALPHA
        lo = np.where(big, mid, lo)
        hi = np.where(big, hi, mid)
    return hi


def depth_table():
    qs = cp_upper(np.arange(KMAX + 1)) + FLOOR
    table = []
    z = 0
    for q in qs:
        while z <= ZCAP and annual(attack_p(float(q), z)) > TARGET:
            z += 1
        table.append(z if z <= ZCAP else None)
    return table, qs


def zlookup(table, k):
    if k > KMAX:
        return None
    return table[k]


LOSS_CACHE = {}


def loss_vec(q):
    key = round(q, 6)
    if key not in LOSS_CACHE:
        LOSS_CACHE[key] = [annual(attack_p(q, z)) for z in range(ZCAP + 1)]
    return LOSS_CACHE[key]


def composed(table, h, conv, rule):
    q = h + FLOOR if conv == 'floor' else h
    lz = loss_vec(q)
    if rule == 'count_all':
        pmf = binom_pmf(N, h + (1.0 - h) * NOISE)
        keff = list(range(N + 1))
    else:
        n_ev = N - int(round(h * N))
        pmf = binom_pmf(n_ev, NOISE)
        keff = [int(round(k * N / n_ev)) for k in range(n_ev + 1)]
    loss = 0.0
    for k, w in enumerate(pmf):
        z = zlookup(table, keff[k])
        if z is not None:
            loss += float(w) * lz[z]
    cdf = np.cumsum(pmf)
    kmed = min(int(np.searchsorted(cdf, 0.5)), len(keff) - 1)
    return loss, zlookup(table, keff[kmed])


def regime_minima(name, length, rng):
    i = np.arange(length)
    if name == 'quiet':
        m = np.exp(0.3 * rng.standard_normal(length))
    elif name == 'stationary_sigma1':
        m = 5.0 * np.exp(rng.standard_normal(length))
    elif name == 'ramp_10x_per_period':
        m = 5.0 * np.exp(math.log(10.0) * (i % N) / N + 0.5 * rng.standard_normal(length))
    else:
        m = 5.0 * np.exp(0.5 * rng.standard_normal(length))
        for start in range(WIN, length - N + 1, N):
            off = start + int(rng.integers(0, N - WIN))
            m[off: off + WIN] *= 20.0
    return np.maximum(1.0, m)


def simulate(table, rng, periods=40):
    grid = [1.0, 1.5, 2.0, 3.0, 5.0, 10.0]
    out = {}
    for name in ('quiet', 'stationary_sigma1', 'ramp_10x_per_period', 'spike_20x_144'):
        length = WIN + N * periods
        m = regime_minima(name, length, rng)
        win = sliding_window_view(m, WIN)[: length - WIN]
        guide = np.partition(win, GUIDE_RANK - 1, axis=1)[:, GUIDE_RANK - 1]
        blocks = m[WIN:]
        rows = {}
        for mult in grid:
            paid = mult * guide
            omit = blocks > paid
            kper = omit.reshape(periods, N).sum(axis=1) + rng.binomial(N, NOISE, periods)
            zn = np.array([ZCAP + 1 if zlookup(table, int(k)) is None else zlookup(table, int(k)) for k in kper])
            cost = (paid * CANARY_VB * (~omit)).reshape(periods, N).sum(axis=1) / 1e8
            rows[str(mult)] = {
                'mean_k': float(kper.mean()),
                'p99_k': float(np.percentile(kper, 99)),
                'median_z': float(np.median(zn)),
                'p99_z': float(np.percentile(zn, 99)),
                'sponsor_btc_per_period': round(float(cost.mean()), 6),
            }
        out[name] = rows
    return out, grid


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL ' + msg)


def main():
    table, qs = depth_table()
    kcap = max(k for k in range(KMAX + 1) if table[k] is not None)
    hs = [round(0.01 * i, 2) for i in range(41)]
    curves = {}
    for conv in ('floor', 'bare'):
        rows = []
        for h in hs:
            raw_l, raw_z = composed(table, h, conv, 'count_all')
            r17_l, r17_z = composed(table, h, conv, 'r17_drop')
            rows.append({'h': h, 'count_all_loss': raw_l, 'count_all_median_z': raw_z,
                         'r17_loss': r17_l, 'r17_median_z': r17_z})
        curves[conv] = rows

    def first_break(conv):
        for row in curves[conv]:
            if row['r17_loss'] > TARGET:
                return row['h']
        return None

    raw_sup = max(r['count_all_loss'] for r in curves['floor'])
    raw_sup_bare = max(r['count_all_loss'] for r in curves['bare'])
    at10 = curves['floor'][10]
    at10b = curves['bare'][10]
    require(abs(at10['h'] - 0.10) < 1e-9, 'grid index')

    rng = np.random.default_rng(20261205)
    sim, grid = simulate(table, rng)
    z0 = table[0]
    m_rec = None
    for mult in grid:
        if all(sim[r][str(mult)]['p99_z'] <= z0 + 2 for r in ('quiet', 'stationary_sigma1', 'ramp_10x_per_period')):
            m_rec = mult
            break

    hide_sat = QUIET_PAID * BLOCK_VB
    report = {
        'depth_table': {
            'Z0': table[0], 'Z10': table[10], 'Z20': table[20], 'Z80': table[80], 'Z200': table[200],
            'kcap': kcap, 'r16_Z0_match': table[0] == R16_Z0, 'r16_Z80_match': table[80] == R16_Z80,
            'r16_kcap_match': kcap == R16_KCAP, 'q_at_0': float(qs[0]), 'q_at_80': float(qs[80]),
        },
        'selective_evidence_attack': {
            'h10_floor': at10, 'h10_bare': at10b,
            'r17_break_h_floor': first_break('floor'), 'r17_break_h_bare': first_break('bare'),
            'count_all_sup_loss_floor': raw_sup, 'count_all_sup_loss_bare': raw_sup_bare,
            'hiding_cost_bound_btc_per_block': hide_sat / 1e8,
            'hiding_cost_bound_btc_per_period_h10': hide_sat * round(0.10 * N) / 1e8,
            'curves': curves,
        },
        'counter_rule_honest_sim': {'guide_rank': GUIDE_RANK, 'window': WIN, 'grid': grid,
                                    'recommended_M': m_rec, 'regimes': sim},
        'scope': 'Binomial 2016 window, iid blocks, Nakamoto catch-up, 5% SPV floor, annual count 2628, '
                 'honest omission noise 0.5%, hiding miner makes all its blocks evidence-free (R17.1), '
                 'R17.3 drops them and rescales; counter-rule counts every omission. Hiding cost is an upper '
                 'bound (every vbyte of a 1 MvB block priced just below a 4 sat/vB canary). Advisory depth only.',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))

    require(table[0] == R16_Z0, 'Z(0) != 8')
    require(table[KMAX] is None, 'table not capped by k=800')
    require(at10['r17_loss'] > TARGET, 'R17.3 attack below target at h=10%')
    require(at10['r17_loss'] > at10['count_all_loss'], 'R17.3 not worse than count-all')
    require(raw_sup <= TARGET, 'count-all composed loss exceeds target')
    zr = at10['r17_median_z'] if at10['r17_median_z'] is not None else ZCAP + 1
    zc = at10['count_all_median_z'] if at10['count_all_median_z'] is not None else ZCAP + 1
    require(zr < zc, 'R17.3 median depth not lower than count-all')

    print('PASS R19: Z(0)={} Z(80)={} kcap={}; h=10% median Z count_all/R17 = {}/{}; '
          'R17 loss h=10% floor/bare = {:.3e}/{:.3e} vs 1e-3; R17 break h floor/bare = {}/{}; '
          'count_all sup floor/bare = {:.3e}/{:.3e}; hiding <= {} BTC/block; M_rec={}'.format(
              table[0], table[80], kcap, at10['count_all_median_z'], at10['r17_median_z'],
              at10['r17_loss'], at10b['r17_loss'], first_break('floor'), first_break('bare'),
              raw_sup, raw_sup_bare, hide_sat / 1e8, m_rec))


if __name__ == '__main__':
    main()
