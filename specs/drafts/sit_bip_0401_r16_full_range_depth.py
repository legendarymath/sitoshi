#!/usr/bin/env python3
'''SIT-BIP-0401 R16: publish the Hourglass confirmation depth Z for every canary count kprime.

Closes Red-Team R16 (Turn 180): R14 published Z only up to kprime=80, so a 5% griefer left
wallets without a published depth in ~98% of windows (a hidden veto).

R16.1 Z_pub(kprime) = running max of (R13 ceiling step for kprime <= 80, envelope E(kprime)).
      R13 values are never lowered; cells raised by the envelope are reported.
R16.2 E(kprime) = least Z with annual loss <= 1e-3 under Nakamoto catch-up with attacker share
      q = h_U(kprime) + s, h_U = one-sided Clopper-Pearson upper bound (alpha 1e-3) on the
      canary-omitting share over n = 2016 blocks, s = 5% published SPV floor, and a conservative
      origin count of 52,560*q invalid blocks per year.
R16.3 Z_pub is capped at 144 blocks (one day). For kprime > k_cap wallets report FULL_VALIDATION.
      This never blocks activation; version-bits signalling alone gates it.
R16.4 Canary inclusion evidence follows R15 (rolling canary feerate), closing Turn 174.

Scope: binomial window, independent blocks, Nakamoto race without propagation delay,
constant hashrate; s and alpha are published assumptions. No bitcoind patch.
'''
import hashlib
import json
import subprocess
import sys
from math import exp, expm1, lgamma, log, log1p, sqrt
from pathlib import Path

HERE = Path(__file__).resolve()
N = 2016
BLOCKS_PER_YEAR = 52560
S_FLOOR = 0.05
TARGET = 1e-3
ZCAP = 144
ALPHA = 1e-3
R13_POINTS = {0: 7, 5: 8, 10: 9, 20: 9, 40: 11, 80: 13}


def r13_ceiling(k):
    for pt in sorted(R13_POINTS):
        if k <= pt:
            return R13_POINTS[pt]
    return 0


def betacf(a, b, x):
    tiny = 1e-300
    qab, qap, qam = a + b, a + 1.0, a - 1.0
    c = 1.0
    d = 1.0 - qab * x / qap
    d = 1.0 / (d if abs(d) > tiny else tiny)
    h = d
    for m in range(1, 20000):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1.0 + aa * d
        d = 1.0 / (d if abs(d) > tiny else tiny)
        c = 1.0 + aa / c
        c = c if abs(c) > tiny else tiny
        h *= d * c
        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1.0 + aa * d
        d = 1.0 / (d if abs(d) > tiny else tiny)
        c = 1.0 + aa / c
        c = c if abs(c) > tiny else tiny
        delta = d * c
        h *= delta
        if abs(delta - 1.0) < 1e-14:
            return h
    raise RuntimeError('betacf did not converge')


def betai(a, b, x):
    if x <= 0.0:
        return 0.0
    if x >= 1.0:
        return 1.0
    lbt = lgamma(a + b) - lgamma(a) - lgamma(b) + a * log(x) + b * log1p(-x)
    if x < (a + 1.0) / (a + b + 2.0):
        return exp(lbt) * betacf(a, b, x) / a
    return 1.0 - exp(lbt) * betacf(b, a, 1.0 - x) / b


def cp_upper(k, n, alpha):
    if k >= n:
        return 1.0
    lo, hi = k / n, 1.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if betai(k + 1.0, float(n - k), mid) < 1.0 - alpha:
            lo = mid
        else:
            hi = mid
    return hi


def nakamoto(q, z):
    if q <= 0.0:
        return 0.0
    if q >= 0.5:
        return 1.0
    r = q / (1.0 - q)
    lam = z * r
    logr, loglam = log(r), log(lam)
    total = 0.0
    for k in range(z + 1):
        total += exp(-lam + k * loglam - lgamma(k + 1) + (z - k) * logr)
    for k in range(z + 1, z + 1 + int(30 * sqrt(lam + 1.0)) + 200):
        total += exp(-lam + k * loglam - lgamma(k + 1))
    return min(1.0, total)


def annual_loss(q, z):
    p = nakamoto(q, z)
    if p >= 1.0:
        return 1.0
    return -expm1(BLOCKS_PER_YEAR * q * log1p(-p))


def envelope_depth(q):
    if annual_loss(q, ZCAP) > TARGET:
        return None
    lo, hi = 1, ZCAP
    while lo < hi:
        mid = (lo + hi) // 2
        if annual_loss(q, mid) <= TARGET:
            hi = mid
        else:
            lo = mid + 1
    return lo


def binom_pmfs(n, p):
    if p <= 0.0:
        return [1.0] + [0.0] * n
    if p >= 1.0:
        return [0.0] * n + [1.0]
    lp, lq, c = log(p), log1p(-p), lgamma(n + 1)
    return [exp(c - lgamma(k + 1) - lgamma(n - k + 1) + k * lp + (n - k) * lq) for k in range(n + 1)]


def quantile(pmf, level):
    acc = 0.0
    for k, v in enumerate(pmf):
        acc += v
        if acc >= level:
            return k
    return len(pmf) - 1


def tail_gt(pmf, k):
    return sum(pmf[k + 1:])


def replay_conventions():
    p6 = 3.409361309e-5
    out = {
        'template': -expm1(2628 * log1p(-p6)),
        'bernoulli': -expm1(52560 * log1p(-0.05 * p6)),
        'poisson': -expm1(-2628 * p6),
    }
    expect = {'template': 0.0857027509, 'bernoulli': 0.0857014242, 'poisson': 0.0857013544}
    for key, val in expect.items():
        assert abs(out[key] - val) < 1e-9, (key, out[key])
    assert out['template'] >= out['bernoulli'] >= out['poisson']
    return out


def replay_r14():
    path = HERE.parent / 'sit_bip_0401_r14_convention_invariant_depth.py'
    res = subprocess.run([sys.executable, str(path)], capture_output=True, text=True,
                         timeout=900, cwd=str(HERE.parents[2]))
    lines = [ln for ln in res.stdout.splitlines() if ln.startswith('PASS')]
    assert res.returncode == 0 and lines, res.stderr[-2000:]
    return lines[-1][:240]


def self_tests():
    whitepaper = [(0.1, 5, 0.0009137), (0.1, 10, 0.0000012), (0.3, 5, 0.1773523), (0.3, 10, 0.0416605)]
    for q, z, v in whitepaper:
        got = nakamoto(q, z)
        assert abs(got - v) <= 5.1e-8, (q, z, got)
    closed = -expm1(log(ALPHA) / N)
    assert abs(cp_upper(0, N, ALPHA) - closed) < 1e-10
    pu = cp_upper(101, N, ALPHA)
    cdf = sum(binom_pmfs(N, pu)[:102])
    assert abs(cdf - ALPHA) < 1e-9, cdf
    return {'nakamoto_whitepaper_points': len(whitepaper), 'cp_k0_closed_form': closed, 'cp_k101_cdf': cdf}


def build_table():
    zpub, hu, env_at = {}, {}, {}
    running, k_cap = 0, None
    for k in range(N + 1):
        u = cp_upper(k, N, ALPHA)
        e = envelope_depth(u + S_FLOOR)
        if e is None:
            k_cap = k - 1
            break
        z = max(running, r13_ceiling(k), e)
        if z > ZCAP:
            k_cap = k - 1
            break
        running = z
        zpub[k], hu[k], env_at[k] = z, u, e
    if k_cap is None:
        k_cap = N
    return zpub, hu, env_at, k_cap


def main():
    conv = replay_conventions()
    tests = self_tests()
    r14 = replay_r14()
    zpub, hu, env_at, k_cap = build_table()
    assert k_cap > 80, k_cap
    assert sorted(zpub) == list(range(k_cap + 1))
    assert all(zpub[a] <= zpub[a + 1] for a in range(k_cap))
    assert all(zpub[k] >= r13_ceiling(k) for k in range(81))
    r13_cmp = {str(k): {'r13': R13_POINTS[k], 'envelope': env_at[k], 'published': zpub[k]} for k in R13_POINTS}
    raised = sum(1 for k in range(81) if zpub[k] > r13_ceiling(k))

    rt = {'p_gt80_g5': tail_gt(binom_pmfs(N, 0.05), 80), 'p_gt80_g4_e05': tail_gt(binom_pmfs(N, 0.045), 80)}
    assert abs(rt['p_gt80_g5'] - 0.983) < 0.005, rt
    assert abs(rt['p_gt80_g4_e05'] - 0.865) < 0.005, rt
    hu025 = {str(k): cp_upper(k, N, 0.025) for k in (101, 202)}

    grid = {}
    for e in (0.0, 0.005):
        for g in (0.0, 0.001, 0.005, 0.01, 0.05, 0.1):
            pmf = binom_pmfs(N, g + e)
            m, q95 = quantile(pmf, 0.5), quantile(pmf, 0.95)
            grid['g=%s,e=%s' % (g, e)] = {
                'median_kprime': m, 'median_Z': zpub.get(m),
                'p95_kprime': q95, 'p95_Z': zpub.get(q95),
                'p_unpublished': tail_gt(pmf, k_cap),
            }
    assert grid['g=0.05,e=0.005']['p_unpublished'] < 1e-6
    assert grid['g=0.1,e=0.005']['p_unpublished'] < 1e-6

    gcap = {}
    for e in (0.0, 0.005):
        found = None
        for i in range(1000):
            g = i * 0.0005
            if quantile(binom_pmfs(N, g + e), 0.5) > k_cap:
                found = round(g, 4)
                break
        gcap[str(e)] = found
    assert gcap['0.005'] is not None and gcap['0.005'] > 0.10, gcap

    steps = {}
    prev = None
    for k in range(k_cap + 1):
        if zpub[k] != prev:
            steps[str(k)] = zpub[k]
            prev = zpub[k]

    report = {
        'rules': [
            'R16.1 Z_pub(kprime) = running max(R13 ceiling for kprime<=80, envelope E(kprime)); R13 cells never lowered',
            'R16.2 E = least Z with annual loss <= 1e-3, Nakamoto race at q = CP_upper(kprime, 2016, alpha=1e-3) + 5% SPV floor, origins 52560*q/yr',
            'R16.3 Z capped at 144; kprime > k_cap reports FULL_VALIDATION; activation gated by version bits only',
            'R16.4 canary inclusion evidence per R15 rolling canary feerate',
        ],
        'replay_conventions': conv,
        'replay_r14': r14,
        'self_tests': tests,
        'redteam_r16_replay': rt,
        'redteam_hU_alpha_0p025': hu025,
        'k_cap': k_cap,
        'k_cap_fraction': k_cap / N,
        'q_at_k_cap': hu[k_cap] + S_FLOOR,
        'Z_at_k_cap': zpub[k_cap],
        'r13_points_vs_envelope': r13_cmp,
        'r13_cells_raised_k_le_80': raised,
        'z_steps_first_kprime': steps,
        'griefer_grid': grid,
        'griefer_share_where_median_exceeds_k_cap': gcap,
        'source_sha256': hashlib.sha256(HERE.read_bytes()).hexdigest(),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS SIT-BIP-0401 R16: conventions + R14 + whitepaper + CP replays; Z published for kprime 0..%d (cap %d, Z=%d at cap); R13 cells raised=%d; Z(0)=%d Z(80)=%d; median Z g5%%/g10%% at e0.5%% = %s/%s; g_cap(e=0.5%%)=%s' % (
        k_cap, ZCAP, zpub[k_cap], raised, zpub[0], zpub[80],
        grid['g=0.05,e=0.005']['median_Z'], grid['g=0.1,e=0.005']['median_Z'], gcap['0.005']))


if __name__ == '__main__':
    main()
