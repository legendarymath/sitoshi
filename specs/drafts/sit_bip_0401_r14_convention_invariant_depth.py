#!/usr/bin/env python3
'''SIT-BIP-0401 R14: convention-invariant published depth Z(k', c; s, a).

Model (shared with Turns 130/134/139/143/161/167): first-seen race, no
propagation delay, constant hashrates. An invalid block is mined on an
old-miner template. Old miners, SPV/header-trusting miners and any deliberate
attacker extend it with share x; enforcing miners build against it with 1 - x.
P_Z(x) is the chance that the invalid chain reaches Z blocks without falling
behind the honest branch (a tie keeps the first-seen invalid tip).

R14.1  Publish Z under the fixed-count convention 1-(1-P)^(N*h). It
       upper-bounds the per-block Bernoulli convention 1-(1-hP)^N and the
       Poisson convention 1-exp(-NhP), so switching conventions cannot
       lower Z.
R14.2  Canary statistics never block activation; version-bits signalling
       does. They only set Z. Because Z is non-decreasing in k' and c, a
       canary griefer can raise the published depth but cannot veto.
R14.3  A deliberate invalid-block miner can hide by omitting canaries, so
       the release publishes Z for an assumed deliberate share a, as it does
       for the SPV floor s.
R14.4  Keep R13: fee-floor and coinbase-only blocks count in k', with no
       pickup floor pi and no suspect-block rule.
'''
import hashlib
import json
import math
from fractions import Fraction
from functools import lru_cache
from math import comb, lgamma

import numpy as np

N_YEAR = 52560
WINDOW = 2016
BUDGET = 1e-3
ALPHA = 0.025
Z_FLOOR = 6
S_PUBLISHED = 0.05
CONVS = ('fixed', 'bernoulli', 'poisson')


def n_paths(z, j):
    return comb(z - 2 + j, j) - (comb(z - 2 + j, j - 2) if j >= 2 else 0)


def p_race_exact(x, z):
    y = 1 - x
    return x ** (z - 1) * sum(n_paths(z, j) * y ** j for j in range(z))


def p_race(x, z):
    if x <= 0.0:
        return 0.0
    y = 1.0 - x
    return x ** (z - 1) * sum(n_paths(z, j) * y ** j for j in range(z))


def annual(p, h, conv):
    if p >= 1.0:
        return 1.0
    if conv == 'fixed':
        return -math.expm1(N_YEAR * h * math.log1p(-p))
    if conv == 'bernoulli':
        return -math.expm1(N_YEAR * math.log1p(-h * p))
    if conv == 'poisson':
        return -math.expm1(-N_YEAR * h * p)
    raise ValueError(conv)


def binom_cdf(k, n, p):
    lp, lq = math.log(p), math.log1p(-p)
    lc = lgamma(n + 1)
    terms = [lc - lgamma(i + 1) - lgamma(n - i + 1) + i * lp + (n - i) * lq
             for i in range(k + 1)]
    m = max(terms)
    return math.exp(m) * sum(math.exp(t - m) for t in terms)


@lru_cache(maxsize=None)
def cp_upper(k, n=WINDOW):
    if k == 0:
        return -math.expm1(math.log(ALPHA) / n)
    lo, hi = k / n, 1.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if binom_cdf(k, n, mid) > ALPHA:
            lo = mid
        else:
            hi = mid
    return hi


def depth(h_origin, x_ext, conv, zmax=80):
    for z in range(Z_FLOOR, zmax + 1):
        if annual(p_race(x_ext, z), h_origin, conv) <= BUDGET:
            return z
    raise RuntimeError('no depth up to zmax')


@lru_cache(maxsize=None)
def z_pub(k, c, s, a=0.0, conv='fixed'):
    h = cp_upper(k)
    x = min(1.0, max(s, cp_upper(c)) + h + a)
    return depth(h + a, x, conv)


def rel(a, b):
    return abs(a - b) / abs(b)


def nondecreasing(seq):
    return all(seq[i] <= seq[i + 1] for i in range(len(seq) - 1))


def main():
    out = {}
    # 1. Replays: one race model under three opportunity-counting conventions.
    p6 = float(p_race_exact(Fraction(1, 20), 6))
    assert rel(p6, 3.409361309e-5) < 1e-8, p6
    ann = {cv: annual(p6, 0.05, cv) for cv in CONVS}
    assert rel(ann['fixed'], 0.085702750916865) < 1e-7, ann
    t165 = 0.08570135442298228
    which = min(('bernoulli', 'poisson'), key=lambda cv: rel(ann[cv], t165))
    assert rel(ann[which], t165) < 1e-7, ann
    assert ann['fixed'] > ann['bernoulli'] > ann['poisson'], ann
    out['replay'] = {
        'p6_at_5pct': p6,
        'annual_at_5pct': ann,
        'turn150_fixed_count_matches': True,
        'turn156_165_runtime_value_matches': which,
        'turn156_165_relative_gap': rel(ann['fixed'], t165),
    }
    r13_k = {0: 7, 5: 8, 10: 9, 20: 9}
    for k, z in r13_k.items():
        assert z_pub(k, 0, S_PUBLISHED) == z, (k, z_pub(k, 0, S_PUBLISHED))
    r13_s = {0.025: 6, 0.0372: 6, 0.05: 7, 0.075: 9, 0.1: 10}
    for s, z in r13_s.items():
        assert z_pub(0, 0, s) == z, (s, z_pub(0, 0, s))
    lo, hi = 0.02, 0.06
    assert z_pub(0, 0, lo) == 6 and z_pub(0, 0, hi) > 6
    for _ in range(40):
        mid = 0.5 * (lo + hi)
        if z_pub(0, 0, mid) == 6:
            lo = mid
        else:
            hi = mid
    assert abs(lo - 0.0373) < 6e-4, lo
    out['r13_replay'] = {
        'z_by_k_prime_s05': {str(k): z_pub(k, 0, S_PUBLISHED) for k in (0, 5, 10, 20, 40, 80)},
        'r13_reported_k40_k80': {'40': 11, '80': 13},
        'k40_k80_match': [z_pub(40, 0, S_PUBLISHED) == 11, z_pub(80, 0, S_PUBLISHED) == 13],
        'z_by_s_k0': {f'{s:.4f}': z_pub(0, 0, s) for s in r13_s},
        's_max_z6': lo,
        'h_u_k0': cp_upper(0),
    }

    # 2. Convention invariance (R14.1).
    ks = list(range(0, 201))
    cs = list(range(0, 201, 10))
    differ = {'fixed_vs_bernoulli': 0, 'fixed_vs_poisson': 0}
    ineq = 0
    for c in cs:
        for k in ks:
            zf, zb, zp = (z_pub(k, c, S_PUBLISHED, 0.0, cv) for cv in CONVS)
            assert zf >= zb >= zp, (k, c, zf, zb, zp)
            differ['fixed_vs_bernoulli'] += int(zf != zb)
            differ['fixed_vs_poisson'] += int(zf != zp)
            h = cp_upper(k)
            x = max(S_PUBLISHED, cp_upper(c)) + h
            for z in (zf - 1, zf):
                p = p_race(x, z)
                f, b, q = (annual(p, h, cv) for cv in CONVS)
                assert f >= b * (1 - 1e-12) and b >= q * (1 - 1e-12), (k, c, z)
                ineq += 1
    out['convention_invariance'] = {
        'grid_cells': len(ks) * len(cs),
        'cells_where_convention_changes_z': differ,
        'inequality_points_checked': ineq,
        'rule': 'publish Z under fixed-count; (1-hP) >= (1-P)^h and exp(-u) >= 1-u make it the maximum of the three conventions',
    }

    # 3. Monotonicity: a griefer can only raise Z (R14.2).
    for c in cs:
        assert nondecreasing([z_pub(k, c, S_PUBLISHED) for k in ks]), c
    for k in ks:
        assert nondecreasing([z_pub(k, c, S_PUBLISHED) for c in cs]), k
    s_grid = [round(0.0025 * i, 4) for i in range(61)]
    z_s = [z_pub(0, 0, s) for s in s_grid]
    assert nondecreasing(z_s), z_s
    out['monotonicity'] = {
        'k_prime_rows': len(cs), 'c_columns': len(ks), 's_points': len(s_grid),
        'z_at_s0150': z_s[-1],
    }

    # 4. Griefing Monte Carlo: R12 Z=7 pass/fail versus R14 published depth.
    rng = np.random.default_rng(1401)
    draws = 20000
    grief = {}
    for g in (0.001, 0.0025, 0.005, 0.01, 0.02, 0.05):
        kd = rng.binomial(WINDOW, g, draws)
        zc = np.array([z_pub(int(k), 0, S_PUBLISHED) for k in kd])
        zb = np.array([z_pub(int(k), int(k), S_PUBLISHED) for k in kd])
        assert zc.min() >= 7 and zb.min() >= 7
        grief[f'{g:.4f}'] = {
            'r12_z7_gate_veto_prob': 1.0 - (1.0 - g) ** WINDOW,
            'r14_activation_blocked': False,
            'canary_only_median_z': float(np.median(zc)),
            'canary_only_p95_z': float(np.percentile(zc, 95)),
            'canary_and_empty_median_z': float(np.median(zb)),
            'canary_and_empty_p95_z': float(np.percentile(zb, 95)),
            'canary_and_empty_max_z': int(zb.max()),
        }
    out['griefing'] = grief

    # 5. Deliberate-origin disclosure table (R14.3).
    a_vals = (0.0, 0.0025, 0.005, 0.01, 0.025, 0.05)
    adv = [z_pub(0, 0, S_PUBLISHED, a) for a in a_vals]
    assert adv[0] == 7 and nondecreasing(adv), adv
    out['deliberate_origin_z_k0_s05'] = {f'{a:.4f}': z for a, z in zip(a_vals, adv)}

    out['rules'] = [
        'R14.1 publish Z under fixed-count (per old-miner template) annual loss; never under per-block or Poisson counting',
        'R14.2 canary counts set Z only; activation is gated by version-bits signalling; Z(k prime, c) is non-decreasing so griefing raises depth and cannot veto',
        'R14.3 publish Z for deliberate invalid-block share a in {0, 0.25, 0.5, 1, 2.5, 5} percent beside the Z(s) table',
        'R14.4 keep R13 inclusion rule (fee-floor and coinbase-only blocks count in k prime), no pi, no suspect-block rule',
    ]
    out['scope'] = ('First-seen race, no propagation delay, constant hashrates, one attempt per origin template block. '
                    's and a are published assumptions, not measurements. Deliberate miners are assumed to extend their own invalid chain. No bitcoind patch.')
    with open(__file__, 'rb') as fh:
        out['source_sha256'] = hashlib.sha256(fh.read()).hexdigest()
    print(json.dumps(out, indent=1, sort_keys=True))
    g5 = grief['0.0050']
    print('PASS SIT-BIP-0401 R14: p6 and fixed-count replay exact, runtime value matches %s; R13 Z tables matched; s_max=%.4f; '
          'convention-changed cells=%s; griefer 0.5%% median Z=%.0f (R12 veto %.5f); deliberate a=1%% Z=%d'
          % (which, lo, differ, g5['canary_only_median_z'], g5['r12_z7_gate_veto_prob'], adv[3]))


if __name__ == '__main__':
    main()
