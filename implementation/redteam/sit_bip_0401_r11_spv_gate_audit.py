#!/usr/bin/env python3
# Red-Team audit of SIT-BIP-0401 R11 (Turn 144): validationless-extension gate.
# 1. Replays the Turn 130 first-seen race (ballot closed form == exact Fraction DP).
# 2. Explains the Turn 144 revert: under the shared loss model h*(z=6, 1e-3/yr) = 0.0232, not 0.0192.
# 3. Shows the coinbase-only (empty block) observable is evadable: a validationless pool can pad its
#    block with its own payouts (spending deep outputs only it controls), so it never conflicts with the
#    unseen parent and is invisible to an empty-block count.
# 4. Sizes the alternative: a published h_spv margin s (Turn 143 R10.6).
# Model scope: first-seen race, no propagation delay, constant hashrates, one over-cap attempt per
# non-enforcing template block (upper bound). No bitcoind patch.
import hashlib
import json
from fractions import Fraction
from math import comb, exp, expm1, lgamma, log, log1p

BLOCKS_PER_YEAR = 52560
N_WIN = 2016
TARGET = 1e-3
Z = 6


def one(a):
    return a * 0 + 1


def p_depth_closed(k, a):
    # P(invalid fork reaches k blocks before the valid chain is strictly longer); ballot count
    if k <= 1:
        return one(a)
    m = k - 2
    tot = a * 0
    for j in range(k):
        n = comb(m + j, j) - (comb(m + j, j - 2) if j >= 2 else 0)
        tot += n * (1 - a) ** j
    return tot * a ** (k - 1)


def p_depth_series(kmax, a):
    # out[k-1] = P(depth >= k); exact DP over the walk height after each invalid block
    out = [one(a)]
    f = {1: one(a)}
    for _ in range(kmax - 1):
        g = {}
        for d, mass in f.items():
            q = one(a)
            for i in range(d + 1):
                nd = d - i + 1
                g[nd] = g.get(nd, a * 0) + mass * q * a
                q = q * (1 - a)
        f = g
        out.append(sum(f.values()))
    return out


def annual_loss(trig, ext, z=Z):
    # trig: hashrate that mines the over-cap block; ext: hashrate extending the invalid fork
    p = float(p_depth_closed(z, ext))
    if p >= 1.0:
        return 1.0
    if trig <= 0:
        return 0.0
    return -expm1(BLOCKS_PER_YEAR * trig * log1p(-p))


def bisect(fn, lo, hi, iters=100):
    for _ in range(iters):
        mid = (lo + hi) / 2
        if fn(mid) < 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def binom_cdf(k, n, p):
    if k < 0:
        return 0.0
    if p <= 0:
        return 1.0
    if p >= 1:
        return 1.0 if k >= n else 0.0
    lp, lq = log(p), log1p(-p)
    c = lgamma(n + 1)
    s = 0.0
    for i in range(min(k, n) + 1):
        s += exp(c - lgamma(i + 1) - lgamma(n - i + 1) + i * lp + (n - i) * lq)
    return min(1.0, s)


def cp_upper(k, n, alpha):
    # one-sided Clopper-Pearson upper bound
    if k >= n:
        return 1.0
    return bisect(lambda p: alpha - binom_cdf(k, n, p), 0.0, 1.0)


def k_max(limit, n, alpha):
    k = -1
    while k + 1 < n and cp_upper(k + 1, n, alpha) <= limit:
        k += 1
    return k


def main():
    a = Fraction(1, 20)
    exact = p_depth_closed(Z, a)
    dp = p_depth_series(Z, a)[Z - 1]
    assert exact == dp, (exact, dp)
    p6 = float(exact)
    assert abs(p6 - 3.409e-05) / 3.409e-05 < 1e-3, p6
    for h in (0.01, 0.02, 0.05, 0.1):
        ser = p_depth_series(150, h)
        mean = sum(float(x) for x in ser)
        assert abs(mean - 1 / (1 - 2 * h)) < 1e-6, (h, mean)
        c = p_depth_closed(Z, h)
        assert abs(float(ser[Z - 1]) - c) <= 1e-9 * c, (h, ser[Z - 1], c)

    r10_z6_h05 = annual_loss(0.05, 0.05)
    assert abs(r10_z6_h05 - 0.085703) < 1e-4, r10_z6_h05
    r10_h01 = annual_loss(0.01, 0.01)
    assert abs(r10_h01 - 6.682e-06) / 6.682e-06 < 1e-2, r10_h01

    hstar = bisect(lambda h: annual_loss(h, h) - TARGET, 1e-4, 0.2)
    assert 0.0227 < hstar < 0.0237, hstar
    loss_at_r10_hstar = annual_loss(0.0192, 0.0192)
    assert loss_at_r10_hstar < TARGET, loss_at_r10_hstar
    kmax_r10 = k_max(0.0192, N_WIN, 0.05)
    assert 26 <= kmax_r10 <= 30, kmax_r10
    kmax_hstar = k_max(hstar, N_WIN, 0.05)
    kmax_hstar_bonf = k_max(hstar, N_WIN, 0.025)

    h_old = 0.01
    x_allow = bisect(lambda x: annual_loss(h_old, h_old + x) - TARGET, 0.0, 0.2)
    x_true = 0.02
    loss_spv2 = annual_loss(h_old, h_old + x_true)
    assert loss_spv2 > TARGET, loss_spv2
    e_max = k_max(x_allow, N_WIN, 0.025)
    pass_prob = {}
    implied_x = {}
    for f in (0.0, 0.5, 0.9, 1.0):
        pass_prob[str(f)] = binom_cdf(e_max, N_WIN, (1 - f) * x_true)
        implied_x[str(f)] = round((1 - f) * x_true, 6)
    assert pass_prob['1.0'] == 1.0, pass_prob
    assert pass_prob['0.0'] < 0.05, pass_prob

    margins = {}
    for s in (0.01, 0.02, 0.05):
        fn = lambda h, s=s: annual_loss(h, h + s) - TARGET
        if fn(1e-9) >= 0:
            margins[str(s)] = {'h_old_allow': 0.0, 'k_max_2016_alpha05': -1}
        else:
            ha = bisect(fn, 1e-9, 0.2)
            margins[str(s)] = {'h_old_allow': ha, 'k_max_2016_alpha05': k_max(ha, N_WIN, 0.05)}
    assert margins['0.05']['k_max_2016_alpha05'] == -1, margins

    out = {
        'race_replay': {
            'p_depth_ge_6_h05': p6,
            'closed_form_equals_fraction_dp': True,
            'mean_depth_matches_1_over_1_minus_2h': True,
            'annual_loss_z6_h05': r10_z6_h05,
            'annual_loss_z6_h01': r10_h01,
        },
        'turn144_revert_diagnosis': {
            'hstar_z6_1e-3_per_year': hstar,
            'r10_published_hstar': 0.0192,
            'annual_loss_at_0.0192': loss_at_r10_hstar,
            'k_max_alpha05_at_0.0192': kmax_r10,
            'k_max_alpha05_at_hstar': kmax_hstar,
            'k_max_alpha025_bonferroni_at_hstar': kmax_hstar_bonf,
            'finding': 'R10 0.0192 is about 3x conservative under the shared loss model; R11 must derive h* and k_max, not hard-code 0.0192.',
        },
        'padded_spv_evasion': {
            'h_old': h_old,
            'x_true_spv_extension_share': x_true,
            'x_allow_at_h_old': x_allow,
            'annual_loss_h_old_plus_x_true': loss_spv2,
            'e_max_2016_alpha025': e_max,
            'empty_gate_pass_prob_by_padded_fraction': pass_prob,
            'empty_share_seen_by_gate': implied_x,
            'finding': 'A validationless pool padding blocks with its own deep-output payouts never conflicts with the unseen parent, so the coinbase-only count under-reports it by factor (1-f); at f=1 the gate passes with probability 1.',
        },
        'published_margin_s': margins,
        'required_patches': [
            'R11.a: derive h* and k_max from the loss function in code; drop the hard-coded 0.0192 self-test.',
            'R11.b: treat h_spv as a published margin s; the empty-block count may only raise s, never lower it (x_used = max(s, CP upper of observed empty share)).',
            'R11.c: make the Turn 138 suspect-block rule normative in the single release so upgraded wallets are protected independent of h_spv.',
            'R11.d: state plainly that old-node merchants cannot be held under 1e-3/yr at z=6 if s >= 5%; publish the z required instead.',
        ],
        'scope': 'First-seen race, no propagation delay, constant hashrates, one attempt per non-enforcing template block (upper bound). Padding feasibility is a protocol argument (deep self-owned inputs cannot appear in a parent the pool did not mine), not a mainnet measurement. No bitcoind patch.',
        'source_sha256': hashlib.sha256(open(__file__, 'rb').read()).hexdigest(),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS SIT-BIP-0401 R11 audit: race replay exact, h* = %.5f (R10 0.0192 -> %.2e/yr), padded SPV evades empty-block gate (pass=1.0, loss %.2e/yr)' % (hstar, loss_at_r10_hstar, loss_spv2))


if __name__ == '__main__':
    main()
