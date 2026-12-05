#!/usr/bin/env python3
# SIT-BIP-0401 R13: fee-floor blocks count as canary inclusions; the pickup floor pi is removed.
#
# Answers the Turn 159 Red-Team VETO (R11.a, R11.b, R11.c) on top of the Turn 161 R12 retry.
#
# R13.1 Canary trial. Throughout the observation window one standalone over-cap canary
#       paying the published feerate f_c is pending, relayed at least one block earlier.
#       A block is a non-inclusion only if it carries a publicly relayed standalone
#       transaction (no in-block parent or child) paying feerate <= f_c and still omits
#       the canary. Every other block counts toward k-prime: canary included, every
#       standalone transaction above f_c, or coinbase-only. A fee floor above f_c
#       (Turns 148, 159) therefore cannot hide an old miner, and no pickup floor pi is needed.
# R13.2 Old-miner share h_U = CP97.5(k-prime, n). Extension share x_U = max(s, CP97.5(c)),
#       where s is the published SPV floor (5%) and c counts coinbase-only blocks. Padding
#       can raise the c bound but never lowers x_U below s.
# R13.3 Published depth Z = smallest z >= 6 with 1 - (1 - P_z(h_U + x_U))^(N h_U) <= 1e-3/yr,
#       N = 52,560 template blocks per year (per-template count, Turns 134/139/143/161).
#       The release also publishes Z for s in {2.5%, s_max, 5%, 7.5%, 10%} so a merchant who
#       assumes a larger header-trusting pool (Turn 159: 10%) reads off its own depth.
#       No suspect-block rule (Turn 154).
# Race model: shared Turn 130 first-seen race; ties keep the first-seen chain.
# Residual (stated, not closed): a miner that prioritises its own zero-fee payouts while
# applying a floor above f_c to the public mempool; R13.1 counts only publicly relayed txs.
import hashlib
import json
import math
from fractions import Fraction
from functools import lru_cache

import numpy as np

N_YEAR = 52560
BUDGET = 1e-3
N_WIN = 2016
ALPHA = 0.025
S_FLOOR = 0.05
Z_MIN, Z_MAX = 6, 80
T = 200000


def p_reach(q, z):
    # P(first-seen invalid branch of length 1 reaches length z before it is overtaken)
    p = 1 - q
    zero = q - q
    nxt = [zero + 1] * (z + 1)
    for a in range(z - 1, 0, -1):
        cur = [zero] * (a + 2)
        for b in range(a, -1, -1):
            cur[b] = q * nxt[b] + p * cur[b + 1]
        nxt = cur
    return nxt[0]


@lru_cache(maxsize=None)
def p_reach_f(q, z):
    return float(p_reach(float(q), z))


def annual_loss(h, x, z):
    if h <= 0:
        return 0.0
    if x >= 0.5:
        return 1.0
    return -math.expm1(N_YEAR * h * math.log1p(-p_reach_f(x, z)))


def binom_cdf(k, n, p):
    if p <= 0.0:
        return 1.0
    if p >= 1.0:
        return 1.0 if k >= n else 0.0
    lp, lq = math.log(p), math.log1p(-p)
    term = n * lq
    s = 0.0
    for i in range(k + 1):
        if i:
            term += math.log((n - i + 1) / i) + lp - lq
        s += math.exp(term)
    return min(1.0, s)


@lru_cache(maxsize=None)
def cp_upper(k, n, alpha):
    if k >= n:
        return 1.0
    lo, hi = 0.0, 1.0
    for _ in range(90):
        mid = (lo + hi) / 2
        if binom_cdf(k, n, mid) > alpha:
            lo = mid
        else:
            hi = mid
    return hi


def bisect_up(f, lo, hi, it=120):
    for _ in range(it):
        mid = (lo + hi) / 2
        if f(mid) > 0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


@lru_cache(maxsize=None)
def depth(kp, c, s, n=N_WIN):
    h = cp_upper(kp, n, ALPHA)
    x = h + max(s, cp_upper(c, n, ALPHA))
    for z in range(Z_MIN, Z_MAX + 1):
        if annual_loss(h, x, z) <= BUDGET:
            return z
    return None


def h_boundary(z, s):
    return bisect_up(lambda h: annual_loss(h, h + s, z) - BUDGET, 1e-7, 0.5 - s - 1e-9)


def scenario(ks, c, s, h_true, x_true):
    vals, counts = np.unique(ks, return_counts=True)
    dmap, bad, never = {}, 0, 0
    for v, cn in zip(vals.tolist(), counts.tolist()):
        d = depth(int(v), c, s)
        dmap[v] = d
        if d is None:
            never += cn
        elif annual_loss(h_true, h_true + x_true, d) > BUDGET:
            bad += cn
    zs = np.array([dmap[v] if dmap[v] is not None else Z_MAX + 1 for v in ks.tolist()])
    return {'violation_rate': bad / len(ks), 'never_publishes_rate': never / len(ks),
            'median_Z': float(np.median(zs)), 'p95_Z': float(np.percentile(zs, 95))}


def rel(a, b, tol):
    return abs(a - b) <= tol * abs(b)


def main():
    rng = np.random.default_rng(20261205)

    p6 = p_reach(Fraction(1, 20), 6)
    assert abs(float(p6) - 3.40936130859375e-05) < 1e-18, p6
    assert p_reach(Fraction(1, 5), 3) == Fraction(97, 625)
    pa = p_reach(Fraction(3, 100), 6)
    assert pa == Fraction(143159283885771, 50000000000000000000), pa
    replays = {
        'turn130_p6_h05': float(p6),
        'turn134_loss_z6_h05': annual_loss(0.05, 0.05, 6),
        'turn139_loss_z6_h01': annual_loss(0.01, 0.01, 6),
        'turn143_loss_z6_h01_ext03': annual_loss(0.01, 0.03, 6),
        'turn143_per_attempt_exact': str(pa),
    }
    assert rel(replays['turn134_loss_z6_h05'], 0.085702750916865, 1e-8), replays
    assert rel(replays['turn139_loss_z6_h01'], 6.681740594813745e-06, 1e-6), replays
    assert rel(replays['turn143_loss_z6_h01_ext03'], 0.0015037607636216846, 1e-8), replays

    h_star = bisect_up(lambda h: annual_loss(h, h, 6) - BUDGET, 1e-4, 0.3)
    assert abs(h_star - 0.023237) < 5e-6, h_star
    k_max = {}
    for a in (0.05, 0.025):
        k = 0
        while cp_upper(k + 1, N_WIN, a) <= h_star:
            k += 1
        k_max[str(a)] = k

    assert abs(cp_upper(0, N_WIN, ALPHA) - (1 - ALPHA ** (1 / N_WIN))) < 1e-12
    z0 = depth(0, 0, S_FLOOR)
    assert z0 == 7, z0
    h0 = cp_upper(0, N_WIN, ALPHA)
    s_max = bisect_up(lambda s: annual_loss(h0, h0 + s, 6) - BUDGET, 0.0, 0.3)
    assert depth(0, 0, s_max - 1e-6) == 6 and depth(0, 0, s_max + 1e-6) > 6

    s_list = [0.025, round(s_max - 5e-5, 4), 0.05, 0.075, 0.10]
    z_by_s = {f'{s:.4f}': depth(0, 0, s) for s in s_list}
    z_by_k = {str(k): depth(k, 0, S_FLOOR) for k in (0, 5, 10, 20, 40, 80)}
    zs_s = [z_by_s[f'{s:.4f}'] for s in s_list]
    zs_k = [v for v in z_by_k.values() if v is not None]
    assert all(a <= b for a, b in zip(zs_s, zs_s[1:])), z_by_s
    assert all(a <= b for a, b in zip(zs_k, zs_k[1:])), z_by_k

    coverage = {}
    for z in (7, 8, 9):
        hb = h_boundary(z, S_FLOOR)
        ks = rng.binomial(N_WIN, hb * 1.02, T)
        vals, counts = np.unique(ks, return_counts=True)
        bad = 0
        for v, cn in zip(vals.tolist(), counts.tolist()):
            d = depth(int(v), 0, S_FLOOR)
            if d is not None and d <= z:
                bad += cn
        coverage[str(z)] = {'h_boundary': hb, 'h_true': hb * 1.02, 'false_pass': bad / T}
        assert bad / T <= 0.03, coverage

    h_old, phi, pickup = 0.03, 0.6, 0.4
    fee_r12 = scenario(rng.binomial(N_WIN, h_old * pickup, T), 0, S_FLOOR, h_old, S_FLOOR)
    fee_r13 = scenario(rng.binomial(N_WIN, h_old, T), 0, S_FLOOR, h_old, S_FLOOR)
    assert fee_r12['violation_rate'] > 0.5, fee_r12
    assert fee_r13['violation_rate'] <= 0.03, fee_r13

    ks_ht = rng.binomial(N_WIN, 0.01, T)
    ht_s05 = scenario(ks_ht, 0, 0.05, 0.01, 0.10)
    ht_s10 = scenario(ks_ht, 0, 0.10, 0.01, 0.10)
    assert ht_s10['violation_rate'] <= 0.03, ht_s10

    live = {}
    for e in (0.0, 0.0025, 0.005, 0.01, 0.02):
        k = int(round(e * N_WIN))
        live[str(e)] = {'expected_k_prime': k, 'Z': depth(k, k, S_FLOOR)}

    out = {
        'proposal': 'SIT-BIP-0401 R13 fee-floor inclusion accounting',
        'replays': replays,
        'h_star': h_star,
        'k_max_cp_upper_le_h_star': k_max,
        'k_max_matches_turn161': k_max == {'0.05': 35, '0.025': 33},
        'z_k0_c0_s05': z0,
        'turn161_pi1_depth_match': z0 == 7,
        's_max_for_z6_at_k0': s_max,
        's_max_matches_turn159_0373': abs(s_max - 0.0373) < 0.001,
        'z_by_s_at_k0': z_by_s,
        'z_by_k_prime_at_s05': z_by_k,
        'coverage_at_loss_boundary': coverage,
        'turn159_fee_floor_h03_phi06_pickup04': {'r12_pi1_counts_inclusions_only': fee_r12,
                                                 'r13_counts_fee_floor_blocks': fee_r13},
        'turn159_header_trust_10pct_h01': {'published_s05': ht_s05, 'published_s10': ht_s10},
        'liveness_non_trial_rate_from_enforcing_miners': live,
        'scope': 'Shared Turn 130 first-seen race, no propagation delay, constant hashrates, one attempt per old-miner template block (upper bound). s is a published assumption: a header-trusting pool that pads its blocks is not observable before activation, so Z is published per s. Canary eligibility is evaluated off-chain from public relay logs. Residual: privately prioritised zero-fee payouts. No bitcoind patch.',
        'source_sha256': hashlib.sha256(open(__file__, 'rb').read()).hexdigest(),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    b12 = fee_r12['violation_rate']
    b13 = fee_r13['violation_rate']
    a5 = ht_s05['violation_rate']
    a10 = ht_s10['violation_rate']
    print(f'PASS SIT-BIP-0401 R13: replays exact; h*={h_star:.6f}; Z(k=0,s=5%)={z0}; s_max={s_max:.4f}; Z by s={z_by_s}; fee-floor violation R12(pi=1)={b12:.3f} vs R13={b13:.4f}; header-trust 10% violation at s=5% {a5:.3f}, at s=10% {a10:.4f}')


if __name__ == '__main__':
    main()
