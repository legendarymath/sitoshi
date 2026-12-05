#!/usr/bin/env python3
# Red-Team audit: SIT-BIP-0401 R8 residual as a free-retry lottery, and R9 depositor exposure.
# Retry of Turn 134 (reverted: math.log1p(-1) raised when P(depth>=1)=1). Stdlib only.
#
# Race model (R8/R9 assumptions): an old miner mines a block containing an over-cap tagged
# spend on the valid tip. Old miners (share h) extend the invalid fork, enforcing miners (1-h)
# extend the valid chain. Old nodes keep the fork on ties (first-seen) and switch when the
# valid chain is strictly longer. Depth D = invalid blocks an old node held before the reorg.
import hashlib
import json
import math
import random
from fractions import Fraction
from itertools import combinations

BLOCKS_PER_DAY = 144
BLOCKS_PER_YEAR = 52_560
CAP_SAT = 100_000_000
TARGET_ANNUAL = 1e-3
H_GRID = [Fraction(1, 100), Fraction(2, 100), Fraction(5, 100), Fraction(10, 100)]


def first_passage_paths(u):
    # Paths from lead +1 that first reach -1 after u up-steps and u+2 down-steps (Catalan C_{u+1}).
    return math.comb(2 * u + 2, u) // (u + 1)


def brute_paths(u):
    n = 2 * u + 2
    count = 0
    for ups in combinations(range(n), u):
        s = set(ups)
        lead = 1
        ok = True
        for i in range(n):
            lead += 1 if i in s else -1
            if lead == -1 and i != n - 1:
                ok = False
                break
        if ok and lead == -1:
            count += 1
    return count


def p_depth_eq(d, h):
    u = d - 1
    return first_passage_paths(u) * h ** u * (1 - h) ** (d + 1)


def p_depth_ge(k, h):
    if k <= 1:
        return Fraction(1)
    return 1 - sum(p_depth_eq(d, h) for d in range(1, k))


def dp_depth_ge(k, h, tol=1e-18):
    if k <= 1:
        return 1.0
    need = k - 1
    states = {(1, 0): 1.0}
    hit = 0.0
    while states:
        nxt = {}
        for (lead, ups), p in states.items():
            if ups + 1 >= need:
                hit += p * h
            else:
                key = (lead + 1, ups + 1)
                nxt[key] = nxt.get(key, 0.0) + p * h
            if lead - 1 > -1:
                key = (lead - 1, ups)
                nxt[key] = nxt.get(key, 0.0) + p * (1 - h)
        states = {s: q for s, q in nxt.items() if q > tol}
    return hit


def attempts_upper(h):
    # Every old-miner block is a free attempt (upper bound).
    return BLOCKS_PER_YEAR * h


def attempts_renewal(h):
    # Forks cannot overlap: mean cycle = valid blocks before an old block + fork length.
    cycle = (1 - h) / h + 1 + 2 / (1 - 2 * h)
    return BLOCKS_PER_YEAR / cycle


def annual_loss(p, n):
    p = float(p)
    if p >= 1.0:
        return 1.0
    if p <= 0.0:
        return 0.0
    return -math.expm1(n * math.log1p(-p))


def h_threshold(z, target=TARGET_ANNUAL):
    lo, hi = Fraction(1, 10 ** 6), Fraction(2, 5)
    for _ in range(40):
        mid = ((lo + hi) / 2).limit_denominator(10 ** 12)
        if annual_loss(p_depth_ge(z, mid), float(attempts_upper(mid))) > target:
            hi = mid
        else:
            lo = mid
    return float(lo)


def z_required(h, target=TARGET_ANNUAL):
    n = float(attempts_upper(h))
    for z in range(1, 200):
        if annual_loss(p_depth_ge(z, h), n) <= target:
            return z
    return None


def r7_over_cap(block):
    return block['tagged_net_outflow_sat'] > CAP_SAT


def simulate(h, z, forks, seed):
    # Old wallet: counts fork blocks as confirmations.
    # Stage-P wallet (proposed R9.5): from lock-in, a block over the R7 cap and its descendants count 0.
    rng = random.Random(seed)
    old_losses = 0
    stagep_losses = 0
    for _ in range(forks):
        fork = [{'tagged_net_outflow_sat': CAP_SAT + 1}]
        lead = 1
        old_credited = len(fork) >= z
        while True:
            if rng.random() < h:
                fork.append({'tagged_net_outflow_sat': 0})
                lead += 1
                if len(fork) >= z:
                    old_credited = True
            else:
                lead -= 1
                if lead == -1:
                    break
        suspect = False
        stagep_confs = 0
        for blk in fork:
            suspect = suspect or r7_over_cap(blk)
            if not suspect:
                stagep_confs += 1
        old_losses += int(old_credited)
        stagep_losses += int(stagep_confs >= z)
    return old_losses, stagep_losses


def main():
    for u in range(8):
        assert brute_paths(u) == first_passage_paths(u), u

    report_h = {}
    for h in H_GRID:
        hf = float(h)
        total = sum(float(p_depth_eq(d, hf)) for d in range(1, 200))
        mean = sum(d * float(p_depth_eq(d, hf)) for d in range(1, 200))
        assert abs(total - 1.0) < 1e-12, (hf, total)
        assert abs(mean - 1 / (1 - 2 * hf)) < 1e-9, (hf, mean)
        att_u = attempts_upper(hf)
        att_r = attempts_renewal(hf)
        row = {
            'mean_depth': mean,
            'closed_form_mean': 1 / (1 - 2 * hf),
            'invalid_old_blocks_per_day': BLOCKS_PER_DAY * hf,
            'attempts_per_year_upper': att_u,
            'attempts_per_year_renewal': att_r,
            'z': {},
        }
        for z in (1, 2, 3, 6):
            p = p_depth_ge(z, h)
            pdp = dp_depth_ge(z, hf)
            assert abs(float(p) - pdp) <= 1e-12 + 1e-9 * float(p), (hf, z, float(p), pdp)
            row['z'][str(z)] = {
                'p_depth_ge': float(p),
                'dp_p_depth_ge': pdp,
                'annual_loss_upper': annual_loss(p, att_u),
                'annual_loss_renewal': annual_loss(p, att_r),
                'expected_days_between_losses_upper': 1 / (BLOCKS_PER_DAY * hf * float(p)),
            }
        row['z_required_for_1e-3_per_year'] = z_required(h)
        report_h[str(hf)] = row

    h05 = report_h['0.05']
    p6 = h05['z']['6']['p_depth_ge']
    assert abs(p6 - 3.409e-05) / 3.409e-05 < 1e-3, p6
    assert 0.08 < h05['z']['6']['annual_loss_upper'] < 0.09, h05['z']['6']
    assert report_h['0.1']['z']['6']['annual_loss_upper'] > 0.98
    assert 10 < h05['z']['3']['expected_days_between_losses_upper'] < 14

    thresholds = {str(z): h_threshold(z) for z in (3, 6)}
    assert 0.015 < thresholds['6'] < 0.03, thresholds

    assert not r7_over_cap({'tagged_net_outflow_sat': CAP_SAT})
    assert r7_over_cap({'tagged_net_outflow_sat': CAP_SAT + 1})
    forks = 200_000
    old_l, sp_l = simulate(0.2, 3, forks, 134)
    exact3 = float(p_depth_ge(3, Fraction(1, 5)))
    rate = old_l / forks
    sigma = math.sqrt(exact3 * (1 - exact3) / forks)
    assert abs(rate - exact3) < 5 * sigma, (rate, exact3)
    assert sp_l == 0

    report = {
        'audit': 'SIT-BIP-0401 R8 free-retry lottery and R9 depositor exposure',
        'fix_vs_turn134': 'P(depth>=1)=1 handled; annual_loss guards p in {0,1}',
        'path_count_check': 'brute force == Catalan first-passage for u=0..7',
        'per_h': report_h,
        'h_threshold_for_1e-3_per_year_upper': thresholds,
        'monte_carlo_h20_z3': {
            'forks': forks,
            'exact_p_depth_ge_3': exact3,
            'old_wallet_loss_rate': rate,
            'sigma': sigma,
            'stage_p_suspect_wallet_losses': sp_l,
        },
        'r9_finding': 'Stage P changes template building only; a Stage-P node still validates and follows the invalid fork, so its depositors carry the full h-based risk unless the suspect-block confirmation rule ships in the same release.',
        'scope': 'First-seen race, no propagation delay, h assumed constant; attempts upper bound counts every old-miner block. Effective h must include signaling miners that do not validate. No bitcoind patch.',
        'source_sha256': hashlib.sha256(open(__file__, 'rb').read()).hexdigest(),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS SIT-BIP-0401 R8/R9 residual lottery: Turn 130 tail reproduced, DP == closed form, MC matches exact, Stage-P suspect wallet 0 losses')


if __name__ == '__main__':
    main()
