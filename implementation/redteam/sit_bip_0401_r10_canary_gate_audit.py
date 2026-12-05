#!/usr/bin/env python3
# Red-Team audit of SIT-BIP-0401 R10 (Turn 139): pre-activation canary gate.
#
# Race model (same as Turns 130/134/138/139): first-seen tie-break, no
# propagation delay. An over-cap tagged spend is first mined by an old,
# non-enforcing miner (trigger hashrate h_old). The invalid fork is then
# extended by every miner that does not validate it: old miners plus
# validationless (SPV) miners, extension hashrate h_ext = h_old + h_spv.
# Old nodes follow the fork while it is ahead or tied. A merchant on an old
# node who credits after z confirmations loses if the fork reaches length z.
#
# R10's canary count observes only template inclusion by old miners, so it
# estimates c * h_old, where c is canary mempool coverage. It cannot see
# h_spv or a miner that deliberately excludes canaries.
import hashlib
import json
import math
from fractions import Fraction

BLOCKS_PER_YEAR = 52560
N_WINDOW = 2016
ALPHA = 0.05
TARGET = 1e-3
R10_H_STAR = 0.0192
R10_K_MAX = 28
R10_FALSE_PASS = 0.0446
R10_BASELINE_LOSS = 6.682e-6
TURN139_P6_H05 = 3.40936130859375e-05
SUBSIDY_BTC = 3.125


def p_depth_ge(k, h):
    # P(invalid fork reaches length >= k); start: 1 invalid block, lead 1.
    zero = h * 0
    one = zero + 1
    if k <= 1:
        return one
    q = one - h
    f_next = [one] * (k + 2)
    for _length in range(k - 1, 0, -1):
        f = [zero] * (k + 2)
        for lead in range(0, k + 1):
            down = f[lead - 1] if lead >= 1 else zero
            f[lead] = h * f_next[lead + 1] + q * down
        f_next = f
    return f_next[1]


def comb(n, r):
    if r < 0 or r > n:
        return 0
    return math.comb(n, r)


def closed_form(k, h):
    # Ballot/reflection count: m = k-1 further invalid blocks, j honest blocks,
    # lead (starting at 1) never below 0.
    m = k - 1
    q = 1 - h
    total = 0
    for j in range(0, m + 1):
        total += (comb(m - 1 + j, j) - comb(m - 1 + j, j - 2)) * q ** j
    return h ** m * total


def annual_loss(h_trig, h_ext, z):
    p = float(p_depth_ge(z, h_ext))
    if p >= 1.0:
        return 1.0
    if p <= 0.0 or h_trig <= 0.0:
        return 0.0
    return -math.expm1(BLOCKS_PER_YEAR * h_trig * math.log1p(-p))


def binom_cdf(k, n, p):
    if k < 0:
        return 0.0
    if k >= n or p <= 0.0:
        return 1.0
    if p >= 1.0:
        return 0.0
    lp = math.log(p)
    lq = math.log1p(-p)
    base = math.lgamma(n + 1)
    s = 0.0
    for i in range(0, k + 1):
        s += math.exp(base - math.lgamma(i + 1) - math.lgamma(n - i + 1) + i * lp + (n - i) * lq)
    return min(1.0, s)


def bisect(f, lo, hi, iters=200):
    flo = f(lo)
    fhi = f(hi)
    assert (flo > 0) != (fhi > 0), 'bisect bracket'
    for _ in range(iters):
        mid = (lo + hi) / 2
        fm = f(mid)
        if (fm > 0) == (flo > 0):
            lo, flo = mid, fm
        else:
            hi = mid
    return (lo + hi) / 2


def cp_upper(k, n):
    # One-sided Clopper-Pearson upper bound at level 1 - ALPHA.
    if k >= n:
        return 1.0
    return bisect(lambda p: binom_cdf(k, n, p) - ALPHA, 1e-12, 1 - 1e-12)


def k_max(h_star, n):
    k = -1
    while k + 1 < n and cp_upper(k + 1, n) <= h_star:
        k += 1
    return k


def n_needed_zero_canaries(h):
    return int(math.ceil(math.log(ALPHA) / math.log1p(-h)))


def main():
    out = {}

    # 1. Replay and cross-check the race model.
    for k in range(2, 11):
        for h in (Fraction(1, 20), Fraction(1, 10)):
            assert p_depth_ge(k, h) == closed_form(k, h), ('dp != closed form', k, h)
    exact6 = p_depth_ge(6, Fraction(1, 20))
    p6 = float(exact6)
    assert abs(p6 - 3.409e-5) < 5e-9, p6
    mean = sum(float(p_depth_ge(k, 0.05)) for k in range(1, 81))
    assert abs(mean - 1 / (1 - 0.1)) < 1e-9, mean
    baseline = annual_loss(0.01, 0.01, 6)
    assert abs(baseline / R10_BASELINE_LOSS - 1) < 0.02, baseline
    h_star_recomputed = bisect(lambda h: annual_loss(h, h, 6) - TARGET, 1e-3, 0.2)
    km_r10 = k_max(R10_H_STAR, N_WINDOW)
    out['replay'] = {
        'p_depth_ge_6_h05': p6,
        'p_depth_ge_6_h05_matches_turn139_digits': abs(p6 - TURN139_P6_H05) < 1e-15,
        'dp_equals_ballot_closed_form_k2_to_10': True,
        'mean_depth_h05': mean,
        'r10_single_release_loss_z6_h01': baseline,
        'h_for_1e-3_per_year_z6_this_model': round(h_star_recomputed, 5),
        'r10_h_star': R10_H_STAR,
        'r10_h_star_is_conservative_here': R10_H_STAR <= h_star_recomputed,
        'k_max_at_r10_h_star': km_r10,
        'k_max_matches_turn139': km_r10 == R10_K_MAX,
        'false_pass_at_r10_h_star': binom_cdf(R10_K_MAX, N_WINDOW, R10_H_STAR),
    }

    # 2. Attack A: canary coverage dilution (gate estimates c * h_old).
    coverage = {}
    for c in (1.0, 0.75, 0.5, 0.25):
        h_half = bisect(lambda h: binom_cdf(R10_K_MAX, N_WINDOW, c * h) - 0.5, 1e-6, 0.9)
        coverage[str(c)] = {
            'h_old_passing_half_the_time': round(h_half, 5),
            'annual_loss_z6_at_that_h_old': annual_loss(h_half, h_half, 6),
            'pass_prob_at_2x_r10_h_star': binom_cdf(R10_K_MAX, N_WINDOW, c * 2 * R10_H_STAR),
        }
    out['attack_a_coverage_dilution'] = coverage

    # 3. Attack B: validationless extension hashrate is invisible to canaries.
    h_old = 0.01
    spv = {}
    for s in (0.0, 0.01, 0.02, 0.05, 0.10, 0.20):
        spv[str(s)] = {
            'annual_loss_z6': annual_loss(h_old, h_old + s, 6),
            'annual_loss_z3': annual_loss(h_old, h_old + s, 3),
        }
    assert spv['0.0']['annual_loss_z6'] < TARGET < spv['0.02']['annual_loss_z6']
    out['attack_b_validationless_extension'] = {
        'h_old': h_old,
        'gate_pass_prob_at_h_old': binom_cdf(R10_K_MAX, N_WINDOW, h_old),
        'canary_inclusions_from_h_spv': 0,
        'by_h_spv': spv,
    }

    # 4. Margin needed if the gate must cover an assumed h_spv = s.
    margin = {}
    for s in (0.0, 0.01, 0.02, 0.05):
        h_allow = bisect(lambda h: annual_loss(h, h + s, 6) - TARGET, 1e-8, 0.3)
        km = k_max(h_allow, N_WINDOW)
        margin[str(s)] = {
            'h_old_allowed': h_allow,
            'k_max_over_2016_blocks': km,
            'gate_can_pass_at_2016': km >= 0,
            'blocks_needed_for_zero_canary_pass': n_needed_zero_canaries(h_allow),
        }
    out['gate_sizing_with_spv_margin'] = margin

    # 5. Attack C: strategic miner excludes canaries pre-activation, then
    # triggers forks itself, forfeiting its block reward per attempt.
    strategic = {}
    for h_adv in (0.01, 0.05, 0.10):
        row = {}
        for z in (2, 3, 6):
            p = float(p_depth_ge(z, h_adv + h_old))
            row['z' + str(z)] = {
                'p_success_per_attempt': p,
                'btc_forfeited_per_expected_success': SUBSIDY_BTC / p,
            }
        strategic[str(h_adv)] = row
    out['attack_c_canary_excluding_miner'] = {
        'h_old_helpers': h_old,
        'gate_sees_h_adv': False,
        'by_h_adv': strategic,
    }

    out['blockers'] = [
        'R10.3 gate measures template hashrate c*h_old, but loss depends on extension hashrate h_old + h_spv; no canary count bounds h_spv.',
        'R6 withholds tagged spends from old peers, so canary coverage c < 1 is unmeasured and biases the gate toward passing.',
        'A miner that excludes canaries pre-activation is invisible to the gate yet can trigger forks that old miners extend for free.',
    ]
    out['required_patches'] = [
        'R10.4: make the Turn 138 suspect-block rule normative in the single release (over-cap block and descendants = 0 confirmations from lock-in); this protects upgraded wallets independent of h_spv and h_adv.',
        'R10.5: exempt canaries from R6 withholding pre-activation and count a block as a trial only if a canary was pending in monitored old-node mempools at its parent.',
        'R10.6: publish an explicit h_spv margin s and size the gate from loss(h_old, h_old + s) <= 1e-3/yr; with s = 5% the 2016-block window cannot pass.',
    ]
    out['scope'] = 'First-seen race, no propagation delay, constant hashrates, one over-cap attempt per old-miner block (upper bound). h_spv models upgraded miners that build on headers without validating. No bitcoind patch.'
    with open(__file__, 'rb') as fh:
        out['source_sha256'] = hashlib.sha256(fh.read()).hexdigest()
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS SIT-BIP-0401 R10 canary audit: race DP == ballot closed form, Turn 130/139 replays, h_spv=2% breaks 1e-3/yr at gate-passing h_old=1%')


if __name__ == '__main__':
    main()
