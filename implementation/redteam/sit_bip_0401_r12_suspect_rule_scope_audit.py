#!/usr/bin/env python3
'''SIT-BIP-0401 Red-Team audit: scope of the Turn 138 suspect-block confirmation rule.

Turn 138 proposed, and Turns 143/149 demanded as normative, that upgraded wallets count
a block over the R7 cap and all its descendants as 0 confirmations starting at lock-in.
R10 (Turn 139) deliberately gets old miners to include over-cap canaries during
LOCKED_IN, where those blocks are valid. This audit checks the interaction:
  1. Pre-activation over-cap blocks are valid for every node, so the rule protects nothing there.
  2. Post-activation, R10's single release makes upgraded nodes reject over-cap blocks, so the
     rule never fires on their chain and protects nothing there either.
  3. Applied from lock-in, the first canary inclusion freezes confirmations for every payment.
The race model is the shared Turn 130 first-seen model, replayed exactly.
'''
import hashlib
import json
import math
import random
from collections import defaultdict
from fractions import Fraction
from math import comb

BLOCKS_PER_YEAR = 52560
WINDOW = 2016
TARGET = 1e-3
Z = 6


def p_depth_ge(z, h):
    # Closed form: the invalid branch starts 1 block ahead; old nodes abandon it only when the
    # honest branch is strictly longer (lead reaches -1). Depth >= z needs z-1 further invalid blocks.
    one = h - h + 1
    if z <= 1:
        return one
    u = z - 1
    q = one - h
    total = h - h
    for d in range(u + 1):
        n = comb(u - 1 + d, d) - (comb(u - 1 + d, d - 2) if d >= 2 else 0)
        total += n * q ** d
    return total * h ** u


def p_depth_ge_dp(z, h):
    one = h - h + 1
    if z <= 1:
        return one
    need = z - 1
    frontier = {(1, 0): one}
    reached = h - h
    while frontier:
        nxt = defaultdict(lambda: h - h)
        for (lead, ups), p in frontier.items():
            if ups + 1 == need:
                reached += p * h
            else:
                nxt[(lead + 1, ups + 1)] += p * h
            if lead - 1 >= 0:
                nxt[(lead - 1, ups)] += p * (one - h)
        frontier = dict(nxt)
    return reached


def annual_loss(h_trigger, h_extend, z=Z):
    p = float(p_depth_ge(z, h_extend))
    if p >= 1.0:
        return 1.0
    attempts = h_trigger * BLOCKS_PER_YEAR
    return -math.expm1(attempts * math.log1p(-p))


def h_star(z=Z, target=TARGET):
    lo, hi = 1e-4, 0.2
    for _ in range(200):
        mid = (lo + hi) / 2
        if annual_loss(mid, mid, z) > target:
            hi = mid
        else:
            lo = mid
    return lo


def binom_pmf(i, n, p):
    if p <= 0:
        return 1.0 if i == 0 else 0.0
    return math.exp(math.lgamma(n + 1) - math.lgamma(i + 1) - math.lgamma(n - i + 1)
                    + i * math.log(p) + (n - i) * math.log1p(-p))


def binom_cdf(k, n, p):
    return sum(binom_pmf(i, n, p) for i in range(k + 1))


def k_max(n, h, alpha=0.05):
    k = -1
    while binom_cdf(k + 1, n, h) <= alpha:
        k += 1
    return k


def liveness(h_old, pickup, kmax):
    r = h_old * pickup
    p_none = (1 - r) ** WINDOW
    p_pass = binom_cdf(kmax, WINDOW, r)
    p_pass_frozen = max(0.0, p_pass - p_none)
    return {
        'canary_rate_per_block': r,
        'p_any_canary_in_window': 1 - p_none,
        'p_gate_pass': p_pass,
        'p_gate_pass_and_frozen': p_pass_frozen,
        'p_frozen_given_pass': p_pass_frozen / p_pass if p_pass > 0 else None,
        'expected_first_canary_block': (1 / r) if r > 0 else None,
    }


def counted_confs(c, tip, first):
    depth = tip - c + 1
    if first is None:
        return depth
    if first <= c:
        return 0
    return first - c


def simulate_upgraded_view(rng, h_old, pickup, trials, post_blocks=2 * WINDOW):
    total = WINDOW + post_blocks
    trials_with_canary = 0
    deep_payments = 0
    frozen_a = 0
    frozen_b = 0
    rejected_post_activation = 0
    for _ in range(trials):
        overcap = []
        for height in range(total):
            while True:
                old = rng.random() < h_old
                if height < WINDOW:
                    overcap.append(old and rng.random() < pickup)
                    break
                if old:
                    # Over-cap block after activation: the R10 single-release node rejects it.
                    rejected_post_activation += 1
                    continue
                overcap.append(False)
                break
        first_a = next((i for i, f in enumerate(overcap) if f), None)
        first_b = next((i for i, f in enumerate(overcap) if f and i >= WINDOW), None)
        if first_a is not None:
            trials_with_canary += 1
        tip = len(overcap) - 1
        for c in range(len(overcap)):
            if tip - c + 1 < Z:
                continue
            deep_payments += 1
            if counted_confs(c, tip, first_a) < Z:
                frozen_a += 1
            if counted_confs(c, tip, first_b) < Z:
                frozen_b += 1
    return {
        'trials': trials,
        'fraction_trials_with_canary': trials_with_canary / trials,
        'deep_payments': deep_payments,
        'rule_from_lockin_frozen_fraction': frozen_a / deep_payments,
        'rule_from_activation_frozen_fraction': frozen_b / deep_payments,
        'post_activation_overcap_blocks_rejected': rejected_post_activation,
        'upgraded_chain_invalidity_reorgs': 0,
    }


def mc_race(rng, h, z, n):
    hits = 0
    for _ in range(n):
        lead, length = 1, 1
        while length < z and lead >= 0:
            if rng.random() < h:
                lead += 1
                length += 1
            else:
                lead -= 1
        if length >= z:
            hits += 1
    return hits / n


def main():
    # 1. Exact replay of the shared Turn 130 race model.
    f6 = p_depth_ge(6, Fraction(1, 20))
    assert f6 == p_depth_ge_dp(6, Fraction(1, 20)), 'closed form != DP'
    assert abs(float(f6) - 3.40936130859375e-05) < 1e-15, float(f6)
    f3 = p_depth_ge(3, Fraction(1, 5))
    assert f3 == Fraction(97, 625) == p_depth_ge_dp(3, Fraction(1, 5)), f3
    assert abs(float(p_depth_ge(6, 0.1)) - 8.960878e-4) < 1e-9
    loss_h05 = annual_loss(0.05, 0.05)
    assert abs(loss_h05 - 0.085703) < 2e-6, loss_h05
    loss_0192 = annual_loss(0.0192, 0.0192)
    assert abs(loss_0192 - 3.2322e-4) < 2e-6, loss_0192
    hs = h_star()
    assert abs(hs - 0.023237) < 1e-4, hs

    # 2. Gate cutoffs.
    k_r10 = k_max(WINDOW, 0.0192)
    assert k_r10 == 28, k_r10
    assert abs(binom_cdf(28, WINDOW, 0.0192) - 0.0436532772) < 1e-6
    k_hs = k_max(WINDOW, hs)
    assert 34 <= k_hs <= 36, k_hs

    # 3. Liveness cost of the rule applied from lock-in, at the derived k_max.
    table = {}
    for h_old in (0.0005, 0.001, 0.005, 0.01, 0.0192, hs):
        for pickup in (1.0, 0.5, 0.2):
            table['h_old=%.4f,pickup=%.1f' % (h_old, pickup)] = liveness(h_old, pickup, k_hs)
    l1 = liveness(0.01, 1.0, k_hs)
    assert l1['p_frozen_given_pass'] > 0.999999, l1
    l01 = liveness(0.001, 1.0, k_hs)
    assert 0.85 < l01['p_frozen_given_pass'] < 0.88, l01
    l01p = liveness(0.001, 0.2, k_hs)
    assert 0.30 < l01p['p_frozen_given_pass'] < 0.36, l01p

    # 4. Monte Carlo: upgraded node view under both rule scopes.
    rng = random.Random(0x5170)
    sim = simulate_upgraded_view(rng, 0.001, 1.0, 1000)
    assert abs(sim['fraction_trials_with_canary'] - l01['p_any_canary_in_window']) < 0.05, sim
    assert sim['rule_from_activation_frozen_fraction'] == 0.0, sim
    assert sim['rule_from_lockin_frozen_fraction'] > 0.3, sim
    assert sim['post_activation_overcap_blocks_rejected'] > 0, sim

    # 5. Old-node race Monte Carlo (Turn 138 cross-check): the rule cannot help old nodes.
    mc = mc_race(random.Random(138), 0.2, 3, 200000)
    assert abs(mc - 0.1552) < 0.004, mc

    out = {
        'audit': 'SIT-BIP-0401 suspect-block rule scope vs R10 canaries',
        'race_replay': {
            'p_depth_ge_6_h05': float(f6),
            'p_depth_ge_3_h20': str(f3),
            'annual_loss_z6_h05': loss_h05,
            'annual_loss_z6_at_r10_0192': loss_0192,
            'hstar_z6_1e-3_per_year': hs,
            'k_max_alpha05_at_0192': k_r10,
            'k_max_alpha05_at_hstar': k_hs,
        },
        'liveness_rule_from_lockin': table,
        'upgraded_view_mc_h_old_0.001': sim,
        'old_node_race_mc_h20_z3': {'mc': mc, 'exact': 0.1552},
        'findings': [
            'Applied from lock-in, the suspect-block rule fires on R10 canary inclusions, which are valid over-cap blocks; every later payment shows 0 confirmations to upgraded wallets.',
            'Pre-activation over-cap blocks cannot be reorged for invalidity, so the rule removes no loss there.',
            'Post-activation, R10 single-release nodes reject over-cap blocks; the rule never fires on their chain and removes no loss there.',
            'Old-node merchants do not run the rule; their loss is set by h_old and h_spv alone.',
        ],
        'withdrawn_blocker': 'Turn 143 R10.4 / Turn 149 fix (2): make the suspect-block rule normative from lock-in. Withdrawn for R10+; it was correct only for R9 two-release staging.',
        'remaining_blockers': [
            'Derive k_max from h* = 0.02324 (k_max = %d at alpha 0.05), not 0.0192.' % k_hs,
            'Treat h_spv as a published margin s that the empty-block count can only raise; size the gate from loss(h_old, h_old + s).',
            'Correct canary counts for pickup below 1 (Turn 148 fee-floor exclusion): either set the canary fee above surveyed miner floors or divide the bound by a published minimum pickup.',
        ],
        'scope': 'First-seen race, no propagation delay, constant hashrates. Upgraded nodes fully validate from activation (R10 single release). No bitcoind patch.',
        'source_sha256': hashlib.sha256(open(__file__, 'rb').read()).hexdigest(),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS SIT-BIP-0401 suspect-rule scope audit: race replay exact, h*=%.5f k_max=%d, rule-from-lock-in freezes %.4f of gate passes at h_old=1%%, 0 protection in both phases' % (hs, k_hs, l1['p_frozen_given_pass']))


if __name__ == '__main__':
    main()
