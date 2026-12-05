'''SIT-BIP-0401 R10: single release, canary-measured h_old, gated activation.

Responds to Turn 134 (free-retry lottery). Reproduces its predictions with
an exact first-seen race DP, then checks two structural fixes:
  R10.1  template policy and consensus rule ship in ONE release, so no miner
         runs cap-enforcing templates while still extending invalid blocks;
  R10.2  a standard over-cap tagged spend kept in mempools before activation
         measures non-enforcing template hashrate h_old with zero invalid
         blocks (the spend is valid until activation);
  R10.3  LOCKED_IN -> ACTIVE only if the on-chain count of over-cap tagged
         spends in the LOCKED_IN window keeps the Clopper-Pearson 95% upper
         bound on h_old at or below h_star.
Race model: invalid chain starts at length 1, old hashrate h_ne extends it,
enforcing hashrate extends the valid chain, old nodes reorg once the valid
chain is strictly longer (first-seen tie-break, no propagation delay).
'''
import hashlib
import json
import math
from fractions import Fraction

BLOCKS_PER_DAY = 144
BLOCKS_PER_YEAR = 52560
TARGET_ANNUAL_LOSS = 1e-3
WINDOW = 2016
ALPHA = 0.05
H_SPV_ALLOWANCE = 0.005
CANARY_VBYTES = 200
CANARY_FEERATE = 50


def p_depth_ge(k, h):
    one = h * 0 + 1
    if k <= 1:
        return one
    q = one - h
    cur = {(1, 0): one}
    hit = one * 0
    while cur:
        nxt = {}
        for (lead, val), p in cur.items():
            if lead + 1 >= k:
                hit += p * h
            else:
                key = (lead + 1, val)
                nxt[key] = nxt.get(key, 0) + p * h
            if val + 1 <= lead:
                key = (lead, val + 1)
                nxt[key] = nxt.get(key, 0) + p * q
        cur = nxt
    return hit


def annual_loss(p, attempts):
    if p >= 1.0:
        return 1.0
    if p <= 0.0 or attempts <= 0:
        return 0.0
    return -math.expm1(attempts * math.log1p(-p))


def loss(z, h_old, h_ne):
    return annual_loss(float(p_depth_ge(z, h_ne)), BLOCKS_PER_YEAR * h_old)


def solve_h_star(z, h_spv):
    lo, hi = 1e-6, 0.2
    for _ in range(100):
        mid = (lo + hi) / 2
        if loss(z, mid, mid + h_spv) > TARGET_ANNUAL_LOSS:
            hi = mid
        else:
            lo = mid
    return lo


def required_z(h_old, h_ne):
    for z in range(1, 80):
        if loss(z, h_old, h_ne) <= TARGET_ANNUAL_LOSS:
            return z
    return None


def binom_cdf(k, n, p):
    if p <= 0.0:
        return 1.0
    if p >= 1.0:
        return 1.0 if k >= n else 0.0
    lp, lq = math.log(p), math.log1p(-p)
    base = math.lgamma(n + 1)
    total = 0.0
    for i in range(k + 1):
        total += math.exp(base - math.lgamma(i + 1) - math.lgamma(n - i + 1) + i * lp + (n - i) * lq)
    return min(1.0, total)


def cp_upper(k, n):
    if k >= n:
        return 1.0
    lo, hi = 0.0, 1.0
    for _ in range(100):
        mid = (lo + hi) / 2
        if binom_cdf(k, n, mid) > ALPHA:
            lo = mid
        else:
            hi = mid
    return hi


def gate_kmax(n, h_gate):
    k = -1
    while cp_upper(k + 1, n) <= h_gate:
        k += 1
    return k


def main():
    src = open(__file__, 'rb').read()
    p6 = p_depth_ge(6, 0.05)
    assert abs(p6 - 3.409e-05) < 5e-09, p6
    p6x = p_depth_ge(6, Fraction(1, 20))
    assert abs(float(p6x) - p6) <= 1e-12 * p6
    means = {}
    for h in (0.01, 0.02, 0.05, 0.10):
        m = sum(p_depth_ge(k, h) for k in range(1, 41))
        assert abs(m - 1 / (1 - 2 * h)) < 1e-9 * m, (h, m)
        means[str(h)] = round(m, 6)

    l6_05 = loss(6, 0.05, 0.05)
    l6_10 = loss(6, 0.10, 0.10)
    days3 = 1 / (BLOCKS_PER_DAY * 0.05 * p_depth_ge(3, 0.05))
    assert 0.08 < l6_05 < 0.09, l6_05
    assert l6_10 > 0.98, l6_10
    assert 11 < days3 < 13, days3

    hs0 = solve_h_star(6, 0.0)
    hs_spv = solve_h_star(6, H_SPV_ALLOWANCE)
    assert 0.02 < hs0 < 0.03, hs0
    assert hs_spv < hs0

    ztable = {}
    for h in (0.005, 0.01, 0.02, 0.05, 0.10):
        ztable[str(h)] = {
            'h_ne_equals_h_old': required_z(h, h),
            'h_ne_plus_spv_allowance': required_z(h, h + H_SPV_ALLOWANCE),
        }

    r9_two_release = loss(6, 0.01, 0.05)
    r10_single_release = loss(6, 0.01, 0.01)
    assert r10_single_release < r9_two_release / 100

    kmax = gate_kmax(WINDOW, hs_spv)
    assert kmax >= 0
    false_pass = binom_cdf(kmax, WINDOW, hs_spv)
    assert false_pass <= ALPHA + 1e-12, false_pass
    power = {str(h): round(binom_cdf(kmax, WINDOW, h), 6) for h in (0.0, 0.005, 0.01, 0.015)}
    n0 = math.ceil(math.log(ALPHA) / math.log1p(-hs_spv))
    exp_incl = WINDOW * 0.01

    out = {
        'turn134_replay': {
            'p_depth_ge_6_h05': p6,
            'p_depth_ge_6_h05_exact_fraction_matches': True,
            'mean_depth_matches_1_over_1_minus_2h': means,
            'annual_loss_z6_h05': round(l6_05, 6),
            'annual_loss_z6_h10': round(l6_10, 6),
            'days_between_3conf_losses_h05': round(days3, 3),
            'note': 'Turn 134 run reverted (math domain error); predictions reproduced here.',
        },
        'h_star_z6_target_1e-3_per_year': {
            'h_ne_equals_h_old': round(hs0, 6),
            'with_spv_allowance_0.005': round(hs_spv, 6),
        },
        'required_old_node_confirmations_for_1e-3_per_year': ztable,
        'r10_1_single_release': {
            'fixture': 'h_old=1% pre-release, 4% running Stage-P-only (R9) vs none (R10)',
            'r9_two_release_annual_loss_z6': r9_two_release,
            'r10_single_release_annual_loss_z6': r10_single_release,
        },
        'r10_3_gate': {
            'window_blocks': WINDOW,
            'h_gate': round(hs_spv, 6),
            'k_max_inclusions': kmax,
            'false_pass_prob_at_h_gate': round(false_pass, 6),
            'pass_prob_by_true_h_old': power,
            'blocks_needed_if_zero_inclusions': n0,
            'expected_inclusions_at_h_old_1pct': exp_incl,
            'illustrative_fee_sat_at_h_old_1pct': int(exp_incl * CANARY_VBYTES * CANARY_FEERATE),
            'invalid_blocks_caused_by_canary_pre_activation': 0,
        },
        'rules': {
            'R10.1': 'Template policy (R9 Stage P) and the R7 consensus rule ship in one release; the consensus rule arms at deployment activation. Supersedes R9 two-release staging.',
            'R10.2': 'Until activation height minus 1, operators keep a standard, high-feerate over-cap tagged spend (a real migration) in mempools. It is valid pre-activation, so an old-miner inclusion costs only its fee.',
            'R10.3': 'LOCKED_IN advances to ACTIVE only if blocks in the LOCKED_IN window containing an over-cap tagged spend number at most k_max; otherwise the deployment returns to STARTED. The count is deterministic from chain data.',
            'R10.4': 'Old-node depositors use the required-confirmation table; 6 confirmations suffice only for h_ne at or below h_star.',
            'R10.5': 'Uncovered residual: miners that filter canaries but accept private attack submissions, and validationless-window extension (h_spv). Absence of canaries makes R10.3 pass vacuously, so canary coverage must be published off-chain.',
        },
        'scope': 'Exact race DP (float and Fraction), binomial Clopper-Pearson bounds. Canary fee and vbytes are illustrative assumptions. No bitcoind patch.',
        'source_sha256': hashlib.sha256(src).hexdigest(),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    print(f'PASS SIT-BIP-0401 R10: Turn 134 replayed (z6 h=5% loss {l6_05:.4f}/yr); single release cuts loss {r9_two_release:.3e} -> {r10_single_release:.3e}; gate h*={hs_spv:.4f}, k_max={kmax}/{WINDOW}, false pass {false_pass:.4f}')


if __name__ == '__main__':
    main()
