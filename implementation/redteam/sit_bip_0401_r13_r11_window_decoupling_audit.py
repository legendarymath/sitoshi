#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0401 R11 retry (Turn 151).

R11 infers validationless (header-first) hashrate from the coinbase-only block
share x = h_spv * (1 - exp(-w/600)) and uses U_k + U_x as the extension share in
the Turn 130 reorg race. This audit shows:
  A. The empty-block window (template latency) and the invalid-chain extension
     window (validation latency) are different quantities. A header-trusting pool
     has w_template ~ 2 s but w_validate = infinity, so it is nearly invisible to c
     while extending the invalid chain with its full share.
  B. Canary inclusion count k undercounts old miners whose fee floor exceeds the
     canary feerate (Turn 148). Patch: count blocks whose cheapest non-coinbase tx
     pays more than the canary feerate as worst-case inclusions.
  C. With h_spv as a published margin s (raised, never lowered, by c), the largest
     s that can pass at z=6 in one 2016-block window, and the z merchants need for
     larger s.
Model scope: first-seen race, no propagation delay, constant hashrates, one
over-cap attempt per non-enforcing template block (upper bound), k and c treated as
independent binomials. No bitcoind patch.
'''
import hashlib
import json
import math
from fractions import Fraction
from functools import lru_cache

YEAR = 52560
N = 2016
ALPHA = 0.025
TARGET = 1e-3
Z = 6


def catalan(n):
    return math.comb(2 * n, n) // (n + 1)


def p_depth_ge(z, h):
    # Invalid lead starts at 1 and is absorbed at -1; depth = 1 + number of ups.
    # P(exactly k ups) = Catalan(k+1) h^k q^(k+2).
    if h >= 0.5:
        return 1.0
    q = 1 - h
    terms = [catalan(k + 1) * h ** k * q ** (k + 2) for k in range(z - 1)]
    if isinstance(h, Fraction):
        return 1 - sum(terms)
    return max(0.0, 1.0 - math.fsum(terms))


def dp_exact(z, h):
    q = 1 - h

    @lru_cache(None)
    def f(lead, need):
        if need == 0:
            return Fraction(1)
        if lead < 0:
            return Fraction(0)
        return h * f(lead + 1, need - 1) + q * f(lead - 1, need)

    return f(1, z - 1)


def annual(att, ext, z=Z):
    p = p_depth_ge(z, ext)
    if p >= 1:
        return 1.0
    if att <= 0 or p <= 0:
        return 0.0
    return -math.expm1(YEAR * att * math.log1p(-p))


def logpmf(i, n, p):
    if p <= 0:
        return 0.0 if i == 0 else float('-inf')
    if p >= 1:
        return 0.0 if i == n else float('-inf')
    return (math.lgamma(n + 1) - math.lgamma(i + 1) - math.lgamma(n - i + 1)
            + i * math.log(p) + (n - i) * math.log1p(-p))


def cdf(k, n, p):
    if k < 0:
        return 0.0
    if k >= n:
        return 1.0
    return min(1.0, math.fsum(math.exp(logpmf(i, n, p)) for i in range(k + 1)))


@lru_cache(None)
def cp_upper(k, n=N, alpha=ALPHA):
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


def r11_pass(k, c):
    u = cp_upper(k)
    return annual(u, u + cp_upper(c)) <= TARGET


def cmax_for(k):
    if not r11_pass(k, 0):
        return -1
    c = 0
    while r11_pass(k, c + 1):
        c += 1
    return c


def bisect_root(fn, lo, hi, it=200):
    for _ in range(it):
        mid = (lo + hi) / 2
        if fn(mid) > 0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


def rel_close(a, b, tol):
    return abs(a - b) <= tol * abs(b)


def main():
    # ---- Replays of the shared Turn 130/134/139/143 race model ----
    replays = {
        'p_depth_ge6_h05': p_depth_ge(6, 0.05),
        'p_depth_ge3_h20_exact': str(p_depth_ge(3, Fraction(1, 5))),
        'annual_h01': annual(0.01, 0.01),
        'annual_h05': annual(0.05, 0.05),
        'annual_h01_spv02': annual(0.01, 0.03),
        'annual_h01_spv10': annual(0.01, 0.11),
    }
    assert p_depth_ge(3, Fraction(1, 5)) == Fraction(97, 625)
    assert dp_exact(3, Fraction(1, 5)) == Fraction(97, 625)
    assert dp_exact(6, Fraction(1, 20)) == p_depth_ge(6, Fraction(1, 20))
    assert rel_close(replays['p_depth_ge6_h05'], 3.409361308593747e-05, 1e-6)
    assert rel_close(replays['annual_h01'], 6.681740594813745e-06, 1e-4)
    assert rel_close(replays['annual_h05'], 0.085702750916865, 1e-4)
    assert rel_close(replays['annual_h01_spv02'], 0.0015037607636216846, 1e-4)
    assert rel_close(replays['annual_h01_spv10'], 0.517699148111373, 1e-4)
    hstar = bisect_root(lambda h: annual(h, h) - TARGET, 0.001, 0.2)
    assert abs(hstar - 0.023237309826093025) < 1e-6, hstar
    replays['hstar_z6'] = hstar

    # ---- Replay R11 gate (Turn 151 printed k_max=30 at c=0, c_max=58 at k=0) ----
    kmax = -1
    while r11_pass(kmax + 1, 0):
        kmax += 1
    table = [cmax_for(k) for k in range(kmax + 1)]
    assert all(table[i] >= table[i + 1] for i in range(len(table) - 1))
    assert 28 <= kmax <= 32, kmax
    assert 55 <= table[0] <= 61, table[0]
    r11_replay = {'k_max_c0': kmax, 'c_max_k0': table[0],
                  'matches_turn151': kmax == 30 and table[0] == 58,
                  'cmax_by_k': table}

    def p_pass(pk, pc):
        return math.fsum(math.exp(logpmf(k, N, pk)) * cdf(table[k], N, pc)
                         for k in range(len(table)))

    def x_share(h_spv, w):
        return h_spv * (1 - math.exp(-w / 600.0))

    # ---- Attack A: template window != validation window ----
    attack_a = []
    for h_spv in (0.02, 0.05, 0.10):
        for w_val in (None, 60.0):
            x = x_share(h_spv, 2.0)
            ext = h_spv if w_val is None else x_share(h_spv, w_val)
            attack_a.append({
                'h_old': 0.01, 'h_spv': h_spv, 'w_template_s': 2.0,
                'w_validate_s': 'inf' if w_val is None else w_val,
                'empty_share_x': x, 'expected_empty_blocks_2016': N * x,
                'r11_gate_pass_prob': p_pass(0.01, x),
                'r11_modeled_loss_per_yr': annual(0.01, 0.01 + x),
                'true_loss_per_yr': annual(0.01, 0.01 + ext),
            })
    big = [r for r in attack_a if r['h_spv'] == 0.10 and r['w_validate_s'] == 'inf'][0]
    small = [r for r in attack_a if r['h_spv'] == 0.02 and r['w_validate_s'] == 'inf'][0]
    assert big['r11_gate_pass_prob'] > 0.9 and big['true_loss_per_yr'] > 0.5
    assert big['r11_modeled_loss_per_yr'] < TARGET
    assert small['r11_gate_pass_prob'] > 0.9 and small['true_loss_per_yr'] > TARGET

    # ---- Attack B: fee-floor pickup bias and the non-trial-block patch ----
    h_true = 0.03
    attack_b = []
    for pickup in (1.0, 0.5, 0.4, 1.0 / 3.0):
        attack_b.append({'h_old_true': h_true, 'pickup': pickup,
                         'r11_gate_pass_prob': p_pass(h_true * pickup, 0.0),
                         'true_loss_per_yr': annual(h_true, h_true)})
    b04 = [r for r in attack_b if abs(r['pickup'] - 0.4) < 1e-12][0]
    assert b04['r11_gate_pass_prob'] > 0.5 and b04['true_loss_per_yr'] > TARGET
    fixed_attack = p_pass(h_true, 0.0)
    assert fixed_attack < 0.01, fixed_attack
    liveness = {}
    for psi in (0.0, 0.005):
        share = 0.005 + psi * (1 - 0.005)
        liveness['honest_h_old_0.005_psi_%s' % psi] = p_pass(share, 0.0)
    assert all(v > 0.9 for v in liveness.values()), liveness

    # ---- Attack C / patch: published margin s ----
    u0 = cp_upper(0)
    s_max = bisect_root(lambda s: annual(u0, u0 + s) - TARGET, 0.0, 0.3)
    assert 0.02 < s_max < 0.05, s_max
    z_req = {}
    for s in (0.02, 0.05, 0.10, 0.15):
        z_k0 = next((z for z in range(6, 81) if annual(u0, u0 + s, z) <= TARGET), None)
        z_h01 = next((z for z in range(6, 81) if annual(0.01, 0.01 + s, z) <= TARGET), None)
        z_req['s=%s' % s] = {'z_at_k0_bound': z_k0, 'z_at_true_h_old_0.01': z_h01}

    out = {
        'audit': 'SIT-BIP-0401 R11 retry (Turn 151) window-decoupling and pickup audit',
        'replays': replays,
        'r11_gate_replay': r11_replay,
        'attack_a_window_decoupling': attack_a,
        'attack_b_fee_floor': {
            'rows': attack_b,
            'patched_nontrial_blocks_count_as_inclusions_pass_prob': fixed_attack,
            'patched_liveness_pass_prob': liveness,
        },
        'margin_patch': {'cp_upper_k0': u0, 's_max_passable_z6_one_window': s_max,
                         'z_required': z_req},
        'required_patches': [
            'R11.a: w_validate is unobservable before activation. Treat h_spv as a published margin s; the coinbase-only count c may raise the extension share (use max(s, U_c)) but never lower it below s.',
            'R11.b: a block whose cheapest non-coinbase transaction pays more than the canary feerate is not a canary trial; count it as a worst-case inclusion in k (sound under Turn 148 fee floors; set canary feerate above observed block minimums to keep liveness).',
            'R11.c: if the council wants s above s_max at z=6, publish the larger confirmation depth z from margin_patch.z_required instead of claiming z=6.'
        ],
        'scope': 'First-seen race, no propagation delay, constant hashrates, one attempt per non-enforcing template block (upper bound), independent binomial k and c. Window decoupling is a protocol argument (header trust as in July 2015), not a mainnet measurement. No bitcoind patch.',
        'source_sha256': hashlib.sha256(open(__file__, 'rb').read()).hexdigest(),
    }
    print(json.dumps(out, indent=1, default=str))
    print('PASS SIT-BIP-0401 R11-retry audit: replay k_max=%d c_max=%d; 10%% header-trusting pool pass=%.3f loss=%.3f/yr; pickup0.4 pass=%.3f loss=%.2e/yr; patched pass=%.2e; s_max=%.4f'
          % (kmax, table[0], big['r11_gate_pass_prob'], big['true_loss_per_yr'],
             b04['r11_gate_pass_prob'], b04['true_loss_per_yr'], fixed_attack, s_max))


if __name__ == '__main__':
    main()
