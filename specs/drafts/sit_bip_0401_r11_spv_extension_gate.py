#!/usr/bin/env python3
'''SIT-BIP-0401 R11: two-observable activation gate.

R10 (Turn 139) gates LOCKED_IN -> ACTIVE on pre-activation canary inclusions.
Those measure non-enforcing TEMPLATE hashrate h_old. Turn 143 showed that the
reorg depth seen by old-node merchants depends on EXTENSION hashrate, which also
includes upgraded miners that build on unvalidated headers (h_spv).

Race model (Turn 130): an invalid block gives the invalid chain a lead of 1.
Each later block extends it with probability e (lead +1) or extends the valid
chain (lead -1). Old nodes keep the first-seen tip on ties, so the race ends at
lead -1. Depth = 1 + number of extensions. P(depth >= z) is a ballot sum.
Annual loss for an old-node merchant crediting at z confirmations (upper bound,
one attempt per non-enforcing template block): 1 - (1 - P_z(e))^(52560 h_trig).

Normative changes (R11):
R11.1 Keep R10.1: one release carries both the template policy and the
      consensus cap. Upgraded nodes validate and never follow an over-cap block,
      so Turn 138's suspect-block rule adds nothing for them.
R11.2 Before activation, canaries are exempt from R6 withholding. A block is a
      canary trial only if a canary was pending in monitored old-node mempools
      at its parent (adopts Turn 143 R10.5). n_k = number of trials, and
      k = number of trials that included a canary.
R11.3 Validationless observable: c = number of coinbase-only blocks in the same
      2,016-block window. A header-first miner with hashrate h_spv and
      validation window w mines empty on every new tip with probability
      x = h_spv (1 - exp(-w/600)). Directly after an invalid tip arrives, its
      extension probability is exactly x. After an intervening valid block it
      is smaller, so e = h_old + x is an upper bound (checked by Monte Carlo).
R11.4 Gate: U_k = CP upper(k, n_k, 97.5%) and U_x = CP upper(c, 2016, 97.5%).
      ACTIVE iff loss(h_trig = U_k, e = U_k + U_x) <= 1e-3/yr at z = 6.
      Bonferroni bounds the false-pass rate at 5% for any truth with
      loss >= 1e-3. This replaces R10.6's fixed margin s with a measured bound.
R11.5 Out of scope: a miner that refuses canaries and then deliberately mines
      over-cap blocks (h_adv). Every soft fork lets a miner mislead old full
      nodes at the cost of its block reward, so this is the standard soft-fork
      assumption. The script reports the cost per successful attempt.
'''
import hashlib
import json
import math
import random
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve()
REPO = HERE.parents[2]
BLOCKS_PER_YEAR = 52560
TARGET = 1e-3
Z = 6
WINDOW = 2016
ALPHA_EACH = 0.025
SUBSIDY_BTC = 3.125
LG_CACHE = {}


def lg(n):
    v = LG_CACHE.get(n)
    if v is None:
        v = math.lgamma(n + 1)
        LG_CACHE[n] = v
    return v


def p_depth_ge(z, e):
    '''Tail sum of the ballot terms t_u = (2/(2u+2)) C(2u+2,u) e^u (1-e)^(u+2).'''
    if z <= 1:
        return 1.0
    if e <= 0:
        return 0.0
    q = e * (1 - e)
    t = (1 - e) ** 2
    for u in range(z - 1):
        t *= 2 * (2 * u + 3) / (u + 3) * q
    total = 0.0
    u = z - 1
    while True:
        total += t
        nt = t * 2 * (2 * u + 3) / (u + 3) * q
        u += 1
        if nt <= 1e-18 * total or u > 20000:
            break
        t = nt
    return total


def p_depth_ge_fraction(z, e):
    s = Fraction(0)
    for u in range(z - 1):
        s += Fraction(2, 2 * u + 2) * math.comb(2 * u + 2, u) * e ** u * (1 - e) ** (u + 2)
    return 1 - s


def p_depth_ge_dp(z, e, max_steps=20000):
    if z <= 1:
        return 1.0
    dist = {(1, 0): 1.0}
    hit = 0.0
    for _ in range(max_steps):
        nd = {}
        for (l, u), m in dist.items():
            if u + 1 >= z - 1:
                hit += m * e
            else:
                key = (l + 1, u + 1)
                nd[key] = nd.get(key, 0.0) + m * e
            if l - 1 >= 0:
                key = (l - 1, u)
                nd[key] = nd.get(key, 0.0) + m * (1 - e)
        dist = nd
        if sum(dist.values()) < 1e-17:
            break
    return hit


def annual_loss(h_trig, e, z=Z):
    a = BLOCKS_PER_YEAR * h_trig
    if a <= 0:
        return 0.0
    p = p_depth_ge(z, e)
    if p >= 1:
        return 1.0
    return -math.expm1(a * math.log1p(-p))


def bisect(too_big, lo, hi, it=100):
    for _ in range(it):
        mid = (lo + hi) / 2
        if too_big(mid):
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


def binom_pmf(k, n, p):
    if p <= 0:
        return 1.0 if k == 0 else 0.0
    if p >= 1:
        return 1.0 if k == n else 0.0
    return math.exp(lg(n) - lg(k) - lg(n - k) + k * math.log(p) + (n - k) * math.log1p(-p))


def binom_cdf(k, n, p):
    if k < 0:
        return 0.0
    if p <= 0:
        return 1.0
    return min(1.0, sum(binom_pmf(i, n, p) for i in range(min(k, n) + 1)))


def cp_upper(k, n, alpha):
    if k >= n:
        return 1.0
    return bisect(lambda p: binom_cdf(k, n, p) < alpha, 0.0, 1.0, 60)


def kmax_single(h, n, alpha):
    k = -1
    while cp_upper(k + 1, n, alpha) <= h:
        k += 1
    return k


def gate_emax(Uk, Ux):
    emax = []
    for uk in Uk:
        best = -1
        for c, ux in enumerate(Ux):
            if annual_loss(uk, uk + ux) <= TARGET:
                best = c
            else:
                break
        emax.append(best)
    return emax


def pass_prob(h_old, x, n_k, emax):
    tot = 0.0
    for k, em in enumerate(emax):
        if em < 0:
            continue
        tot += binom_pmf(k, n_k, h_old) * binom_cdf(em, WINDOW, x)
    return tot


def mc_race(h_old, h_spv, w, z, n, seed):
    rng = random.Random(seed)
    hits = 0
    for _ in range(n):
        lead, ups, t, tip = 1, 0, 0.0, 0.0
        while True:
            t += rng.expovariate(1 / 600)
            r = rng.random()
            if r < h_old or (r < h_old + h_spv and t - tip < w):
                lead += 1
                ups += 1
                tip = t
                if ups >= z - 1:
                    hits += 1
                    break
            else:
                lead -= 1
                if lead < 0:
                    break
    return hits / n


def mc_empty_share(h_spv, w, n, seed):
    rng = random.Random(seed)
    empty = 0
    for _ in range(n):
        dt = rng.expovariate(1 / 600)
        if rng.random() < h_spv and dt < w:
            empty += 1
    return empty / n


def r10_reported():
    p = REPO / 'specs' / 'drafts' / 'sit_bip_0401_r10_canary_gate.py'
    if not p.exists():
        return {'error': 'R10 draft not found'}
    try:
        res = subprocess.run([sys.executable, str(p)], cwd=str(REPO), capture_output=True, text=True, timeout=240)
    except Exception as ex:
        return {'error': repr(ex)}
    m = re.search('h[*]=([0-9.]+), k_max=([0-9]+)/([0-9]+)', res.stdout)
    if not m:
        return {'error': 'R10 PASS line not parsed', 'returncode': res.returncode}
    return {'h_star': float(m.group(1)), 'k_max': int(m.group(2)), 'n': int(m.group(3))}


def main():
    out = {}
    # Replays of Turns 130, 134, 139 and 143.
    p6 = p_depth_ge(6, 0.05)
    assert abs(p6 - 3.409e-05) < 5e-9, p6
    pf = float(p_depth_ge_fraction(6, Fraction(1, 20)))
    assert abs(pf - p6) / pf < 1e-9, (pf, p6)
    pd = p_depth_ge_dp(6, 0.05)
    assert abs(pd - p6) / p6 < 1e-6, (pd, p6)
    mean = sum(p_depth_ge(k, 0.05) for k in range(1, 400))
    assert abs(mean - 1 / (1 - 0.1)) < 1e-9, mean
    l134 = annual_loss(0.05, 0.05)
    assert abs(l134 - 0.085703) < 2e-5, l134
    l139a = annual_loss(0.01, 0.01)
    assert abs(l139a / 6.682e-6 - 1) < 0.01, l139a
    l139b = annual_loss(0.01, 0.05)
    assert abs(l139b / 1.776e-2 - 1) < 0.01, l139b
    l143a = annual_loss(0.01, 0.03)
    assert 1.2e-3 < l143a < 1.9e-3, l143a
    l143b = annual_loss(0.01, 0.11)
    assert 0.45 < l143b < 0.6, l143b
    out['replays'] = {
        'turn130_p_depth_ge_6_h05': p6,
        'turn130_fraction_and_dp_match': True,
        'mean_depth_h05': mean,
        'turn134_annual_loss_z6_h05': l134,
        'turn139_single_release_h01': l139a,
        'turn139_two_release_h01_stage4': l139b,
        'turn143_h01_spv02': l143a,
        'turn143_h01_spv10': l143b,
    }

    # Root of loss(h, h) = 1e-3 at z = 6, compared with R10's reported h*.
    hstar = bisect(lambda h: annual_loss(h, h) > TARGET, 1e-6, 0.45)
    assert 0.021 < hstar < 0.026, hstar
    r10 = r10_reported()
    if 'h_star' in r10:
        hs = r10['h_star']
        r10['annual_loss_at_reported_h_star'] = annual_loss(hs, hs)
        r10['root_over_reported'] = hstar / hs
        r10['k_max_cp95_one_sided_at_reported'] = kmax_single(hs, WINDOW, 0.05)
        r10['k_max_cp95_one_sided_at_root'] = kmax_single(hstar, WINDOW, 0.05)
        r10['note'] = 'R10 h* is below the loss root, so it is conservative; R11 uses the root explicitly.'
    out['h_star_root_z6'] = hstar
    out['r10_reported'] = r10

    # Two-count gate tables.
    Ux = [cp_upper(c, WINDOW, ALPHA_EACH) for c in range(300)]
    bx01 = bisect(lambda x: annual_loss(0.01, 0.01 + x) > TARGET, 0.0, 0.4)
    bx005 = bisect(lambda x: annual_loss(0.005, 0.005 + x) > TARGET, 0.0, 0.4)
    tables = {}
    fixed_margin_can_pass = None
    for nk in (2016, 1008):
        Uk = [cp_upper(k, nk, ALPHA_EACH) for k in range(120)]
        emax = gate_emax(Uk, Ux)
        assert emax[0] >= 0 and emax[-1] == -1, emax[:3]
        assert max(emax) < len(Ux) - 1
        kmax = max(k for k, em in enumerate(emax) if em >= 0)
        step = max(1, kmax // 8)
        sample = {str(k): emax[k] for k in range(0, kmax + 1, step)}
        sample[str(kmax)] = emax[kmax]
        fp = {
            'h_old=h*,x=0': pass_prob(hstar, 0.0, nk, emax),
            'h_old=0.01,x=%.5f' % bx01: pass_prob(0.01, bx01, nk, emax),
            'h_old=0.005,x=%.5f' % bx005: pass_prob(0.005, bx005, nk, emax),
        }
        for v in fp.values():
            assert v <= 0.05 + 1e-9, fp
        power = {
            'h_old=0,x=0': pass_prob(0.0, 0.0, nk, emax),
            'h_old=0.002,x=0.001': pass_prob(0.002, 0.001, nk, emax),
            'h_old=0.005,x=0.003': pass_prob(0.005, 0.003, nk, emax),
            'h_old=0.01,x=0.005': pass_prob(0.01, 0.005, nk, emax),
        }
        assert power['h_old=0,x=0'] > 0.999, power
        tables[str(nk)] = {
            'k_max_with_c_eq_0': kmax,
            'c_max_with_k_eq_0': emax[0],
            'c_max_by_k_sample': sample,
            'false_pass_on_loss_boundary': fp,
            'pass_prob': power,
        }
        if nk == 2016:
            fixed_margin_can_pass = any(annual_loss(u, u + 0.05) <= TARGET for u in Uk)
    assert fixed_margin_can_pass is False
    out['gate_tables_by_n_k'] = tables
    out['turn143_fixed_margin_s05_can_pass'] = fixed_margin_can_pass

    # Gap-law Monte Carlo with an explicit validation window.
    n = 200000
    x = 0.3 * (1 - math.exp(-120 / 600))
    lo = p_depth_ge(3, 0.1)
    hi = p_depth_ge(3, 0.1 + x)
    mc = mc_race(0.1, 0.3, 120, 3, n, 11)
    sd = math.sqrt(hi * (1 - hi) / n)
    assert lo - 4 * sd <= mc <= hi + 4 * sd, (lo, mc, hi)
    mc0 = mc_race(0.1, 0.0, 120, 3, n, 12)
    assert abs(mc0 - lo) <= 4 * math.sqrt(lo * (1 - lo) / n), (mc0, lo)
    emp = mc_empty_share(0.3, 120, n, 13)
    assert abs(emp - x) <= 4 * math.sqrt(x * (1 - x) / n), (emp, x)
    out['gap_law_monte_carlo'] = {
        'fixture': 'h_old=0.1, h_spv=0.3, w=120s, z=3, 200000 races',
        'x_formula': x, 'x_monte_carlo': emp,
        'p_lower_e_eq_h_old': lo, 'p_monte_carlo': mc, 'p_upper_e_eq_h_old_plus_x': hi,
        'h_spv0_control': mc0,
    }

    # R11.5: cost to a deliberate minority miner (h_adv) per successful attempt.
    e_adv = 0.05 + 0.01 + 0.005
    out['adversary_cost_btc_per_success'] = {
        'fixture': 'h_adv=0.05, h_old=0.01, x=0.005; subsidy only, fees ignored',
        'by_z': {str(z): SUBSIDY_BTC / p_depth_ge(z, e_adv) for z in range(1, 7)},
    }
    out['scope'] = 'First-seen race, no propagation delay, constant hashrates, one attempt per non-enforcing template block (upper bound). Empty blocks are attributed to header-first mining (conservative). Header-first miners that include transactions are not observed by c. No bitcoind patch.'
    out['source_sha256'] = hashlib.sha256(HERE.read_bytes()).hexdigest()
    print(json.dumps(out, indent=1, sort_keys=True))
    t = tables['2016']
    print('PASS SIT-BIP-0401 R11: replays OK; h* root=%.5f (R10 reported %s); n_k=2016 k_max=%d (c=0), c_max=%d (k=0); fixed s=5%% cannot pass; MC within gap-law bounds' % (hstar, r10.get('h_star'), t['k_max_with_c_eq_0'], t['c_max_with_k_eq_0']))


if __name__ == '__main__':
    main()
