#!/usr/bin/env python3
'''Red-Team R20: does SIT-BIP-0401 R18.2 close the R19 selective-evidence hole?

R18.2 (Architect, Turn 202) replaces R17.3's rescaled omission count with a
Clopper-Pearson lookup over the n decisive blocks (canary inclusions plus
omissions that carry R17.1 evidence). Turn 202's script crashed before
producing numbers, so this file reimplements the rule from its text.

Model (self-contained, imports no draft file):
  * 2016-block window, independent blocks.
  * Honest validating miners omit the canary with probability e = 0.005; an
    honest omission carries R17.1 evidence with probability rho.
  * A non-validating share h omits every canary. Hiding: it never includes a
    qualifying cheaper transaction, so its omissions never carry evidence.
    Non-hiding control: its omissions carry evidence with probability rho.
  * R16 table: Z(j) = least Z <= 144 with annual loss
    L(CP_upper(j, 2016; 1e-3) + 5%, Z) <= 1e-3 over 2628 attempts per year
    (Nakamoto catch-up). No such Z: full validation, scored as loss 0.
  * Rules:
      r18_cp_lookup: Z = Z_R16(min j : CP(j, 2016) >= CP(k_ev, n_dec))
      r17_rescale:   Z = Z_R16(ceil(k_ev * 2016 / n_dec))
      count_all:     Z = Z_R16(every omission)  (R16 rule, R19 counter-rule)
  * Expected annual loss at true attacker share q = h + 5% (floor) and q = h
    (bare).
'''
import hashlib
import json
import math
from functools import lru_cache

import numpy as np

N = 2016
ALPHA = 1e-3
SPV_FLOOR = 0.05
ATTEMPTS = 2628
TARGET = 1e-3
ZCAP = 144
E_HONEST = 0.005
H_GRID = [0.0, 0.00125, 0.0025, 0.005, 0.01, 0.02, 0.03, 0.05, 0.07,
          0.10, 0.15, 0.20, 0.30, 0.40]
RHO_GRID = [0.0, 0.5, 1.0]
CONTROL_RHO = 0.5
CONTROL_HMAX = 0.20
RULES = ('r18_cp_lookup', 'r17_rescale', 'count_all')
SKIP_P = 1e-25

LF = np.concatenate(([0.0], np.cumsum(np.log(np.arange(1, N + 1, dtype=float)))))


def binom_cdf(k, n, p):
    a = np.arange(k + 1)
    lp = LF[n] - LF[a] - LF[n - a] + a * math.log(p) + (n - a) * math.log1p(-p)
    return float(np.exp(lp).sum())


def cp_upper(k, n, alpha=ALPHA):
    if k >= n:
        return 1.0
    lo, hi = 0.0, 1.0
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        if binom_cdf(k, n, mid) > alpha:
            lo = mid
        else:
            hi = mid
    return hi


@lru_cache(maxsize=None)
def catchup(q, z):
    # Nakamoto catch-up, written as P[Pois > z] + sum_k pois(k) r^(z-k)
    # so that small probabilities do not cancel.
    if q <= 0.0:
        return 0.0
    if q >= 0.5:
        return 1.0
    r = q / (1.0 - q)
    lam = z * r
    llam = math.log(lam)
    lr = math.log(r)
    s = 0.0
    for k in range(z + 1):
        s += math.exp(-lam + k * llam - math.lgamma(k + 1) + (z - k) * lr)
    kmax = int(z + lam + 60 + 40 * math.sqrt(lam + 1.0))
    for k in range(z + 1, kmax + 1):
        s += math.exp(-lam + k * llam - math.lgamma(k + 1))
    return min(1.0, s)


@lru_cache(maxsize=None)
def annual_loss(q, z):
    p = catchup(q, z)
    if p >= 1.0:
        return 1.0
    return -math.expm1(ATTEMPTS * math.log1p(-p))


@lru_cache(maxsize=None)
def min_depth(q):
    if q <= 0.0:
        return 1
    if q >= 0.5 or annual_loss(q, ZCAP) > TARGET:
        return None
    lo, hi = 1, ZCAP
    while lo < hi:
        mid = (lo + hi) // 2
        if annual_loss(q, mid) <= TARGET:
            hi = mid
        else:
            lo = mid + 1
    return lo


def build_r16_table():
    t_list, z_list = [], []
    while len(t_list) <= N:
        t = cp_upper(len(t_list), N)
        z = min_depth(min(t + SPV_FLOOR, 1.0))
        if z is None:
            break
        t_list.append(t)
        z_list.append(z)
    return t_list, z_list


T, Z = build_r16_table()
KCAP = len(Z) - 1
LT = np.log(np.array(T))
L1T = np.log1p(-np.array(T))
_JS = {}


def z_r16(k):
    return Z[k] if 0 <= k <= KCAP else None


def jstar(n, a, amax):
    # least R16 row j whose CP(j, 2016) >= CP(a, n); -1 if no row covers.
    # CP(a, n) <= T_j  <=>  P[Bin(n, T_j) <= a] <= alpha.
    js = _JS.get(n)
    if js is None or len(js) <= a:
        width = min(n, max(amax, a, 63)) + 1
        av = np.arange(width)
        lp = ((LF[n] - LF[av] - LF[n - av])[None, :]
              + av[None, :] * LT[:, None] + (n - av)[None, :] * L1T[:, None])
        cdf = np.cumsum(np.exp(lp), axis=1)
        ok = cdf <= ALPHA * (1.0 + 1e-9)
        js = np.where(ok.any(axis=0), ok.argmax(axis=0), -1)
        _JS[n] = js
    return int(js[a])


def z_r18(a, n, amax):
    if n <= 0:
        return None
    j = jstar(n, a, amax)
    return None if j < 0 else Z[j]


def z_r17(a, n):
    if n <= 0:
        return None
    return z_r16(-(-a * N // n))


def window(p):
    if p <= 0.0:
        return 0, 0
    m = N * p
    sd = math.sqrt(N * p * (1.0 - p))
    return max(0, int(m - 12 * sd) - 20), min(N, int(m + 12 * sd) + 20)


def median_depth(dist):
    items = sorted(dist.items(), key=lambda kv: math.inf if kv[0] == 'FV' else kv[0])
    total = sum(v for _, v in items)
    run = 0.0
    for k, v in items:
        run += v
        if run >= 0.5 * total:
            return k
    return None


def evaluate(p_ev, p_drop, qs):
    # Trinomial per block: included / evidenced omission (a) / non-decisive (b).
    # Non-decisive = hidden or unevidenced omissions; all omissions = a + b.
    p_inc = 1.0 - p_ev - p_drop
    l_inc = math.log(p_inc)
    l_ev = math.log(p_ev) if p_ev > 0 else 0.0
    l_drop = math.log(p_drop) if p_drop > 0 else 0.0
    a0, a1 = window(p_ev)
    b0, b1 = window(p_drop)
    need = {m: min_depth(q) for m, q in qs.items()}
    acc = {m: {r: [0.0, 0.0] for r in RULES} for m in qs}
    dist = {r: {} for r in RULES}
    mass = 0.0
    for a in range(a0, a1 + 1):
        bhi = min(b1, N - a)
        if bhi < b0:
            continue
        bs = np.arange(b0, bhi + 1)
        lp = (LF[N] - LF[a] - LF[bs] - LF[N - a - bs]
              + a * l_ev + bs * l_drop + (N - a - bs) * l_inc)
        pr = np.exp(lp)
        mass += float(pr.sum())
        for b, p in zip(bs.tolist(), pr.tolist()):
            if p < SKIP_P:
                continue
            n = N - b
            zs = (('r18_cp_lookup', z_r18(a, n, a1)),
                  ('r17_rescale', z_r17(a, n)),
                  ('count_all', z_r16(a + b)))
            for r, z in zs:
                key = 'FV' if z is None else z
                dist[r][key] = dist[r].get(key, 0.0) + p
                if z is None:
                    continue
                for m, q in qs.items():
                    cell = acc[m][r]
                    cell[0] += p * annual_loss(q, z)
                    zn = need[m]
                    if zn is None or z < zn:
                        cell[1] += p
    out = {'mass': mass, 'p_ev': p_ev, 'p_drop': p_drop,
           'depth_needed': {m: need[m] for m in qs},
           'median_z': {r: median_depth(dist[r]) for r in RULES}}
    for m in qs:
        out[m] = {r: {'loss': acc[m][r][0], 'p_too_shallow': acc[m][r][1]} for r in RULES}
    return out


def family_summary(fam, hs):
    res = {}
    for m in ('floor', 'bare'):
        res[m] = {}
        for r in RULES:
            losses = [(h, fam[h][m][r]['loss']) for h in hs]
            hmax, lmax = max(losses, key=lambda t: t[1])
            brk = next((h for h, l in losses if l > TARGET), None)
            res[m][r] = {'sup_loss': lmax, 'argmax_h': hmax, 'break_h': brk}
    return res


def clean(o):
    if isinstance(o, dict):
        return {str(k): clean(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [clean(v) for v in o]
    if isinstance(o, (bool, np.bool_)):
        return bool(o)
    if isinstance(o, np.integer):
        return int(o)
    if isinstance(o, np.floating):
        return float(o)
    return o


def sha(path):
    try:
        with open(path, 'rb') as fh:
            return hashlib.sha256(fh.read()).hexdigest()
    except OSError:
        return None


def main():
    wp1 = catchup(0.1, 5)
    wp2 = catchup(0.3, 10)
    assert abs(wp1 - 0.0009137) < 5e-7, wp1
    assert abs(wp2 - 0.0416605) < 5e-7, wp2

    ident = [jstar(N, k, KCAP + 1) for k in range(KCAP + 2)]
    identity_ok = all(ident[k] == k for k in range(KCAP + 1))
    beyond_is_fv = ident[KCAP + 1] == -1
    assert identity_ok, 'R18.2 is not the identity on R16 at n = 2016'
    assert beyond_is_fv

    hiding = {}
    for rho in RHO_GRID:
        fam = {}
        for h in H_GRID:
            p_ev = (1.0 - h) * E_HONEST * rho
            p_drop = h + (1.0 - h) * E_HONEST * (1.0 - rho)
            fam[h] = evaluate(p_ev, p_drop, {'floor': h + SPV_FLOOR, 'bare': h})
        hiding[rho] = fam

    ctrl_h = [h for h in H_GRID if h <= CONTROL_HMAX]
    control = {}
    for h in ctrl_h:
        om = h + (1.0 - h) * E_HONEST
        control[h] = evaluate(om * CONTROL_RHO, om * (1.0 - CONTROL_RHO),
                              {'floor': h + SPV_FLOOR, 'bare': h})

    for fam in list(hiding.values()) + [control]:
        for h, row in fam.items():
            assert row['mass'] > 1.0 - 1e-9, (h, row['mass'])

    # count_all depends only on total omissions, which hiding cannot change.
    for h in ctrl_h:
        x = hiding[CONTROL_RHO][h]['floor']['count_all']['loss']
        y = control[h]['floor']['count_all']['loss']
        assert abs(x - y) <= 1e-12 + 1e-9 * max(x, y), (h, x, y)

    summary = {
        'hiding': {rho: family_summary(hiding[rho], H_GRID) for rho in RHO_GRID},
        'control_nonhiding_rho0.5': family_summary(control, ctrl_h),
    }

    h10 = hiding[0.5][0.10]
    r18_h10 = h10['floor']['r18_cp_lookup']['loss']
    assert r18_h10 > TARGET, 'R18 hiding attack did not break the 1e-3 target'

    ca_sup = max(summary['hiding'][rho][m]['count_all']['sup_loss']
                 for rho in RHO_GRID for m in ('floor', 'bare'))
    ca_sup = max(ca_sup, max(summary['control_nonhiding_rho0.5'][m]['count_all']['sup_loss']
                             for m in ('floor', 'bare')))
    assert ca_sup <= TARGET, ca_sup

    report = {
        'audit': 'SIT-BIP-0401 R20: R18.2 CP lookup vs selective evidence (R19)',
        'turn202_status': 'R18 run raised TypeError (bool not JSON serializable); no R18 file in repository; rule reimplemented from its text',
        'model': {'N': N, 'alpha': ALPHA, 'spv_floor': SPV_FLOOR,
                  'attempts_per_year': ATTEMPTS, 'target': TARGET, 'zcap': ZCAP,
                  'honest_omission': E_HONEST, 'rho_grid': RHO_GRID, 'h_grid': H_GRID},
        'r16_table': {'Z0': Z[0], 'Z80': Z[80], 'kcap': KCAP, 'Z_at_kcap': Z[KCAP], 'cp_upper_0': T[0]},
        'whitepaper_check': {'q0.1_z5': wp1, 'q0.3_z10': wp2},
        'r18_identity_at_n2016': {'holds_for_all_k_le_kcap': identity_ok,
                                  'kcap_plus_1_is_full_validation': beyond_is_fv},
        'hiding': {rho: fam for rho, fam in hiding.items()},
        'control_nonhiding_rho0.5': control,
        'summary': summary,
        'count_all_sup_loss_all_scenarios': ca_sup,
        'hiding_cost_note': 'Turn 203 bound <= 0.04 BTC/block at a 4 sat/vB canary; not recomputed here',
        'drafts_sha256': {
            'specs/drafts/sit_bip_0401_r16_full_range_depth.py': sha('specs/drafts/sit_bip_0401_r16_full_range_depth.py'),
            'specs/drafts/sit_bip_0401_r17_paid_feerate_evidence.py': sha('specs/drafts/sit_bip_0401_r17_paid_feerate_evidence.py'),
            'implementation/redteam/sit_bip_0401_r19_r17_selective_evidence_audit.py': sha('implementation/redteam/sit_bip_0401_r19_r17_selective_evidence_audit.py'),
        },
        'source_sha256': sha(__file__),
        'scope': 'Independent blocks, binomial 2016 window, Nakamoto catch-up, 5% SPV floor, 2628 attempts/year, advisory depth only; full validation scored as loss 0. Hiding miner omits every canary and never carries R17.1 evidence. R18.2 reimplemented from Turn 202 text because its run crashed.',
    }
    print(json.dumps(clean(report), indent=1))

    s5 = summary['hiding'][0.5]
    line = ('PASS R20: R16 Z(0)/Z(80)/kcap = {}/{}/{}; R18.2 identity at n=2016 holds; '
            'hiding rho=0.5 h=10% floor loss r18/r17/count_all = {:.3e}/{:.3e}/{:.3e}; '
            'median Z r18/count_all = {}/{}; r18 break h floor rho0/0.5/1 = {}/{}/{}; '
            'r18 break h bare rho0.5 = {}; count_all sup (all scenarios) = {:.3e}; '
            'control non-hiding r18 sup floor = {:.3e}').format(
        Z[0], Z[80], KCAP,
        r18_h10, h10['floor']['r17_rescale']['loss'], h10['floor']['count_all']['loss'],
        h10['median_z']['r18_cp_lookup'], h10['median_z']['count_all'],
        summary['hiding'][0.0]['floor']['r18_cp_lookup']['break_h'],
        s5['floor']['r18_cp_lookup']['break_h'],
        summary['hiding'][1.0]['floor']['r18_cp_lookup']['break_h'],
        s5['bare']['r18_cp_lookup']['break_h'],
        ca_sup,
        summary['control_nonhiding_rho0.5']['floor']['r18_cp_lookup']['sup_loss'])
    print(line)


if __name__ == '__main__':
    main()
