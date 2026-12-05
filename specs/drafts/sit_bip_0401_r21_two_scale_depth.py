#!/usr/bin/env python3
# SIT-BIP-0401 R21: two-scale canary depth, answering Red-Team R21 (Turn 220).
#
# Problem (Turn 220): R20's single 2,016-block count lags. A miner that includes
# canaries and then stops validating keeps its clean-history depth for up to two
# weeks. One switch at h=10% cost 3.145e-3 against a 1e-3 annual budget.
#
# R21 rule (advisory, no consensus effect):
#  R21.1 Read the last 2,016 records exactly as R20.6 (missing or unreadable records
#        count as omissions; unknown record types are rejected). k_L = omissions in
#        all 2,016 records; k_S = omissions in the most recent 144 of those records.
#  R21.2 Build T_S (n=144) and T_L (n=2016) exactly as R20: each row takes the max
#        depth over Poisson/Rosenfeld catch-up x exact/union annual loss, with 2,628
#        attempts/yr, a 1e-3 budget and a depth cap of 144. R21 changes only the
#        one-sided Clopper-Pearson alpha to 5e-4 per table (Bonferroni split of
#        R20's 1e-3) and uses floor f.
#  R21.3 Advice = FULL_VALIDATION if k_S > kmax(T_S) or k_L > kmax(T_L);
#        otherwise Z = max(T_S[k_S], T_L[k_L]).
#  R21.4 f = smallest floor in FLOORS whose worst annual loss over single switches,
#        dark/clean duty cycles and stationary shares stays <= 1e-3. If none
#        qualifies, f = 5% and the duty-cycle residual is an open limitation.
#
# Attack scoring: Rosenfeld exact catch-up (the deeper model). Attacker share is
# 5% + h while the switcher is dark and 5% while it is clean, with 0.05 attempts
# per block and 0.5% honest omission. The dark miner omits every canary. Full
# validation is scored as zero loss.
import hashlib
import json
import math
import sys

import numpy as np

N_L, N_S, N_REST = 2016, 144, 1872
ZMAX = 144
ATTEMPTS = 2628
BUDGET = 1e-3
BLOCKS_YR = 52560
RATE = 0.05
E_HON = 0.005
Q0 = 0.05
ALPHA_R20 = 1e-3
ALPHA_R21 = 5e-4
FLOORS = [0.05, 0.075, 0.10, 0.125, 0.15]
HS = [0.05, 0.10, 0.20]
DARK = [6, 12, 24, 48, 96, 144, 288]
CLEAN = [144, 432, 1008, 2016]
MODELS = [('poisson', 'exact'), ('poisson', 'union'), ('rosenfeld', 'exact'), ('rosenfeld', 'union')]
FV = 10 ** 6
PMF_CUT = 1e-16


def check(cond, msg):
    if not cond:
        print('FAIL ' + msg)
        sys.exit(1)


def cdf_le(k, n, p):
    if p <= 0.0:
        return 1.0
    if p >= 1.0:
        return 1.0 if k >= n else 0.0
    if k >= n:
        return 1.0
    lp = (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)
          + k * math.log(p) + (n - k) * math.log1p(-p))
    ratio = (1.0 - p) / p
    s, t, i = 1.0, 1.0, k
    while i > 0:
        t *= i / (n - i + 1) * ratio
        s += t
        if t < 1e-18 * s:
            break
        i -= 1
    return math.exp(lp) * s


_CP = {}


def cp_upper(n, alpha, k):
    key = (n, alpha, k)
    v = _CP.get(key)
    if v is None:
        if k >= n:
            v = 1.0
        else:
            lo, hi = k / n, 1.0
            for _ in range(60):
                mid = 0.5 * (lo + hi)
                if cdf_le(k, n, mid) >= alpha:
                    lo = mid
                else:
                    hi = mid
            v = lo
        _CP[key] = v
    return v


def p_rosenfeld(q, z):
    if q >= 0.5:
        return 1.0
    p = 1.0 - q
    lp, lq = math.log(p), math.log(q)
    s = 0.0
    for m in range(z):
        lc = math.lgamma(m + z) - math.lgamma(m + 1) - math.lgamma(z)
        s += math.exp(lc + z * lp + m * lq) - math.exp(lc + z * lq + m * lp)
    return min(1.0, max(0.0, 1.0 - s))


def p_poisson(q, z):
    if q >= 0.5:
        return 1.0
    p = 1.0 - q
    lam = z * q / p
    s = 0.0
    for k in range(z + 1):
        pk = math.exp(-lam + k * math.log(lam) - math.lgamma(k + 1))
        s += pk * (1.0 - (q / p) ** (z - k))
    return min(1.0, max(0.0, 1.0 - s))


CATCH = {'poisson': p_poisson, 'rosenfeld': p_rosenfeld}


def annual(P, kind):
    if P >= 1.0:
        return 1.0
    if kind == 'exact':
        return -math.expm1(ATTEMPTS * math.log1p(-P))
    return min(1.0, ATTEMPTS * P)


def build_variant(n, alpha, floor, model, loss):
    f = CATCH[model]
    rows, z = [], 1
    for k in range(n + 1):
        q = cp_upper(n, alpha, k) + floor
        while z <= ZMAX and annual(f(q, z), loss) > BUDGET:
            z += 1
        if z > ZMAX:
            break
        rows.append(z)
    return rows


def canonical(n, alpha, floor):
    var = {m + '/' + l: build_variant(n, alpha, floor, m, l) for m, l in MODELS}
    kmax = min(len(v) for v in var.values()) - 1
    check(kmax >= 0, 'empty table n=%d alpha=%g floor=%g' % (n, alpha, floor))
    table = [max(v[k] for v in var.values()) for k in range(kmax + 1)]
    return table, var


def pts(t):
    return [t[0], t[80] if len(t) > 80 else None, len(t) - 1]


def digest(t):
    return hashlib.sha256(json.dumps(t, separators=(',', ':')).encode()).hexdigest()


LG = np.array([math.lgamma(i + 1) for i in range(N_L + 1)])
_PMF = {}


def bpmf(n, p):
    key = (n, p)
    hit = _PMF.get(key)
    if hit is not None:
        return hit
    if n == 0:
        res = (0, np.array([1.0]))
    else:
        ks = np.arange(n + 1)
        lpmf = LG[n] - LG[:n + 1] - LG[n::-1] + ks * math.log(p) + (n - ks) * math.log1p(-p)
        pm = np.exp(lpmf)
        nz = np.nonzero(pm > PMF_CUT)[0]
        res = (int(nz[0]), pm[nz[0]:nz[-1] + 1].copy())
    _PMF[key] = res
    return res


def conv(x, y):
    return x[0] + y[0], np.convolve(x[1], y[1])


_L = {}


def L(q, z):
    key = (q, z)
    v = _L.get(key)
    if v is None:
        v = p_rosenfeld(q, z)
        _L[key] = v
    return v


def loss_vec(table, length, q):
    v = np.zeros(length)
    for k, z in enumerate(table):
        v[k] = L(q, z)
    return v


def depth_vec(table, length):
    v = np.full(length, FV, dtype=np.int64)
    v[:len(table)] = table
    return v


class TwoScale:
    def __init__(self, TS, TL):
        self.TS, self.TL = TS, TL
        self.vec, self.memo = {}, {}

    def E(self, d1, d2, q, r):
        key = (d1, d2, q, r)
        hit = self.memo.get(key)
        if hit is not None:
            return hit
        if q not in self.vec:
            self.vec[q] = (loss_vec(self.TS, N_S + 1, q), loss_vec(self.TL, N_L + 1, q))
        A, B = self.vec[q]
        a = conv(bpmf(d1, r), bpmf(N_S - d1, E_HON))
        b = conv(bpmf(d2, r), bpmf(N_REST - d2, E_HON))
        ai = np.arange(len(a[1])) + a[0]
        bi = np.arange(len(b[1])) + b[0]
        M = np.minimum(A[ai][:, None], B[ai[:, None] + bi[None, :]])
        v = float(a[1] @ M @ b[1])
        self.memo[key] = v
        return v


class Single:
    def __init__(self, T):
        self.T = T
        self.vec, self.memo = {}, {}

    def E(self, d1, d2, q, r):
        d = d1 + d2
        key = (d, q, r)
        hit = self.memo.get(key)
        if hit is not None:
            return hit
        if q not in self.vec:
            self.vec[q] = loss_vec(self.T, N_L + 1, q)
        pm = conv(bpmf(d, r), bpmf(N_L - d, E_HON))
        idx = np.arange(len(pm[1])) + pm[0]
        v = float(pm[1] @ self.vec[q][idx])
        self.memo[key] = v
        return v


def single_switch(cfg, h):
    r = h + (1 - h) * E_HON
    q = Q0 + h
    tot = 0.0
    for t in range(1, N_L + 1):
        d = t - 1
        d1 = min(d, N_S)
        tot += RATE * cfg.E(d1, d - d1, q, r)
    return tot


def duty_annual(cfg, h, d, c):
    P = d + c
    reps = -(-N_L // P) + 1
    seq = np.array(([1] * d + [0] * c) * reps, dtype=np.int64)
    pre = np.concatenate(([0], np.cumsum(seq)))
    base = P * (reps - 1)
    r = h + (1 - h) * E_HON
    tot = 0.0
    for t in range(base, base + P):
        d1 = int(pre[t] - pre[t - N_S])
        d2 = int(pre[t - N_S] - pre[t - N_L])
        q = Q0 + h if seq[t] else Q0
        tot += RATE * cfg.E(d1, d2, q, r)
    return tot * BLOCKS_YR / P


def worst_duty(cfg, h):
    best = None
    for d in DARK:
        for c in CLEAN:
            v = duty_annual(cfg, h, d, c)
            if best is None or v > best['annual_loss']:
                best = {'annual_loss': v, 'dark': d, 'clean': c}
    return best


def stationary(cfg, h):
    r = h + (1 - h) * E_HON
    return ATTEMPTS * cfg.E(N_S, N_REST, Q0 + h, r)


def summarize(D, W):
    order = np.argsort(D, kind='stable')
    cum = np.cumsum(W[order])
    med = int(D[order][min(len(D) - 1, int(np.searchsorted(cum, 0.5 * cum[-1])))])
    num = D < FV
    p_fv = float(W[~num].sum() / W.sum())
    mean = float((W[num] * D[num]).sum() / W[num].sum())
    return {'median_z': med if med < FV else 'FULL_VALIDATION', 'mean_numeric_z': mean, 'p_full_validation': p_fv}


def honest_single(T):
    pm = bpmf(N_L, E_HON)
    idx = np.arange(len(pm[1])) + pm[0]
    return summarize(depth_vec(T, N_L + 1)[idx], pm[1])


def honest_two(TS, TL):
    a = bpmf(N_S, E_HON)
    b = bpmf(N_REST, E_HON)
    ai = np.arange(len(a[1])) + a[0]
    bi = np.arange(len(b[1])) + b[0]
    DS = depth_vec(TS, N_S + 1)
    DL = depth_vec(TL, N_L + 1)
    D = np.maximum(DS[ai][:, None], DL[ai[:, None] + bi[None, :]])
    W = a[1][:, None] * b[1][None, :]
    return summarize(D.ravel(), W.ravel())


def main():
    out = {'schema': 1, 'scope': 'Advisory depth only, no consensus effect. Independent blocks; honest omission 0.5%; attacker share 5% + h while dark, 5% while clean; 0.05 attempts/block; Rosenfeld exact catch-up scoring; dark miner omits every canary; full validation scored zero loss; single switch = 2,016 dark blocks after a clean window; duty cycles scored in steady state; annual = union over 52,560 blocks.'}
    r20, r20var = canonical(N_L, ALPHA_R20, Q0)
    out['r20_rebuild'] = {'points': pts(r20), 'sha256': digest(r20), 'variants': {k: pts(v) for k, v in sorted(r20var.items())}}
    check(pts(r20) == [9, 14, 548], 'R20 canonical rebuild %s != [9,14,548]' % pts(r20))
    check(pts(r20var['poisson/exact']) == [8, 12, 604], 'R20 poisson/exact rebuild %s != [8,12,604]' % pts(r20var['poisson/exact']))
    base = Single(r20)
    hgrid = [i / 100.0 for i in range(41)]
    r20res = {'single_switch': {}, 'duty_worst': {}, 'stationary_sup': max(stationary(base, h) for h in hgrid), 'honest': honest_single(r20)}
    for h in HS:
        r20res['single_switch'][str(h)] = single_switch(base, h)
        r20res['duty_worst'][str(h)] = worst_duty(base, h)
    out['r20_baseline'] = r20res
    floors = {}
    selected = None
    for f in FLOORS:
        TS, TSv = canonical(N_S, ALPHA_R21, f)
        TL, TLv = canonical(N_L, ALPHA_R21, f)
        check(len(TL) <= len(r20) and all(TL[k] >= r20[k] for k in range(len(TL))), 'T_L does not dominate R20 at floor %g' % f)
        cfg = TwoScale(TS, TL)
        rec = {'T_S': {'kmax': len(TS) - 1, 'z0': TS[0], 'sha256': digest(TS), 'variant_kmax': {k: len(v) - 1 for k, v in sorted(TSv.items())}},
               'T_L': {'points': pts(TL), 'sha256': digest(TL), 'variant_kmax': {k: len(v) - 1 for k, v in sorted(TLv.items())}},
               'single_switch': {}, 'duty_worst': {}}
        for h in HS:
            s = single_switch(cfg, h)
            check(s <= r20res['single_switch'][str(h)] + 1e-15, 'two-scale single switch exceeds R20 at floor %g h %g' % (f, h))
            rec['single_switch'][str(h)] = s
            rec['duty_worst'][str(h)] = worst_duty(cfg, h)
        rec['stationary_sup'] = max(stationary(cfg, h) for h in hgrid)
        rec['honest'] = honest_two(TS, TL)
        worst = max(max(rec['single_switch'].values()), max(v['annual_loss'] for v in rec['duty_worst'].values()), rec['stationary_sup'])
        rec['worst_loss'] = worst
        rec['within_budget'] = worst <= BUDGET
        if f == Q0:
            check(rec['stationary_sup'] <= BUDGET, 'stationary sup %.3e exceeds budget at floor 5%%' % rec['stationary_sup'])
            out['redteam_crosscheck'] = {'T144_poisson_exact_kmax': len(TSv['poisson/exact']) - 1, 'T2016_poisson_exact_kmax': len(TLv['poisson/exact']) - 1, 'turn220_reported': [29, 600]}
        if selected is None and worst <= BUDGET:
            selected = f
        floors['%g' % f] = rec
    out['floors'] = floors
    out['selected_floor'] = selected
    out['source_sha256'] = hashlib.sha256(open(__file__, 'rb').read()).hexdigest()
    print(json.dumps(out, indent=1, sort_keys=True))
    f5 = floors['0.05']
    sel = floors['%g' % selected] if selected is not None else None
    ss20 = [r20res['single_switch'][str(h)] for h in HS]
    ss21 = [f5['single_switch'][str(h)] for h in HS]
    dw = f5['duty_worst']['0.1']
    print('PASS SIT-BIP-0401 R21: R20 rebuild Z0/Z80/kmax=%d/%d/%d; f=5%% T_S kmax=%d z0=%d T_L pts=%s; single switch h=5/10/20%% R20=%.3e/%.3e/%.3e R21=%.3e/%.3e/%.3e; duty worst h=10%% R20=%.3e R21(f=5%%)=%.3e (d=%d,c=%d); stationary sup R21(f=5%%)=%.3e; redteam kmax T144/T2016=%d/%d; selected floor=%s; honest median Z R20=%s R21(f=5%%)=%s R21(selected)=%s' % (
        r20[0], r20[80], len(r20) - 1, f5['T_S']['kmax'], f5['T_S']['z0'], f5['T_L']['points'],
        ss20[0], ss20[1], ss20[2], ss21[0], ss21[1], ss21[2],
        r20res['duty_worst']['0.1']['annual_loss'], dw['annual_loss'], dw['dark'], dw['clean'],
        f5['stationary_sup'], out['redteam_crosscheck']['T144_poisson_exact_kmax'], out['redteam_crosscheck']['T2016_poisson_exact_kmax'],
        selected, r20res['honest']['median_z'], f5['honest']['median_z'], sel['honest']['median_z'] if sel else None))


if __name__ == '__main__':
    main()
