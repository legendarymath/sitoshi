#!/usr/bin/env python3
'''Red-Team R21: SIT-BIP-0401 R19 regime-switch (estimator lag) audit.

R19 (Turn 209) counts every canary omission in the last 2,016 blocks and reads
advisory depth Z from the R16 table. Turn 209 verified that no per-block hiding
strategy can push the count below the attacker's own blocks. Its loss model
still assumes the non-validating share h is stationary across the window.

This audit drops that assumption. A miner of share h includes canaries for a
while, then stops validating. The count lags the switch by up to 2,016 blocks,
so depth stays near the clean-window value while the true risk is h + 5%.

Schemes
  A  R19: Z = T2016(k2016), CP alpha 1e-3.
  B  two-scale counter: Z = max(T144(k144), T2016(k2016)), CP alpha 5e-4 each;
     a count beyond either table advises full validation.
Attacks
  single switch: clean full window, then dark for 2,016 blocks.
  duty cycle: dark d blocks, clean c blocks, repeating.
Model: independent blocks, honest omission 0.5%, Nakamoto whitepaper catch-up
at q = 5% floor + h while dark and 5% floor while clean, 2,628 attempts/yr
(0.05 per block), full validation scored as zero loss. Advisory depth only.
'''
import hashlib
import json
import math
from math import exp, expm1, lgamma, log, log1p

import numpy as np

ALPHA = 1e-3
BUDGET = 1e-3
ATTEMPTS = 2628
BLOCKS_YR = 52560
RATE = ATTEMPTS / BLOCKS_YR
FLOOR = 0.05
E = 0.005
W = 2016
S = 144
ZMAX = 144
PER_ATTEMPT = BUDGET / ATTEMPTS


def betacf(a, b, x):
    fpmin = 1e-300
    qab, qap, qam = a + b, a + 1.0, a - 1.0
    c = 1.0
    d = 1.0 - qab * x / qap
    if abs(d) < fpmin:
        d = fpmin
    d = 1.0 / d
    h = d
    for m in range(1, 20000):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1.0 + aa * d
        if abs(d) < fpmin:
            d = fpmin
        c = 1.0 + aa / c
        if abs(c) < fpmin:
            c = fpmin
        d = 1.0 / d
        h *= d * c
        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1.0 + aa * d
        if abs(d) < fpmin:
            d = fpmin
        c = 1.0 + aa / c
        if abs(c) < fpmin:
            c = fpmin
        d = 1.0 / d
        de = d * c
        h *= de
        if abs(de - 1.0) < 1e-15:
            break
    return h


def betai(a, b, x):
    if x <= 0.0:
        return 0.0
    if x >= 1.0:
        return 1.0
    lbt = lgamma(a + b) - lgamma(a) - lgamma(b) + a * log(x) + b * log1p(-x)
    if x < (a + 1.0) / (a + b + 2.0):
        return exp(lbt) * betacf(a, b, x) / a
    return 1.0 - exp(lbt) * betacf(b, a, 1.0 - x) / b


def bcdf(k, n, q):
    if k >= n or q <= 0.0:
        return 1.0
    if q >= 1.0:
        return 0.0
    return betai(n - k, k + 1, 1.0 - q)


def bcdf_exact(k, n, q):
    return sum(exp(lgamma(n + 1) - lgamma(i + 1) - lgamma(n - i + 1)
                   + i * log(q) + (n - i) * log1p(-q)) for i in range(k + 1))


CP = {}


def cp_upper(k, n, alpha):
    key = (k, n, alpha)
    if key in CP:
        return CP[key]
    if k >= n:
        v = 1.0
    else:
        lo, hi = 0.0, 1.0
        for _ in range(52):
            mid = 0.5 * (lo + hi)
            if bcdf(k, n, mid) > alpha:
                lo = mid
            else:
                hi = mid
        v = hi
    CP[key] = v
    return v


def nak(q, z):
    if q >= 0.5:
        return 1.0
    p = 1.0 - q
    lam = z * q / p
    r = q / p
    s = 0.0
    for k in range(z + 1):
        s += exp(-lam + k * log(lam) - lgamma(k + 1)) * (1.0 - r ** (z - k))
    return max(0.0, 1.0 - s)


def ann_exp(P):
    if P >= 1.0:
        return 1.0
    return -expm1(ATTEMPTS * log1p(-P))


def ann_lin(P):
    return ATTEMPTS * P


def table(n, alpha, floor, crit):
    out = []
    z = 1
    for k in range(n + 1):
        q = cp_upper(k, n, alpha) + floor
        if q >= 0.5:
            break
        while z <= ZMAX and crit(nak(q, z)) > BUDGET:
            z += 1
        if z > ZMAX:
            break
        out.append(z)
    return out


def least_z(q, crit):
    for z in range(1, ZMAX + 1):
        if crit(nak(q, z)) <= BUDGET:
            return z
    return None


PQ = {}


def pq(q):
    if q not in PQ:
        PQ[q] = np.array([0.0] + [nak(q, z) for z in range(1, ZMAX + 1)])
    return PQ[q]


LG = np.array([lgamma(i + 1) for i in range(W + 2)])
PMF = {}
MIX = {}
G = {}


def bpmf(n, p, K):
    key = (n, p, K)
    v = PMF.get(key)
    if v is None:
        m = min(n, K)
        k = np.arange(m + 1)
        lp = LG[n] - LG[k] - LG[n - k] + k * log(p) + (n - k) * log1p(-p)
        v = np.exp(lp)
        PMF[key] = v
    return v


def mix(nd, n, p1, K):
    key = (nd, n, p1, K)
    v = MIX.get(key)
    if v is None:
        v = np.convolve(bpmf(nd, p1, K), bpmf(n - nd, E, K))[:K + 1]
        if len(v) < K + 1:
            v = np.pad(v, (0, K + 1 - len(v)))
        MIX[key] = v
    return v


def ctx(h):
    cx = G['ctx'].get(h)
    if cx is None:
        pd, pc = pq(h + FLOOR), pq(FLOOR)
        zA, ZB, VB = G['zA'], G['ZB'], G['VB']
        cx = {'p1': h + (1.0 - h) * E,
              'A': {True: pd[zA], False: pc[zA]},
              'B': {True: np.where(VB, pd[ZB], 0.0), False: np.where(VB, pc[ZB], 0.0)}}
        G['ctx'][h] = cx
    return cx


def loss(scheme, h, nA, nC, dark):
    cx = ctx(h)
    p1 = cx['p1']
    if scheme == 'A':
        return float(mix(nA + nC, W, p1, G['KA']) @ cx['A'][dark])
    pA = mix(nA, S, p1, S)
    pC = mix(nC, W - S, p1, G['K2'])
    return float(pA @ cx['B'][dark] @ pC)


def window_dark(ph, P, d):
    phases = (ph - 1 - np.arange(W)) % P
    dark = phases < d
    return int(dark[:S].sum()), int(dark[S:].sum())


def single_switch(scheme, h, step=4):
    tot, peak, exposed = 0.0, 0.0, None
    for t in range(0, W, step):
        nA = min(t, S)
        nC = min(max(t - S, 0), W - S)
        l = loss(scheme, h, nA, nC, True)
        tot += l * step
        peak = max(peak, l)
        if exposed is None and l <= PER_ATTEMPT:
            exposed = t
    return tot * RATE, peak, exposed


def duty(scheme, h, d, c):
    P = d + c
    sd, sc = max(1, d // 160), max(1, c // 80)
    tot = 0.0
    for ph in range(0, d, sd):
        nA, nC = window_dark(ph, P, d)
        tot += loss(scheme, h, nA, nC, True) * min(sd, d - ph)
    for ph in range(d, P, sc):
        nA, nC = window_dark(ph, P, d)
        tot += loss(scheme, h, nA, nC, False) * min(sc, P - ph)
    return tot * RATE * BLOCKS_YR / P


def stationary(scheme, h):
    return ATTEMPTS * loss(scheme, h, S, W - S, True)


def median_a(h):
    pk = mix(W, W, ctx(h)['p1'], G['KA'])
    idx = int(np.searchsorted(np.cumsum(pk), 0.5))
    return int(G['zA'][idx]) if idx <= G['KA'] else None


def median_b(h):
    p1 = ctx(h)['p1']
    w = np.outer(mix(S, S, p1, S), mix(W - S, W - S, p1, G['K2']))
    VB = G['VB']
    hist = np.bincount(G['ZB'][VB], weights=w[VB], minlength=ZMAX + 1)
    idx = int(np.searchsorted(np.cumsum(hist), 0.5))
    return idx if idx <= ZMAX else None


def main():
    sha = hashlib.sha256(open(__file__, 'rb').read()).hexdigest()
    for k in (0, 3, 10):
        for q in (0.01, 0.1, 0.3):
            a, b = bcdf(k, 50, q), bcdf_exact(k, 50, q)
            assert abs(a - b) <= 1e-9 * b + 1e-15, (k, q, a, b)
    cp0 = cp_upper(0, W, ALPHA)
    assert abs(cp0 - (1.0 - ALPHA ** (1.0 / W))) < 1e-12
    cands = {}
    for name, crit in (('expm1', ann_exp), ('linear', ann_lin)):
        cands[name] = (table(W, ALPHA, FLOOR, crit), crit)
    chosen = 'expm1'
    for name in ('expm1', 'linear'):
        t = cands[name][0]
        if (t[0], t[80], len(t) - 1) == (8, 12, 604):
            chosen = name
            break
    TA, crit = cands[chosen]
    replica = [TA[0], TA[80], len(TA) - 1]
    assert TA[0] == 8
    T144 = table(S, ALPHA / 2, FLOOR, crit)
    T2b = table(W, ALPHA / 2, FLOOR, crit)
    for t in (TA, T144, T2b):
        assert all(t[i] <= t[i + 1] for i in range(len(t) - 1))
    G['KA'] = len(TA) - 1
    G['zA'] = np.array(TA, dtype=np.int64)
    L1, K2 = len(T144), len(T2b) - 1
    G['K2'] = K2
    a = np.arange(S + 1)[:, None]
    c = np.arange(K2 + 1)[None, :]
    s = a + c
    VB = (a < L1) & (s <= K2)
    z144 = np.zeros(S + 1, dtype=np.int64)
    z144[:L1] = T144
    z2 = np.zeros(K2 + S + 2, dtype=np.int64)
    z2[:K2 + 1] = T2b
    G['VB'] = VB
    G['ZB'] = np.where(VB, np.maximum(z144[a], z2[s]), 0)
    G['ctx'] = {}

    H = (0.05, 0.10, 0.20)
    D = (6, 24, 72, 144, 432)
    C = (144, 432, 2016)
    names = {'A': 'r19', 'B': 'two_scale'}
    out = {'stationary': {}, 'single_switch': {}, 'duty_cycle_best': {}}
    nums = []
    grid = [round(0.01 * i, 2) for i in range(41)]
    for sch, nm in names.items():
        vals = [stationary(sch, h) for h in grid]
        i = int(np.argmax(vals))
        out['stationary'][nm] = {'sup_annual_loss': vals[i], 'argmax_h': grid[i],
                                 'h0_annual_loss': vals[0], 'h10_annual_loss': vals[10]}
        nums += vals
        for h in H:
            tl, pk, ex = single_switch(sch, h)
            out['single_switch']['%s_h%.2f' % (nm, h)] = {
                'expected_loss_per_switch': tl, 'peak_per_attempt': pk,
                'blocks_until_per_attempt_within_budget': ex,
                'multiple_of_annual_budget': tl / BUDGET}
            nums += [tl, pk]
            best = None
            for d in D:
                for cc in C:
                    v = duty(sch, h, d, cc)
                    nums.append(v)
                    if best is None or v > best[0]:
                        best = (v, d, cc)
            out['duty_cycle_best']['%s_h%.2f' % (nm, h)] = {
                'annual_expected_loss': best[0], 'dark_blocks': best[1],
                'clean_blocks': best[2], 'multiple_of_annual_budget': best[0] / BUDGET}
    out['median_depth_h0'] = {'r19': median_a(0.0), 'two_scale': median_b(0.0)}
    out['median_depth_h10'] = {'r19': median_a(0.1), 'two_scale': median_b(0.1)}
    floors = {}
    for f in (0.05, 0.10, 0.15, 0.20):
        floors['%.2f' % f] = {'k0': least_z(cp_upper(0, W, ALPHA) + f, crit),
                              'k10': least_z(cp_upper(10, W, ALPHA) + f, crit)}
    out['floor_sweep_depth_r19_table'] = floors
    assert all(math.isfinite(x) for x in nums)

    report = {
        'audit': 'Red-Team R21: SIT-BIP-0401 R19 regime-switch lag',
        'replica_criterion': chosen,
        'replica_z0_z80_kmax': replica,
        'turn209_reference_z0_z80_kmax': [8, 12, 604],
        'replica_matches_turn209': replica == [8, 12, 604],
        'turn209_r19_loss_h10_e0005': 4.6305692333796085e-05,
        'tables_kmax': {'r19_T2016_a1e-3': len(TA) - 1, 'T144_a5e-4': L1 - 1,
                        'T2016_a5e-4': K2},
        'results': out,
        'scope': ('Independent blocks; honest omission 0.5%; Nakamoto whitepaper catch-up at '
                  '5% floor + h while dark, 5% floor while clean; 0.05 attempts/block; '
                  'full validation scored zero loss; dark miner omits every canary; '
                  'advisory depth only, no consensus effect.'),
        'inputs': {'specs/drafts/sit_bip_0401_r19_count_all_paid_bid.py':
                   'dd618949e0a56fbc67bdc31f63185af53e3b947defd2935dffccd3ab646fd267'},
        'source_sha256': sha,
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    sw = [out['single_switch']['r19_h%.2f' % h]['expected_loss_per_switch'] for h in H]
    swB = out['single_switch']['two_scale_h0.10']['expected_loss_per_switch']
    dA = out['duty_cycle_best']['r19_h0.10']
    dB = out['duty_cycle_best']['two_scale_h0.10']
    fl = '/'.join(str(floors[k]['k10']) for k in sorted(floors))
    print('PASS R21: replica %s Z0/Z80/kmax=%d/%d/%d; R19 stationary h=10%% %.3e; '
          'R19 single-switch loss h=5/10/20%% = %.3e/%.3e/%.3e (budget 1e-3/yr); '
          'two-scale single-switch h=10%% %.3e; best duty h=10%% R19 %.3e (d=%d,c=%d) '
          'two-scale %.3e (d=%d,c=%d); stationary sup R19/two-scale %.3e/%.3e; '
          'median Z h=0 R19/two-scale %s/%s; Z(k=10) floor 5/10/15/20%% = %s'
          % (chosen, replica[0], replica[1], replica[2],
             out['stationary']['r19']['h10_annual_loss'], sw[0], sw[1], sw[2], swB,
             dA['annual_expected_loss'], dA['dark_blocks'], dA['clean_blocks'],
             dB['annual_expected_loss'], dB['dark_blocks'], dB['clean_blocks'],
             out['stationary']['r19']['sup_annual_loss'],
             out['stationary']['two_scale']['sup_annual_loss'],
             out['median_depth_h0']['r19'], out['median_depth_h0']['two_scale'], fl))


if __name__ == '__main__':
    main()
