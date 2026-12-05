#!/usr/bin/env python3
# Red-Team R24: SIT-BIP-0401 freeze gate for the R21 two-scale rule with a sticky short-window hold H.
# Rebuilds Clopper-Pearson depth tables, checks the canonical R20 points 9/14/548, then sweeps H
# under a threat model capped at h <= 10% non-validating share on top of the 5% floor.
# Reports the smallest budget-safe hold H*_10, its honest-depth and griefing cost, and the
# disclosed residual at h = 20%. Advisory depth only; no consensus effect.
import hashlib
import json
import math

import numpy as np

F = 0.05
E = 0.005
A = 0.05
BLOCKS = 52560
BUDGET = 1e-3
ZMAX = 144
FULL = ZMAX + 1
HS = [1, 144, 288, 432, 576, 864, 1152, 2016]
W = 4032
D_GRID = [6, 12, 24, 48, 96, 144, 288, 432]
C_GRID = [144, 288, 576, 1008, 2016]
LG = np.array([math.lgamma(i) if i > 0 else np.inf for i in range(12000)])


def rosenfeld(q, z, m_extra=3000):
    # Rosenfeld exact catch-up probability, computed as tail + discounted head for stability.
    if z == 0 or q >= 0.5:
        return 1.0
    p = 1.0 - q
    m = np.arange(z + m_extra)
    lnb = LG[m + z] - LG[m + 1] - LG[z] + z * math.log(p) + m * math.log(q)
    nb = np.exp(lnb)
    head = nb[:z + 1] * np.exp((z - m[:z + 1]) * math.log(q / p))
    return float(nb[z + 1:].sum() + head.sum())


def annual(prob):
    return -math.expm1(BLOCKS * math.log1p(-A * prob))


def log_binom(n):
    i = np.arange(n + 1)
    return LG[n + 1] - LG[i + 1] - LG[n - i + 1]


def cp_upper(k, n, alpha, logc):
    if k >= n:
        return 1.0
    if k == 0:
        return -math.expm1(math.log(alpha) / n)
    i = np.arange(k + 1)
    lc = logc[:k + 1]
    la = math.log(alpha)
    lo, hi = k / n, 1.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        v = lc + i * math.log(mid) + (n - i) * math.log1p(-mid)
        mx = v.max()
        if mx + math.log(np.exp(v - mx).sum()) > la:
            lo = mid
        else:
            hi = mid
    return hi


def build(n, alpha, conv):
    logc = log_binom(n)
    rows = []
    z = 0
    for k in range(n + 1):
        u = cp_upper(k, n, alpha, logc)
        h = u if conv == 'A' else max(0.0, u - E)
        q = F + h
        while z <= ZMAX and annual(rosenfeld(q, z)) > BUDGET:
            z += 1
        if z > ZMAX:
            break
        rows.append(z)
    return rows


def pts(rows):
    return [rows[0], rows[80] if len(rows) > 80 else None, len(rows) - 1]


def to_arr(rows, n):
    a = np.full(n + 1, FULL, dtype=np.int16)
    a[:len(rows)] = rows
    return a


assert abs(rosenfeld(0.1, 1) - 0.2) < 1e-9

CANON = [9, 14, 548]
calib = []
chosen = None
for conv_ in ('A', 'B'):
    for amult_ in (1.0, 0.5):
        r = build(2016, 1e-3 * amult_, conv_)
        calib.append({'conv': conv_, 'alpha_mult': amult_, 'points': pts(r)})
        if pts(r) == CANON and chosen is None:
            chosen = (conv_, amult_)
matched = chosen is not None
conv, amult = chosen if matched else ('A', 1.0)
r20_rows = build(2016, 1e-3 * amult, conv)
ts_rows = build(144, 5e-4 * amult, conv)
tl_rows = build(2016, 5e-4 * amult, conv)
for rows in (r20_rows, ts_rows, tl_rows):
    assert all(b >= a for a, b in zip(rows, rows[1:])), 'table not monotone'
TS = to_arr(ts_rows, 144)
TL = to_arr(tl_rows, 2016)

QS = {0.0: 0, 0.05: 1, 0.10: 2, 0.20: 3}
RT = np.zeros((4, FULL + 1))
for h_, i_ in QS.items():
    for z_ in range(ZMAX + 1):
        RT[i_, z_] = rosenfeld(F + h_, z_)
assert np.all(np.diff(RT[:, :ZMAX + 1], axis=1) <= 1e-15), 'Rosenfeld not decreasing in depth'


def wcount(omit, n):
    R, T = omit.shape
    cs = np.zeros((R, T + 1), dtype=np.int32)
    cs[:, 1:] = np.cumsum(omit, axis=1, dtype=np.int32)
    idx = np.arange(1, T + 1)
    lo = np.maximum(idx - n, 0)
    return (cs[:, idx] - cs[:, lo]).astype(np.int16)


def levels(x, max_h):
    L = [x]
    j = 1
    while (1 << j) <= max_h:
        prev = L[-1]
        s = 1 << (j - 1)
        nxt = prev.copy()
        nxt[:, s:] = np.maximum(prev[:, s:], prev[:, :-s])
        L.append(nxt)
        j += 1
    return L


def runmax(L, H):
    if H == 1:
        return L[0]
    j = H.bit_length() - 1
    base = L[j]
    r = H - (1 << j)
    if r == 0:
        return base
    out = base.copy()
    out[:, r:] = np.maximum(base[:, r:], base[:, :-r])
    return out


def depths(omit, s, e):
    # Depth advised at block t uses observations through block t-1.
    kS = wcount(omit, 144)
    kL = wcount(omit, 2016)
    L = levels(kS, HS[-1])
    prev = None
    for H in HS:
        Z = np.maximum(TS[runmax(L, H)], TL[kL])[:, s - 1:e - 1]
        if prev is not None:
            assert (Z >= prev).all(), 'depth not monotone in H'
        prev = Z
        yield H, Z


def score(omit, dark, qi, s, e, scale=1.0):
    q = np.where(dark[:, s:e], qi, 0)
    res = {}
    prev = None
    for H, Z in depths(omit, s, e):
        lp = A * RT[q, Z]
        u = -np.expm1(np.log1p(-lp).sum(axis=1) * scale)
        if prev is not None:
            assert (u <= prev + 1e-12).all(), 'loss not monotone in H'
        prev = u
        res[H] = (float(u.mean()), float(u.std(ddof=1) / math.sqrt(len(u))))
    return res


def switch_run(h, seed, R=400, D=2016):
    rng = np.random.default_rng(seed)
    T = W + D
    dark = (np.arange(T) >= W)[None, :]
    u = rng.random((R, T), dtype=np.float32)
    omit = u < np.where(dark, h + (1 - h) * E, E)
    return score(omit, dark, QS[h], W, T)


def duty_run(h, d, c, seed, R=40):
    rng = np.random.default_rng(seed)
    T = W + BLOCKS
    off = rng.integers(0, d + c, size=(R, 1))
    dark = ((np.arange(T)[None, :] + off) % (d + c)) < d
    u = rng.random((R, T), dtype=np.float32)
    omit = u < np.where(dark, h + (1 - h) * E, E)
    return score(omit, dark, QS[h], W, T)


def honest_run(seed, R=200, Y=14400):
    rng = np.random.default_rng(seed)
    T = W + Y
    omit = rng.random((R, T), dtype=np.float32) < E
    out = {}
    for H, Z in depths(omit, W, T):
        out[H] = {'median': float(np.median(Z)), 'p90': float(np.percentile(Z, 90)),
                  'full_frac': float((Z == FULL).mean())}
    return out


def grief_run(g, seed, R=40, Y=20160):
    rng = np.random.default_rng(seed)
    T = W + Y
    off = rng.integers(0, 2016, size=(R, 1))
    burst = ((np.arange(T)[None, :] + off) % 2016) < 144
    u = rng.random((R, T), dtype=np.float32)
    ob = u < E
    og = u < np.where(burst, E + g * (1 - E), E)
    base = dict(depths(ob, W, T))
    out = {}
    for H, Zg in depths(og, W, T):
        Zb = base[H]
        assert (Zg >= Zb).all()
        out[H] = {'elevated_frac': float((Zg > Zb).mean()),
                  'full_frac': float((Zg == FULL).mean()),
                  'mean_extra_depth': float((Zg.astype(np.int32) - Zb).mean()),
                  'forfeited_canary_share_per_2016': g * 144 / 2016}
    return out


switch = {h: switch_run(h, 10 + i) for i, h in enumerate((0.05, 0.10, 0.20))}
duty = {}
duty_worst = {}
for h in (0.05, 0.10):
    cells = {}
    for d in D_GRID:
        for c in C_GRID:
            cells[(d, c)] = duty_run(h, d, c, int(h * 1000) * 1000003 + d * 4099 + c)
    duty[h] = cells
    duty_worst[h] = {}
    for H in HS:
        cell = max(cells, key=lambda k: cells[k][H][0] + 2 * cells[k][H][1])
        m, se = cells[cell][H]
        duty_worst[h][H] = {'d': cell[0], 'c': cell[1], 'mean': m, 'se': se, 'mean_plus_2se': m + 2 * se}
honest = honest_run(77)
grief = {g: grief_run(g, 90 + i) for i, g in enumerate((0.05, 0.10, 0.20))}

gate = {}
for H in HS:
    ok10 = (all(switch[h][H][0] + 2 * switch[h][H][1] <= BUDGET for h in (0.05, 0.10))
            and all(duty_worst[h][H]['mean_plus_2se'] <= BUDGET for h in (0.05, 0.10)))
    ok20 = ok10 and switch[0.20][H][0] + 2 * switch[0.20][H][1] <= BUDGET
    gate[H] = {'ok_h_le_10': ok10, 'ok_incl_h20_switch': ok20}
hstar10 = next((H for H in HS if gate[H]['ok_h_le_10']), None)
hstar20 = next((H for H in HS if gate[H]['ok_incl_h20_switch']), None)
freeze_ready = bool(matched and hstar10 is not None
                    and grief[0.10][hstar10]['elevated_frac'] <= 0.5
                    and honest[hstar10]['full_frac'] == 0.0)

report = {
    'schema': 1,
    'calibration': calib,
    'chosen_convention': {'conv': conv, 'alpha_mult': amult, 'matched_canonical_9_14_548': matched},
    'r20_points': pts(r20_rows),
    'ts_points_a5e-4': pts(ts_rows),
    'tl_points_a5e-4': pts(tl_rows),
    'turn230_reference': {'ts_kmax': 25, 'ts_z0': 14, 'tl_points': [9, 14, 544], 'r21_duty_worst_h10': 2.335e-3},
    'turn228_reference': {'duty_worst_h10_H1': 1.482e-3, 'duty_worst_h10_H2016': 2.154e-5, 'grief_g10_elevated_H2016': 0.998},
    'switch': {str(h): {str(H): {'mean': v[0], 'se': v[1]} for H, v in r.items()} for h, r in switch.items()},
    'duty_worst': {str(h): {str(H): v for H, v in r.items()} for h, r in duty_worst.items()},
    'honest': {str(H): v for H, v in honest.items()},
    'grief': {str(g): {str(H): v for H, v in r.items()} for g, r in grief.items()},
    'gate': {str(H): v for H, v in gate.items()},
    'hstar_10': hstar10,
    'hstar_incl_h20': hstar20,
    'freeze_ready': freeze_ready,
    'threat_model': 'Non-validating share h <= 10% on top of the 5% floor; h = 20% switch reported as a disclosed residual, not gated.',
    'proposed_frozen_rule': 'Z = max(T_L[k_L], T_S[max k_S over last H*_10 blocks]); T_S = CP(144, 5e-4), T_L = CP(2016, 5e-4); full validation if either count exceeds its table.',
    'scope': 'Independent blocks; honest omission 0.5%; Rosenfeld exact catch-up; 0.05 attempts/block; full validation scored zero loss; dark miner omits every canary; common random numbers across H; gate uses mean + 2 SE. Advisory depth only, no consensus effect.',
    'source_sha256': hashlib.sha256(open(__file__, 'rb').read()).hexdigest(),
}
print(json.dumps(report, indent=1, sort_keys=True))


def fmt(x):
    return 'None' if x is None else '%.3e' % x


line = 'PASS R24: replica conv=%s amult=%s R20 pts=%s match=%s; TS pts=%s TL pts=%s; H*_10=%s H*_incl20=%s' % (
    conv, amult, pts(r20_rows), matched, pts(ts_rows), pts(tl_rows), hstar10, hstar20)
if hstar10 is not None:
    line += '; at H*: switch h=5/10/20%% = %s/%s/%s; duty worst(+2se) h=5/10%% = %s/%s; honest median=%s full=%.4f; grief g=10%% elevated=%.3f' % (
        fmt(switch[0.05][hstar10][0]), fmt(switch[0.10][hstar10][0]), fmt(switch[0.20][hstar10][0]),
        fmt(duty_worst[0.05][hstar10]['mean_plus_2se']), fmt(duty_worst[0.10][hstar10]['mean_plus_2se']),
        honest[hstar10]['median'], honest[hstar10]['full_frac'], grief[0.10][hstar10]['elevated_frac'])
line += '; R21(H=1) duty worst h=10%% = %s (d=%s,c=%s); freeze_ready=%s' % (
    fmt(duty_worst[0.10][1]['mean']), duty_worst[0.10][1]['d'], duty_worst[0.10][1]['c'], freeze_ready)
print(line)
