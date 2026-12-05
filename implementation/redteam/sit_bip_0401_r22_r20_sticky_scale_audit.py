'''Red-Team R22: SIT-BIP-0401 R20 (Turn 217) versus regime-switching non-validating miners,
and the Turn 220 two-scale counter-rule versus dark/clean duty cycles.

Model (advisory wallet depth only, no consensus effect): independent blocks; honest omission
rate 0.5%; a dark miner of share h omits every canary while dark and includes it while clean;
true catch-up share = 5% floor + h while dark, 5% floor while clean; Rosenfeld catch-up;
0.05 attempts/block (2,628/yr); full validation scores zero loss. Tables: one-sided exact
Clopper-Pearson upper bound at 1e-3 plus the 5% floor, union-bound annual loss.
Rules: r20 = T2016 at 1e-3 (R20 canonical construction); two_scale = max(T144, T2016) at
5e-4 each (Turn 220 counter); sticky = max(T2016, running max of T144 over the last 2,016
blocks) at 5e-4 each (R22 counter).
'''
import hashlib
import json
import math

import numpy as np

N_LONG = 2016
N_SHORT = 144
FLOOR = 0.05
CP_ALPHA = 1e-3
ALPHA = 1e-3
ATTEMPTS_YEAR = 2628
BLOCKS_YEAR = 52560
APB = ATTEMPTS_YEAR / BLOCKS_YEAR
E_HONEST = 0.005
ZMAX = 2000
FULL = ZMAX + 1
T0 = 2 * N_LONG
RULES = ('r20', 'two_scale', 'sticky')


def logcomb(n):
    i = np.arange(1, n + 1, dtype=np.float64)
    return np.concatenate(([0.0], np.cumsum(np.log((n - i + 1) / i))))


def binom_cdf(k, n, p, lcn):
    i = np.arange(k + 1, dtype=np.float64)
    lt = lcn[:k + 1] + i * math.log(p) + (n - i) * math.log1p(-p)
    m = float(lt.max())
    return math.exp(m) * float(np.exp(lt - m).sum())


def cp_upper(k, n, alpha, lcn):
    if k >= n:
        return 1.0
    if k == 0:
        return 1.0 - alpha ** (1.0 / n)
    lo, hi = k / n, 1.0
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        if binom_cdf(k, n, mid, lcn) > alpha:
            lo = mid
        else:
            hi = mid
    return hi


def rosenfeld(q, z):
    if z <= 0 or q >= 0.5:
        return 1.0
    if q <= 0:
        return 0.0
    p = 1.0 - q
    m = np.arange(z + 1, dtype=np.float64)
    lc = np.concatenate(([0.0], np.cumsum(np.log((z - 1 + m[1:]) / m[1:]))))
    s = np.exp(lc + z * math.log(p) + m * math.log(q)) - np.exp(lc + z * math.log(q) + m * math.log(p))
    return min(1.0, max(0.0, 1.0 - float(s.sum())))


def nakamoto(q, z):
    if z <= 0 or q >= 0.5:
        return 1.0
    if q <= 0:
        return 0.0
    p = 1.0 - q
    lam = z * q / p
    k = np.arange(z + 1, dtype=np.float64)
    lf = np.concatenate(([0.0], np.cumsum(np.log(k[1:]))))
    pois = np.exp(-lam + k * math.log(lam) - lf)
    s = float((pois * (1.0 - np.power(q / p, z - k))).sum())
    return min(1.0, max(0.0, 1.0 - s))


def build_table(n, budget, catch):
    lcn = logcomb(n)
    thresh = budget / ATTEMPTS_YEAR
    rows, qs = [], []
    z = 1
    for k in range(n + 1):
        q = cp_upper(k, n, CP_ALPHA, lcn) + FLOOR
        if q >= 0.5:
            break
        while z <= ZMAX and catch(q, z) > thresh:
            z += 1
        if z > ZMAX:
            break
        rows.append(z)
        qs.append(q)
    for k, (zk, q) in enumerate(zip(rows, qs)):
        assert catch(q, zk) <= thresh, ('cell unsafe', n, k)
        assert zk == 1 or catch(q, zk - 1) > thresh, ('cell not minimal', n, k)
        if k:
            assert zk >= rows[k - 1], ('table not monotone', n, k)
    return rows


def points(rows):
    return [rows[0], rows[80] if len(rows) > 80 else None, len(rows) - 1]


def make_lut(rows, n):
    lut = np.full(n + 1, FULL, dtype=np.int32)
    lut[:len(rows)] = rows
    return lut


def p_array(q):
    arr = np.array([rosenfeld(q, z) for z in range(FULL)] + [0.0])
    return np.minimum.accumulate(arr)


def window_counts(O, w):
    R, T = O.shape
    C = np.zeros((R, T + 1), dtype=np.int32)
    C[:, 1:] = np.cumsum(O.astype(np.int32), axis=1)
    k = np.zeros((R, T), dtype=np.int32)
    k[:, w - 1:] = C[:, w:] - C[:, :T - w + 1]
    return k


def sliding_max(x, w):
    out = x.copy()
    span = 1
    while span * 2 <= w:
        nxt = out.copy()
        nxt[:, span:] = np.maximum(out[:, span:], out[:, :-span])
        out = nxt
        span *= 2
    res = out.copy()
    off = w - span
    if off > 0:
        res[:, off:] = np.maximum(out[:, off:], out[:, :-off])
    return res


def simulate(dark, h, R, seed, luts, P_dark, P_clean):
    rng = np.random.default_rng(seed)
    T = dark.size
    O = rng.random((R, T)) < E_HONEST
    if h > 0:
        O |= (rng.random((R, T)) < h) & dark[None, :]
    kL = window_counts(O, N_LONG)
    kS = window_counts(O, N_SHORT)
    z_r20 = luts['L_a'][kL]
    zL2 = luts['L_h'][kL]
    zS2 = luts['S_h'][kS]
    z_two = np.maximum(zL2, zS2)
    z_st = np.maximum(zL2, sliding_max(zS2, N_LONG))
    out = {}
    for name, Z in (('r20', z_r20), ('two_scale', z_two), ('sticky', z_st)):
        L = APB * np.where(dark[None, :], P_dark[Z], P_clean[Z])
        out[name] = (Z, L)
    return out


def check_order(res, start):
    z2 = res['two_scale'][0][:, start:]
    zs = res['sticky'][0][:, start:]
    assert np.all(zs >= z2), 'sticky shallower than two-scale'
    assert np.all(res['sticky'][1][:, start:] <= res['two_scale'][1][:, start:] + 1e-30), 'sticky loss above two-scale'
    for r in RULES:
        assert np.all(np.isfinite(res[r][1])), r


def main():
    tabs = {
        'r20_rosenfeld_a1e-3': build_table(N_LONG, ALPHA, rosenfeld),
        'poisson_a1e-3': build_table(N_LONG, ALPHA, nakamoto),
        'long_rosenfeld_a5e-4': build_table(N_LONG, ALPHA / 2, rosenfeld),
        'short_rosenfeld_a5e-4': build_table(N_SHORT, ALPHA / 2, rosenfeld),
    }
    luts = {
        'L_a': make_lut(tabs['r20_rosenfeld_a1e-3'], N_LONG),
        'L_h': make_lut(tabs['long_rosenfeld_a5e-4'], N_LONG),
        'S_h': make_lut(tabs['short_rosenfeld_a5e-4'], N_SHORT),
    }
    P_clean = p_array(FLOOR)
    P_dark = {h: p_array(FLOOR + h) for h in (0.05, 0.10, 0.20)}

    T = T0 + 2 * N_LONG
    dark = np.zeros(T, dtype=bool)
    res = simulate(dark, 0.0, 500, 11, luts, P_clean, P_clean)
    check_order(res, T0)
    honest = {}
    for r in RULES:
        Z, L = res[r]
        Zs = Z[:, T0:]
        honest[r] = {
            'median_depth': float(np.median(Zs)),
            'p90_depth': float(np.percentile(Zs, 90)),
            'full_validation_fraction': float(np.mean(Zs == FULL)),
            'annual_loss': float(L[:, T0:].mean() * BLOCKS_YEAR),
        }

    switch = {}
    for i, h in enumerate((0.05, 0.10, 0.20)):
        T = T0 + N_LONG
        dark = np.zeros(T, dtype=bool)
        dark[T0:] = True
        res = simulate(dark, h, 1000, 100 + i, luts, P_dark[h], P_clean)
        check_order(res, T0)
        switch[str(h)] = {r: {
            'loss_2016_blocks_after_switch': float(res[r][1][:, T0:].sum(axis=1).mean()),
            'median_depth_first_288': float(np.median(res[r][0][:, T0:T0 + 288])),
        } for r in RULES}

    duty = {}
    worst = {}
    for i, h in enumerate((0.05, 0.10)):
        cells = []
        for d in (6, 24, 72, 144, 432):
            for c in (24, 144, 432, 2016, 4032):
                T = T0 + 6 * N_LONG
                t = np.arange(T)
                dark = (t >= T0) & (((t - T0) % (d + c)) < d)
                res = simulate(dark, h, 200, 1000 + 1000 * i + 10 * d + c, luts, P_dark[h], P_clean)
                check_order(res, T0)
                cell = {'d': d, 'c': c}
                for r in RULES:
                    cell[r] = float(res[r][1][:, T0:].mean() * BLOCKS_YEAR)
                cells.append(cell)
        duty[str(h)] = cells
        worst[str(h)] = {r: max(cells, key=lambda x: x[r]) for r in RULES}

    src = hashlib.sha256(open(__file__, 'rb').read()).hexdigest()
    pts = {k: points(v) for k, v in tabs.items()}
    report = {
        'rule_under_audit': 'SIT-BIP-0401 R20 (Turn 217) plus Turn 220 two-scale counter',
        'table_points_z0_z80_kmax': pts,
        'replica_turn213_rosenfeld_9_14_548': pts['r20_rosenfeld_a1e-3'] == [9, 14, 548],
        'replica_turn209_poisson_8_12_604': pts['poisson_a1e-3'] == [8, 12, 604],
        'short_table_rows': tabs['short_rosenfeld_a5e-4'],
        'honest_e0005': honest,
        'single_switch': switch,
        'duty_cycle_annual_loss': duty,
        'duty_cycle_worst': worst,
        'budget_annual': ALPHA,
        'scope': 'Independent blocks; honest omission 0.5%; Rosenfeld catch-up at 5% floor + h while dark and 5% floor while clean; 0.05 attempts/block; full validation scored zero loss; advisory depth only, no consensus effect. Monte Carlo: 500 honest, 1000 switch and 200 duty runs per scenario.',
        'source_sha256': src,
    }
    print(json.dumps(report, indent=1))
    s10 = switch['0.1']
    w10 = worst['0.1']
    print('PASS R22: tables r20/poisson/T144 points=%s/%s/%s; switch h=10%% loss r20/two/sticky=%.3e/%.3e/%.3e; worst duty h=10%% r20=%.3e(d=%d,c=%d) two=%.3e(d=%d,c=%d) sticky=%.3e(d=%d,c=%d); honest median Z r20/two/sticky=%g/%g/%g; sticky full-validation frac=%.4f' % (
        pts['r20_rosenfeld_a1e-3'], pts['poisson_a1e-3'], pts['short_rosenfeld_a5e-4'],
        s10['r20']['loss_2016_blocks_after_switch'], s10['two_scale']['loss_2016_blocks_after_switch'], s10['sticky']['loss_2016_blocks_after_switch'],
        w10['r20']['r20'], w10['r20']['d'], w10['r20']['c'],
        w10['two_scale']['two_scale'], w10['two_scale']['d'], w10['two_scale']['c'],
        w10['sticky']['sticky'], w10['sticky']['d'], w10['sticky']['c'],
        honest['r20']['median_depth'], honest['two_scale']['median_depth'], honest['sticky']['median_depth'],
        honest['sticky']['full_validation_fraction']))


if __name__ == '__main__':
    main()
