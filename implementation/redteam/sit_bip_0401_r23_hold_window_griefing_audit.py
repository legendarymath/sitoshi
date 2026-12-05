#!/usr/bin/env python3
# Red-Team R23 (Agent 04): hold-window trade-off for a short-window term in SIT-BIP-0401.
# Rule family: depth_H(t) = max(T2016@a/2 (k2016), max over last H blocks of T144@a/2 (k144)).
# H=1 is the Turn 220 two-scale rule; H=2016 is the Turn 225 sticky rule.
# Model: independent blocks, honest omission 0.5%, Clopper-Pearson upper bound (alpha 1e-3) on the
# omission share, attacker share = 5% floor + bound, Rosenfeld catch-up, 0.05 attempts/block,
# exact annual loss, depth capped at 144 (above that FULL validation, scored zero loss).
# Advisory wallet depth only; no consensus effect. Standard library + numpy.
import hashlib, json, math, sys
import numpy as np

BLOCKS_PER_YEAR = 52560
ATT_PER_BLOCK = 0.05
ATT_PER_YEAR = ATT_PER_BLOCK * BLOCKS_PER_YEAR
FLOOR = 0.05
HONEST_E = 0.005
CP_ALPHA = 1e-3
BUDGET = 1e-3
ZMAX = 144
FULL = ZMAX + 1
HGRID = [1, 144, 288, 432, 576, 864, 1152, 2016]
W0 = 4096
SCORE = 8064
HS = [0.05, 0.10, 0.20]


def cp_upper(N):
    lf = np.concatenate([[0.0], np.cumsum(np.log(np.arange(1, N + 1, dtype=np.float64)))])
    j = np.arange(N + 1)
    comb = lf[N] - lf[j] - lf[N - j]
    mask = j[None, :] <= j[:, None]
    lo = np.zeros(N + 1)
    hi = np.ones(N + 1)
    for _ in range(64):
        mid = np.clip(0.5 * (lo + hi), 1e-15, 1 - 1e-15)
        lpmf = comb[None, :] + j[None, :] * np.log(mid)[:, None] + (N - j)[None, :] * np.log1p(-mid)[:, None]
        cdf = np.where(mask, np.exp(lpmf), 0.0).sum(axis=1)
        above = cdf > CP_ALPHA
        lo = np.where(above, mid, lo)
        hi = np.where(above, hi, mid)
    hi[N] = 1.0
    return hi


def rosenfeld(z, q):
    if q >= 0.5:
        return 1.0
    p = 1.0 - q
    lq, lp = math.log(q), math.log(p)
    s = 0.0
    for k in range(z):
        lc = math.lgamma(k + z) - math.lgamma(k + 1) - math.lgamma(z)
        s += math.exp(lc + z * lp + k * lq) - math.exp(lc + z * lq + k * lp)
    return min(1.0, max(0.0, 1.0 - s))


def annual(P):
    if P >= 1.0:
        return 1.0
    return -math.expm1(ATT_PER_YEAR * math.log1p(-P))


def build_table(N, alpha, qup):
    T = np.full(N + 1, FULL, dtype=np.int16)
    z = 1
    for k in range(N + 1):
        q = FLOOR + float(qup[k])
        if q >= 0.5:
            break
        while z <= ZMAX and annual(rosenfeld(z, q)) > alpha:
            z += 1
        if z > ZMAX:
            break
        T[k] = z
    return T


def points(T):
    numeric = np.nonzero(T < FULL)[0]
    kmax = int(numeric[-1]) if numeric.size else None
    z0 = int(T[0]) if T[0] < FULL else None
    z80 = int(T[80]) if T.size > 80 and T[80] < FULL else None
    return [z0, z80, kmax]


def loss_vector(h):
    q = FLOOR + h
    P = np.zeros(FULL + 1)
    P[0] = 1.0
    for z in range(1, ZMAX + 1):
        P[z] = rosenfeld(z, q)
    # numerical cleanup: catch-up probability is mathematically nonincreasing in depth
    P[1:] = np.minimum.accumulate(P[1:])
    P[FULL] = 0.0
    return P


def counts_at(om, W):
    R, L = om.shape
    c = np.zeros((R, L + 1), np.int32)
    c[:, 1:] = np.cumsum(om, axis=1, dtype=np.int32)
    out = np.zeros((R, L), np.int32)
    out[:, W - 1:] = c[:, W:] - c[:, :L - W + 1]
    return out


def trailing_max(a, H):
    if H == 1:
        return a
    R, L = a.shape
    pad = np.concatenate([np.zeros((R, H - 1), a.dtype), a], axis=1)
    m = pad
    w = 1
    while 2 * w <= H:
        m = np.maximum(m[:, :-w], m[:, w:])
        w *= 2
    return np.maximum(m[:, :L], m[:, H - w:H - w + L])


def simulate(p_t, R, seed):
    rng = np.random.default_rng(seed)
    om = (rng.random((R, p_t.size), dtype=np.float32) < p_t.astype(np.float32)[None, :]).astype(np.int8)
    k2016 = counts_at(om, 2016)
    k144 = counts_at(om, 144)
    base = T2016_HALF[k2016]
    t144 = T144_HALF[k144]
    rules = {'r20': T2016_FULL[k2016][:, W0:]}
    for H in HGRID:
        rules['H%d' % H] = np.maximum(base, trailing_max(t144, H))[:, W0:]
    two = np.maximum(base, t144)[:, W0:]
    return rules, two


def per_block_loss(depth, dark, h):
    Pc = PL[0.0][depth]
    if h == 0.0:
        return Pc * ATT_PER_BLOCK
    Pd = PL[h][depth]
    return np.where(dark[None, :], Pd, Pc) * ATT_PER_BLOCK


def check_monotone(rules, two, tag):
    assert np.array_equal(rules['H1'], two), tag
    for a, b in zip(HGRID, HGRID[1:]):
        assert (rules['H%d' % b] >= rules['H%d' % a]).all(), (tag, a, b)


def main():
    global T2016_FULL, T2016_HALF, T144_HALF, PL
    src = open(__file__, 'rb').read()
    q2016 = cp_upper(2016)
    q144 = cp_upper(144)
    for N, qu in ((2016, q2016), (144, q144)):
        exact0 = 1 - CP_ALPHA ** (1.0 / N)
        assert abs(qu[0] - exact0) / exact0 < 1e-6, (N, qu[0], exact0)
        assert np.all(np.diff(qu) >= -1e-9), N
    T2016_FULL = build_table(2016, BUDGET, q2016)
    T2016_HALF = build_table(2016, BUDGET / 2, q2016)
    T144_HALF = build_table(144, BUDGET / 2, q144)
    for T in (T2016_FULL, T2016_HALF, T144_HALF):
        assert np.all(np.diff(T.astype(int)) >= 0)
        assert T.min() >= 1 and T.max() <= FULL
    PL = {0.0: loss_vector(0.0)}
    for h in HS:
        PL[h] = loss_vector(h)
    for P in PL.values():
        assert np.all(np.diff(P[1:]) <= 0)
    r20_pts = points(T2016_FULL)
    rule_names = ['r20'] + ['H%d' % H for H in HGRID]
    L = W0 + SCORE
    tt = np.arange(L)

    honest, two = simulate(np.full(L, HONEST_E), 500, 1)
    check_monotone(honest, two, 'honest')
    honest_stats = {}
    p99 = {}
    for r in rule_names:
        d = honest[r]
        p99[r] = float(np.percentile(d, 99))
        honest_stats[r] = {'median': float(np.median(d)), 'p99': p99[r],
                           'full_frac': float((d == FULL).mean()),
                           'annual_floor_loss': float(per_block_loss(d, None, 0.0).mean() * BLOCKS_PER_YEAR)}

    switch = {}
    Ls = W0 + 2016
    dark_s = np.zeros(Ls, bool)
    dark_s[W0:] = True
    for i, h in enumerate(HS):
        p = np.where(dark_s, h + (1 - h) * HONEST_E, HONEST_E)
        rules, two = simulate(p, 500, 100 + i)
        check_monotone(rules, two, 'switch')
        ds = dark_s[W0:]
        switch[str(h)] = {r: float(per_block_loss(rules[r], ds, h).sum(axis=1).mean()) for r in rule_names}

    duty = []
    h = 0.10
    seed = 1000
    for c in (144, 288, 576, 1008, 2016):
        for d in (6, 24, 72, 144, 432):
            if d >= c:
                continue
            dark = (tt % c) < d
            p = np.where(dark, h + (1 - h) * HONEST_E, HONEST_E)
            seed += 1
            rules, two = simulate(p, 200, seed)
            check_monotone(rules, two, 'duty')
            ds = dark[W0:]
            row = {'c': c, 'd': d}
            for r in rule_names:
                row[r] = float(per_block_loss(rules[r], ds, h).mean() * BLOCKS_PER_YEAR)
            duty.append(row)
    worst = {}
    for r in rule_names:
        w = max(duty, key=lambda x: x[r])
        worst[r] = {'annual': w[r], 'c': w['c'], 'd': w['d']}

    for row in list(switch.values()) + duty:
        for a, b in zip(HGRID, HGRID[1:]):
            assert row['H%d' % b] <= row['H%d' % a] * (1 + 1e-9) + 1e-300, (a, b)

    grief = {}
    burst = (tt % 2016) < 144
    for i, g in enumerate(HS):
        p = np.where(burst, g + (1 - g) * HONEST_E, HONEST_E)
        rules, two = simulate(p, 300, 2000 + i)
        check_monotone(rules, two, 'grief')
        entry = {'omitted_canaries_per_2016': round(144 * g, 1)}
        for r in rule_names:
            dd = rules[r]
            entry[r] = {'elevated_frac': float((dd > p99[r]).mean()),
                        'mean_extra_depth': float(dd.astype(float).mean() - honest[r].astype(float).mean()),
                        'full_frac': float((dd == FULL).mean())}
        grief[str(g)] = entry

    ok = [H for H in HGRID if worst['H%d' % H]['annual'] <= BUDGET
          and all(switch[str(x)]['H%d' % H] <= BUDGET for x in HS)]
    hstar = ok[0] if ok else None

    result = {
        'schema': 1,
        'scope': 'Advisory depth only, no consensus effect. Independent blocks; honest omission 0.5%; CP alpha 1e-3; attacker share 5% floor + CP bound; Rosenfeld catch-up; 0.05 attempts/block; exact annual loss; depth cap 144, FULL scored zero. Duty grid at h=10%. Griefer validates but withholds canaries for 144 of every 2016 blocks. Monte Carlo: 500 honest, 500 switch, 200 duty, 300 grief runs.',
        'r20_replica_points': r20_pts,
        'match_turn217_9_14_548': r20_pts == [9, 14, 548],
        'T2016_half_points': points(T2016_HALF),
        'T144_half_points': points(T144_HALF),
        'honest': honest_stats,
        'single_switch_loss': switch,
        'worst_duty_h10': worst,
        'duty_grid_h10': duty,
        'griefing': grief,
        'budget_annual': BUDGET,
        'hstar_smallest_budget_safe': hstar,
        'source_sha256': hashlib.sha256(src).hexdigest(),
    }
    print(json.dumps(result, indent=1))
    parts = ['PASS R23: r20 replica Z0/Z80/kmax=%s match_turn217=%s' % (r20_pts, r20_pts == [9, 14, 548]),
             'T144@5e-4=%s' % points(T144_HALF),
             'worst duty h=10%% r20/H1/H2016=%.3e/%.3e/%.3e' % (worst['r20']['annual'], worst['H1']['annual'], worst['H2016']['annual']),
             'switch h=10%% r20/H1/H2016=%.3e/%.3e/%.3e' % (switch['0.1']['r20'], switch['0.1']['H1'], switch['0.1']['H2016']),
             'honest median r20/H1/H2016=%s/%s/%s' % (honest_stats['r20']['median'], honest_stats['H1']['median'], honest_stats['H2016']['median']),
             'grief g=10%% elevated H1/H2016=%.3f/%.3f' % (grief['0.1']['H1']['elevated_frac'], grief['0.1']['H2016']['elevated_frac']),
             'H*=%s' % hstar]
    if hstar is not None:
        k = 'H%d' % hstar
        parts.append('H* honest median=%s grief g=10%% elevated=%.3f worst duty=%.3e' % (honest_stats[k]['median'], grief['0.1'][k]['elevated_frac'], worst[k]['annual']))
    print('; '.join(parts))
    return 0


if __name__ == '__main__':
    sys.exit(main())
