#!/usr/bin/env python3
'''SIT-BIP-0401 R20: consolidated canonical advisory-depth rule (Architect, specs/drafts).

Normative text (advisory wallet policy; no consensus effect):
R20.1 Window. W is the 2,016 most recent blocks on the active chain.
R20.2 Count. k is the number of blocks in W that do not contain the canary.
      An unreadable block counts as an omission. R17.1 fee evidence is a
      sponsor diagnostic only and never removes a block from k (R19.1).
R20.3 Bid. The sponsor bids M times the R17.2 guidance feerate. M changes
      usable depth only, never the loss bound (R19.2).
R20.4 Depth. Advisory depth is T[k]. If k >= len(T) the wallet fully
      validates. T[k] is the maximum over {Satoshi Poisson, Rosenfeld exact}
      x {exact annual, union annual} of the least z <= 144 whose annual loss
      over 2,628 attempts is <= 1e-3 at q = CP_upper(k, 2016; 1e-3) + 0.05.
      T ends at the smallest last numeric count among the four (R19.4).
R20.5 Identity. T is identified by sha256 over the canonical JSON printed
      below (sorted keys, no whitespace). Any other table is non-conforming.

This script rebuilds T with the standard library only, searches 36 parameter
variants for the origin of Turn 197's (8, 13, 588), checks that T dominates
the Turn 197 and Turn 205 tables, and evaluates count-all annual loss for a
non-validating miner with share h under both catch-up models.
'''
import hashlib
import json
import math

N = 2016
FLOOR = 0.05
TARGET = 1e-3
ATTEMPTS = 2628
CP_ALPHA = 1e-3
ZMAX = 144
KSCAN = 700
LOGR = [math.log((N - j) / (j + 1)) for j in range(N)]
LG = [math.lgamma(i + 1) for i in range(N + 1)]
T197 = (8, 13, 588)
T205 = (8, 12, 604)
T213 = (9, 14, 548)


def binom_cdf(k, th):
    if th >= 1.0:
        return 1.0
    lr = math.log(th) - math.log1p(-th)
    l = N * math.log1p(-th)
    m = l
    acc = 1.0
    for j in range(k):
        l += LOGR[j] + lr
        if l > m:
            acc = acc * math.exp(m - l) + 1.0
            m = l
        else:
            acc += math.exp(l - m)
    return min(1.0, math.exp(m + math.log(acc)))


def cp_upper(k, alpha):
    lo, hi = k / N, 1.0
    for _ in range(56):
        mid = 0.5 * (lo + hi)
        if binom_cdf(k, mid) > alpha:
            lo = mid
        else:
            hi = mid
    return hi


def p_satoshi(q, z):
    p = 1.0 - q
    lam = z * q / p
    ratio = q / p
    pois = math.exp(-lam)
    s = 1.0
    for i in range(z + 1):
        if i:
            pois *= lam / i
        s -= pois * (1.0 - ratio ** (z - i))
    return max(s, 0.0)


def p_rosenfeld(q, z):
    p = 1.0 - q
    lp, lq = math.log(p), math.log(q)
    s = 1.0
    for m in range(z):
        lc = math.lgamma(m + z) - math.lgamma(m + 1) - math.lgamma(z)
        s -= math.exp(lc + z * lp + m * lq) - math.exp(lc + z * lq + m * lp)
    return max(s, 0.0)


MODELS = {'poisson': p_satoshi, 'rosenfeld': p_rosenfeld}


def threshold(loss, attempts):
    if loss == 'exact':
        return -math.expm1(math.log1p(-TARGET) / attempts)
    return TARGET / attempts


def annual(P):
    if P <= 0.0:
        return 0.0
    if P >= 1.0:
        return 1.0
    return -math.expm1(ATTEMPTS * math.log1p(-P))


def build_table(model, cps, thr):
    f = MODELS[model]
    out = []
    z = 1
    for q0 in cps:
        q = q0 + FLOOR
        if q >= 0.5:
            break
        while z <= ZMAX and f(q, z) > thr:
            z += 1
        if z > ZMAX:
            break
        out.append(z)
    return out


def pmf(K, r):
    return math.exp(LG[N] - LG[K] - LG[N - K] + K * math.log(r) + (N - K) * math.log1p(-r))


def interval_prob(a, b, r):
    return sum(pmf(K, r) for K in range(a, b + 1))


def sup_interval(a, b):
    best_p, best_r = 0.0, 0.0
    for i in range(1, 1000):
        r = i / 2000.0
        p = interval_prob(a, b, r)
        if p > best_p:
            best_p, best_r = p, r
    lo, hi = max(1e-6, best_r - 5e-4), best_r + 5e-4
    for i in range(201):
        r = lo + (hi - lo) * i / 200.0
        p = interval_prob(a, b, r)
        if p > best_p:
            best_p, best_r = p, r
    return best_p, best_r


def count_all_loss(T, f, h, e):
    # Count-all: the miner's own blocks lack the canary, so they always count.
    rho = h + (1.0 - h) * e
    q = h + FLOOR
    cache = {}
    if rho <= 0.0:
        probs = [1.0] + [0.0] * (len(T) - 1)
    else:
        probs = [pmf(K, rho) for K in range(len(T))]
    loss = 0.0
    cum = 0.0
    med = None
    for K, pk in enumerate(probs):
        z = T[K]
        if z not in cache:
            cache[z] = annual(f(q, z))
        loss += pk * cache[z]
        cum += pk
        if med is None and cum >= 0.5:
            med = z
    return loss, med


def main():
    cps = {a: [cp_upper(k, a) for k in range(KSCAN)] for a in (1e-3, 5e-4, 1e-4)}
    base = cps[CP_ALPHA]
    assert abs(base[0] - (1.0 - CP_ALPHA ** (1.0 / N))) < 1e-12
    assert abs(base[0] - 0.003420602276963756) < 1e-9

    variants = {}
    for model in MODELS:
        for loss in ('exact', 'union'):
            Z = build_table(model, base, threshold(loss, ATTEMPTS))
            assert 80 < len(Z) < KSCAN, (model, loss, len(Z))
            variants[model + '/' + loss] = Z
    kmax = min(len(Z) for Z in variants.values()) - 1
    T = [max(Z[k] for Z in variants.values()) for k in range(kmax + 1)]
    assert all(T[k] <= T[k + 1] for k in range(kmax))

    worst_cell = 0.0
    for k in range(kmax + 1):
        q = base[k] + FLOOR
        for f in MODELS.values():
            worst_cell = max(worst_cell, annual(f(q, T[k])))
    assert worst_cell <= TARGET * (1 + 1e-9), worst_cell

    pe = variants['poisson/exact']
    assert all(T[k] >= pe[k] for k in range(kmax + 1))
    pts = (T[0], T[80], kmax)
    for ref in (T197, T205):
        assert pts[0] >= ref[0] and pts[1] >= ref[1] and pts[2] <= ref[2], (pts, ref)
    extra = [T[k] - pe[k] for k in range(kmax + 1)]

    grid = []
    for a in (1e-3, 5e-4, 1e-4):
        for att in (1314, 2628, 5256):
            for model in MODELS:
                for loss in ('exact', 'union'):
                    Z = build_table(model, cps[a], threshold(loss, att))
                    grid.append({'cp_alpha': a, 'attempts': att, 'model': model, 'loss': loss,
                                 'points': [Z[0] if Z else None, Z[80] if len(Z) > 80 else None, len(Z) - 1],
                                 'truncated': len(Z) >= KSCAN})
    m197 = [g for g in grid if tuple(g['points']) == T197 and not g['truncated']]
    m205 = [g for g in grid if tuple(g['points']) == T205 and not g['truncated']]

    adv = {}
    if len(pe) - 1 > kmax:
        p, r = sup_interval(kmax + 1, len(pe) - 1)
        adv['vs_turn205_table'] = {'counts': [kmax + 1, len(pe) - 1], 'sup_window_prob': p, 'at_rate': r,
                                   'direction': 'numeric depth becomes full validation'}
    if T197[2] > kmax:
        p, r = sup_interval(kmax + 1, T197[2])
        adv['vs_turn197_table'] = {'counts': [kmax + 1, T197[2]], 'sup_window_prob': p, 'at_rate': r,
                                   'direction': 'numeric depth becomes full validation'}

    hgrid = [i * 0.0025 for i in range(161)]
    hid = {}
    sup_all = 0.0
    for model, f in MODELS.items():
        for e in (0.0, 0.005):
            best = (0.0, 0.0)
            for h in hgrid:
                L, _ = count_all_loss(T, f, h, e)
                if L > best[0]:
                    best = (L, h)
            hid[model + '_e' + str(e)] = {'sup_loss': best[0], 'argmax_h': best[1]}
            sup_all = max(sup_all, best[0])
        L10, med10 = count_all_loss(T, f, 0.10, 0.005)
        L10p, med10p = count_all_loss(pe, f, 0.10, 0.005)
        hid[model + '_h10_e0005'] = {'canonical_loss': L10, 'canonical_median_z': med10,
                                     'poisson_table_loss': L10p, 'poisson_table_median_z': med10p}
    assert sup_all <= 2 * TARGET, sup_all
    t209 = hid['poisson_h10_e0005']
    t209_replica = abs(t209['poisson_table_loss'] - 4.6305692e-05) < 1e-08 and t209['poisson_table_median_z'] == 19

    canon = {'rule': 'SIT-BIP-0401 R20.4', 'window': N, 'floor': FLOOR, 'target': TARGET,
             'attempts': ATTEMPTS, 'cp_alpha': CP_ALPHA, 'zmax': ZMAX,
             'models': sorted(variants), 'T': T}
    digest = hashlib.sha256(json.dumps(canon, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    with open(__file__, 'rb') as fh:
        src = hashlib.sha256(fh.read()).hexdigest()

    report = {
        'rule': 'SIT-BIP-0401 R20 consolidated (R19.1 + R19.2 + R19.4, R20.5 identity)',
        'canonical': {'z0': T[0], 'z80': T[80], 'kmax': kmax, 'sha256': digest,
                      'table': ' '.join(str(z) for z in T)},
        'match_turn213_points': list(pts) == list(T213),
        'variants': {n: [Z[0], Z[80], len(Z) - 1] for n, Z in variants.items()},
        'worst_cell_loss': worst_cell,
        'extra_vs_poisson_exact': {'mean': sum(extra) / len(extra), 'max': max(extra)},
        'turn197_origin_matches': m197,
        'turn205_origin_matches': m205,
        'origin_grid': grid,
        'advice_change': adv,
        'count_all_hiding_miner': hid,
        'count_all_sup_loss': sup_all,
        'turn209_replica': t209_replica,
        'scope': 'Independent Bernoulli omissions over 2,016 blocks; one-sided exact CP bound; q = CP + 5% floor; '
                 '2,628 attempts/yr; counts beyond kmax mean full validation (loss 0); h grid 0..0.40 step 0.0025. '
                 'Turn 197 table known only at three points. Advisory only, no consensus effect.',
        'source_sha256': src,
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    vs = ','.join('%s=%d/%d/%d' % (n, Z[0], Z[80], len(Z) - 1) for n, Z in sorted(variants.items()))
    r10 = hid['rosenfeld_h10_e0005']
    line = ('PASS SIT-BIP-0401 R20: canonical Z0/Z80/kmax=%d/%d/%d match_turn213=%s sha256=%s; variants %s; '
            'turn197 origin matches=%d of %d; T>=poisson/exact everywhere, mean extra=%.3f; '
            'count_all sup loss=%.3e (bound 2e-3); h=10%% e=0.5%% rosenfeld loss=%.3e median Z=%s; turn209 replica=%s') % (
        T[0], T[80], kmax, list(pts) == list(T213), digest[:16], vs, len(m197), len(grid),
        sum(extra) / len(extra), sup_all, r10['canonical_loss'], r10['canonical_median_z'], t209_replica)
    print(line)


if __name__ == '__main__':
    main()
