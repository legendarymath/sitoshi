#!/usr/bin/env python3
'''SIT-BIP-0401 R19: count every canary omission; the paid-bid multiplier M sets usability, not safety.

Answers Red-Team R19 (Turn 203). R17.3 dropped omissions lacking R17.1 evidence, and a
non-validating miner decides whether its own block carries evidence, so it could leave
both the numerator and the denominator. R19 rules:
  R19.1 Count: every block in the 2,016-block window that lacks the canary is an omission.
        R17.1 evidence becomes a sponsor-side diagnostic and never enters the count.
        A block whose contents the wallet cannot read counts as an omission.
  R19.2 Bid: the canary pays M x the R17.2 guidance (rank 110 of the last 144 block minima).
  R19.3 Depth: Z = Z_R16(k) with n = 2,016; beyond the table, advise full validation.
        R18.2's CP lookup is superseded because n is always 2,016 under R19.1.
Checks: (a) exhaustive per-block strategy enumeration shows the R19 count is never below
the attacker's own block count; (b) expected annual loss is nonincreasing in the honest
omission rate e, so safety is fixed at e = 0 and M cannot weaken it; (c) the e = 0
composed loss stays within alpha + worst R16 cell; (d) depth cost of honest omissions,
with an illustrative, unmeasured lognormal fee model for choosing M.
Assumption carried from R13/R16: a non-validating miner cannot include the canary.
Pure standard library. Advisory SPV depth only; no consensus effect.
'''
import hashlib, itertools, json, math

N = 2016
ALPHA = 1e-3
FLOOR = 0.05
ATTEMPTS = 2628
ZCAP = 144
TARGET = 1e-3
GUIDANCE_Q = 110 / 144
QUIET_SPONSOR_BTC = 0.01137024  # Turn 196, bid = 1 x guidance

_LC = {}


def logc(n):
    if n not in _LC:
        _LC[n] = [math.log(n - i) - math.log(i + 1) for i in range(n)]
    return _LC[n]


def pmf_list(n, p, kmax):
    kmax = min(kmax, n)
    if p <= 0.0:
        return [1.0] + [0.0] * kmax
    if p >= 1.0:
        return [0.0] * kmax + [1.0 if kmax == n else 0.0]
    lc = logc(n)
    lp = n * math.log1p(-p)
    lr = math.log(p) - math.log1p(-p)
    out = [math.exp(lp)]
    for i in range(kmax):
        lp += lc[i] + lr
        out.append(math.exp(lp))
    return out


def binom_cdf(k, n, p):
    return min(1.0, sum(pmf_list(n, p, k)))


def cp_upper(k, n=N, alpha=ALPHA):
    if k >= n:
        return 1.0
    lo, hi = k / n, 1.0
    for _ in range(55):
        mid = 0.5 * (lo + hi)
        if binom_cdf(k, n, mid) > alpha:
            lo = mid
        else:
            hi = mid
    return hi


def attacker_p(q, z):
    if q >= 0.5:
        return 1.0
    p = 1.0 - q
    lam = z * q / p
    s = 1.0
    term = math.exp(-lam)
    for k in range(z + 1):
        if k > 0:
            term *= lam / k
        s -= term * (1.0 - (q / p) ** (z - k))
    return min(1.0, max(0.0, s))


_ANN = {}


def annual(q, z):
    key = (round(q, 12), z)
    if key in _ANN:
        return _ANN[key]
    pz = attacker_p(q, z)
    v = 1.0 if pz >= 1.0 else -math.expm1(ATTEMPTS * math.log1p(-pz))
    _ANN[key] = v
    return v


def build_table():
    zs, cps = [], []
    z = 1
    k = 0
    while k <= N:
        c = cp_upper(k)
        q = c + FLOOR
        while z <= ZCAP and annual(q, z) > TARGET:
            z += 1
        if z > ZCAP:
            break
        zs.append(z)
        cps.append(c)
        k += 1
    return zs, cps


def composed(h, e, zs):
    kmax = len(zs) - 1
    p = h + (1.0 - h) * e
    q = h + FLOOR
    pm = pmf_list(N, p, kmax)
    return sum(w * annual(q, zs[k]) for k, w in enumerate(pm) if w > 0.0)


def r17_hide_loss(h, e, zs, ev=0.5):
    kmax = len(zs) - 1
    keep = 1.0 - e * (1.0 - ev)
    n_dec = max(1, round((1.0 - h) * N * keep))
    p = e * ev / keep
    pm = pmf_list(n_dec, p, n_dec)
    q = h + FLOOR
    tot = 0.0
    for k, w in enumerate(pm):
        kp = round(k * N / n_dec)
        if kp > kmax or w == 0.0:
            continue
        tot += w * annual(q, zs[kp])
    return tot


def median_k(n, p):
    acc = 0.0
    for k, w in enumerate(pmf_list(n, p, n)):
        acc += w
        if acc >= 0.5:
            return k
    return n


def exhaustive(nb=7):
    # I honest includes; E honest omits with R17.1 evidence; U honest omits without evidence;
    # S attacker omits and shows evidence; H attacker omits and hides evidence.
    below, escapes, total = 0, 0, 0
    for combo in itertools.product('IEUSH', repeat=nb):
        a = combo.count('S') + combo.count('H')
        count_all = nb - combo.count('I')
        r17 = combo.count('E') + combo.count('S')
        total += 1
        if count_all < a:
            below += 1
        if a > 0 and r17 < a:
            escapes += 1
    return {'blocks': nb, 'total': total, 'count_below_attacker': below, 'r17_escapes': escapes}


def phi(x):
    return 0.5 * (1.0 + math.erf(x / math.sqrt(2.0)))


def inv_phi(u):
    lo, hi = -10.0, 10.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if phi(mid) < u:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def zkey(mk, zs):
    return zs[mk] if mk < len(zs) else None


def main():
    zs, cps = build_table()
    kmax = len(zs) - 1
    max_cell = max(annual(cps[k] + FLOOR, zs[k]) for k in range(kmax + 1))
    assert all(zs[k] <= zs[k + 1] for k in range(kmax))
    assert zs[-1] <= ZCAP and max_cell <= TARGET

    ex = exhaustive()
    assert ex['count_below_attacker'] == 0 and ex['r17_escapes'] > 0

    hs = [i * 0.0025 for i in range(161)]
    es = [0.0, 0.005, 0.02, 0.05, 0.10]
    loss = {e: [composed(h, e, zs) for h in hs] for e in es}
    for i in range(len(hs)):
        for a, b in zip(es, es[1:]):
            assert loss[b][i] <= loss[a][i] * (1.0 + 1e-9) + 1e-18, (hs[i], a, b)
    sup0 = max(loss[0.0])
    arg0 = hs[loss[0.0].index(sup0)]
    bound = ALPHA + max_cell
    assert sup0 <= bound
    sups = {str(e): max(loss[e]) for e in es}

    r19_h10 = composed(0.10, 0.005, zs)
    r17_h10 = r17_hide_loss(0.10, 0.005, zs)
    assert r19_h10 < r17_h10
    r19_mz_h10 = zkey(median_k(N, 0.10 + 0.9 * 0.005), zs)

    use = {}
    prev = 0
    for e in [0.005, 0.01, 0.02, 0.05, 0.10, 1.0 - GUIDANCE_Q]:
        mk = median_k(N, e)
        mz = zkey(mk, zs)
        val = mz if mz is not None else 10 ** 9
        assert val >= prev
        prev = val
        use['%.4f' % e] = {'median_k': mk, 'median_z': mz}

    zq = inv_phi(GUIDANCE_Q)
    fee = {}
    for s in (0.5, 1.0, 1.5):
        rows = {}
        m_ok = None
        last = 1.0
        for m in (1, 2, 3, 5, 8, 10):
            ef = 1.0 - phi(zq + math.log(m) / s)
            assert ef <= last + 1e-15
            last = ef
            e = 0.005 + (1.0 - 0.005) * ef
            mz = zkey(median_k(N, e), zs)
            rows[str(m)] = {'e_fee': ef, 'median_z_h0': mz, 'sponsor_btc_per_period': round(m * QUIET_SPONSOR_BTC, 8)}
            if m_ok is None and mz is not None and mz <= 12:
                m_ok = m
        fee['sigma=%.1f' % s] = {'rows': rows, 'least_M_median_z_le_12': m_ok}

    src = hashlib.sha256(open(__file__, 'rb').read()).hexdigest()
    report = {
        'rule': 'SIT-BIP-0401 R19 count-all omissions + M x guidance bid',
        'r16_table': {'kmax': kmax, 'z0': zs[0], 'z80': zs[80], 'z_kmax': zs[-1], 'cp0': cps[0],
                      'cp_kmax': cps[-1], 'max_cell_loss': max_cell,
                      'matches_turn205_replica': kmax == 604 and zs[0] == 8 and zs[80] == 12},
        'exhaustive_strategies': ex,
        'composed_loss': {'h_grid': '0..0.40 step 0.0025', 'sup_by_e': sups, 'sup_e0': sup0,
                          'argmax_h_e0': arg0, 'bound_alpha_plus_cell': bound,
                          'nonincreasing_in_e': True},
        'turn203_comparison_h10_e0005': {'r19_loss': r19_h10, 'r17_hide_loss_replica': r17_h10,
                                         'r19_median_z': r19_mz_h10},
        'honest_omission_depth_h0': use,
        'illustrative_lognormal_fee_model': fee,
        'scope': 'Independent Bernoulli omissions over 2,016 blocks; whitepaper catch-up loss at h + 5% floor; 2,628 attempts/yr; beyond-table counts scored as full validation; lognormal block-minimum model is illustrative, not measured. Advisory only.',
        'source_sha256': src,
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    nstrat = ex['total']
    nesc = ex['r17_escapes']
    print('PASS SIT-BIP-0401 R19: kmax=%d Z0/Z80=%d/%d; strategies=%d count_all<attacker=0 r17_escapes=%d; loss nonincreasing in e over %dx%d; sup e=0 %.3e at h=%.4f (bound %.3e); h=10%% e=0.5%% R19 %.3e (median Z %s) vs R17.3-hide %.3e' % (kmax, zs[0], zs[80], nstrat, nesc, len(hs), len(es), sup0, arg0, bound, r19_h10, r19_mz_h10, r17_h10))


if __name__ == '__main__':
    main()
