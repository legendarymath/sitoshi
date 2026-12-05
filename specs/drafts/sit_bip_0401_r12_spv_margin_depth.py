#!/usr/bin/env python3
# SIT-BIP-0401 R12: published SPV floor, pickup-corrected canary bound, published old-node depth.
#
# Normative changes over R11 (Turn 151):
#  R12.1 Effective extension share x_U = max(s, CP97.5(c, n)), s = 5% published floor on
#        sum_i h_i (1 - exp(-w_i/600)). The coinbase-only count c may raise x_U, never lower it
#        (Turn 149: a padded validationless pool is invisible to c).
#  R12.2 Old-miner share h_U = min(1, CP97.5(k, n) / pi), pi = published canary pickup-and-coverage
#        floor. Canaries must pay at least the published canary feerate F (Turn 148: a 10 sat/vB
#        mining floor dropped a 400-sat canary that a 1 sat/vB miner included).
#  R12.3 Gate: annual_loss(h_U, h_U + x_U, Z) <= 1e-3/yr using the per-template opportunity count
#        (N * h_old attempts per year), the convention of Turns 134/139/143. Joint false pass <= 5%
#        (Bonferroni 2 x 2.5%).
#  R12.4 The release publishes Z, the smallest old-node confirmation depth that passes R12.3 on the
#        observed window, or extends observation by whole 2,016-block periods until Z = 6 passes.
#  R12.5 Turn 138's suspect-block rule is NOT adopted (Turn 154: every R10 canary would freeze
#        upgraded wallets; the R10 single release already rejects over-cap blocks after activation).
#  R12.6 k_max is derived from h* at run time, never hard-coded (Turn 149).
import hashlib, json, math
from fractions import Fraction
from math import comb

N_YEAR = 52560
BUDGET = 1e-3
ALPHA = 0.025
S_FLOOR = 0.05
WINDOW = 2016
PICKUPS = [('1', 1.0), ('1/2', 0.5), ('1/5', 0.2)]


def p_depth(e, z):
    # Exact ballot closed form: invalid branch starts at lead 1, old/SPV share e extends it,
    # first-seen tie keeps it, it dies when the valid branch is strictly longer.
    e = Fraction(e)
    q = 1 - e
    tail = Fraction(1)
    for k in range(z - 1):
        tail -= Fraction(comb(2 * k + 2, k), k + 1) * e ** k * q ** (k + 2)
    return tail


def p_depth_dp(e, z):
    e = Fraction(e)
    q = 1 - e
    states = {(1, 1): Fraction(1)}
    win = Fraction(0)
    while states:
        nxt = {}
        for (lead, d), pr in states.items():
            if d >= z:
                win += pr
                continue
            key = (lead + 1, d + 1)
            nxt[key] = nxt.get(key, 0) + pr * e
            if lead >= 1:
                key = (lead - 1, d)
                nxt[key] = nxt.get(key, 0) + pr * q
        states = nxt
    return win


def annual_loss(h_old, ext, z, mode='per_template'):
    if h_old <= 0:
        return 0.0
    if ext >= 0.5:
        return 1.0
    p = float(p_depth(ext, z))
    if mode == 'per_template':
        return -math.expm1(N_YEAR * h_old * math.log1p(-p))
    return -math.expm1(N_YEAR * math.log1p(-h_old * p))


def binom_cdf(k, n, p):
    if k < 0:
        return 0.0
    if k >= n or p <= 0.0:
        return 1.0
    if p >= 1.0:
        return 0.0
    lp, lq = math.log(p), math.log1p(-p)
    base = math.lgamma(n + 1)
    terms = [math.exp(base - math.lgamma(i + 1) - math.lgamma(n - i + 1) + i * lp + (n - i) * lq) for i in range(k + 1)]
    return min(1.0, math.fsum(terms))


def cp_upper(k, n, alpha=ALPHA):
    if k >= n:
        return 1.0
    lo, hi = k / n, 1.0
    for _ in range(200):
        mid = (lo + hi) / 2
        if binom_cdf(k, n, mid) > alpha:
            lo = mid
        else:
            hi = mid
    return hi


def root_increasing(f, lo, hi, iters=120):
    for _ in range(iters):
        mid = (lo + hi) / 2
        if f(mid) > 0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


def gate(k, c, n, pi, z, s=S_FLOOR):
    h_u = min(1.0, cp_upper(k, n) / pi)
    x_u = max(s, cp_upper(c, n))
    loss = annual_loss(h_u, h_u + x_u, z)
    return loss <= BUDGET, h_u, x_u, loss


def gate_kmax(n, pi, z, c=0):
    k = -1
    while k + 1 <= n and gate(k + 1, c, n, pi, z)[0]:
        k += 1
    return k


def rel(a, b, tol):
    return abs(a - b) <= tol * abs(b)


def main():
    # ---- Replays of the shared Turn 130 race model ----
    p6 = p_depth(Fraction(1, 20), 6)
    p3 = p_depth(Fraction(1, 5), 3)
    assert p3 == Fraction(97, 625), p3
    assert p_depth_dp(Fraction(1, 20), 6) == p6
    assert p_depth_dp(Fraction(1, 5), 3) == p3
    for z in range(2, 10):
        assert p_depth_dp(Fraction(3, 50), z) == p_depth(Fraction(3, 50), z), z
    assert rel(float(p6), 3.40936130859375e-05, 1e-12), float(p6)
    l134 = annual_loss(0.05, 0.05, 6)
    l134_ind = annual_loss(0.05, 0.05, 6, 'independent_block')
    l139 = annual_loss(0.01, 0.01, 6)
    l143 = annual_loss(0.01, 0.03, 6)
    assert rel(l134, 0.085702750916865, 1e-7), l134
    assert rel(l134_ind, 0.08570142424621938, 1e-6), l134_ind
    assert rel(l139, 6.681740594813745e-06, 1e-6), l139
    assert rel(l143, 0.0015037607636216846, 1e-7), l143
    hstar = root_increasing(lambda h: annual_loss(h, h, 6) - BUDGET, 1e-4, 0.2)
    assert rel(hstar, 0.023237309826093025, 1e-6), hstar
    l_r10 = annual_loss(0.0192, 0.0192, 6)
    assert rel(l_r10, 0.00032322460125861076, 1e-6), l_r10

    def kmax_r10(alpha):
        k = 0
        while binom_cdf(k + 1, WINDOW, hstar) <= alpha:
            k += 1
        return k

    k05, k025 = kmax_r10(0.05), kmax_r10(0.025)
    assert k05 == 35 and k025 == 33, (k05, k025)
    cdf35 = binom_cdf(35, WINDOW, hstar)
    assert rel(cdf35, 0.04212545035674613, 1e-5), cdf35

    # ---- R12 depth table at k = 0, c = 0 over one retarget period ----
    n0 = WINDOW
    ck0 = cp_upper(0, n0)
    depth_table = []
    for label, pi in PICKUPS:
        zmin = None
        losses = {}
        for z in range(6, 21):
            ok, h_u, x_u, loss = gate(0, 0, n0, pi, z)
            losses[z] = loss
            if ok:
                zmin = z
                break
        assert zmin is not None, label
        periods = None
        for m in range(1, 81):
            if gate(0, 0, WINDOW * m, pi, 6)[0]:
                periods = m
                break
        kmax = {}
        fp = {}
        for z in range(zmin, zmin + 3):
            kz = gate_kmax(n0, pi, z)
            kmax[z] = kz
            hb = root_increasing(lambda h: annual_loss(h, h + S_FLOOR, z) - BUDGET, 1e-8, 0.4)
            prob = binom_cdf(kz, n0, pi * hb) if kz >= 0 else 0.0
            assert prob <= ALPHA + 1e-9, (label, z, prob)
            fp[str(z)] = {'h_old_boundary': hb, 'k_max': kz, 'pass_prob_at_boundary': prob}
        depth_table.append({
            'pickup': label,
            'h_old_upper_k0': min(1.0, ck0 / pi),
            'z_min_at_k0_c0': zmin,
            'loss_by_z': {str(z): v for z, v in losses.items()},
            'periods_for_z6_at_k0': periods,
            'k_max_by_z': {str(z): v for z, v in kmax.items()},
            'false_pass_at_boundary': fp,
        })
    zs = {row['pickup']: row['z_min_at_k0_c0'] for row in depth_table}
    assert zs['1'] > 6, zs
    assert zs['1'] <= zs['1/2'] <= zs['1/5'], zs

    cmax = 0
    while cp_upper(cmax + 1, n0) <= S_FLOOR:
        cmax += 1

    # ---- Cross-check against Turn 155 exact fractions (pickup 1/5) ----
    old_u = Fraction(1829, 200000)
    ext_u = Fraction(11829, 200000)
    first = None
    lin = {}
    for z in range(6, 13):
        v = N_YEAR * old_u * p_depth(ext_u, z)
        lin[str(z)] = float(v)
        if first is None and v <= Fraction(1, 1000):
            first = z
    six_ref = Fraction(4688524644282899614018510934595955384732298165851476687, 128000000000000000000000000000000000000000000000000000000)
    six_match = (N_YEAR * old_u * p_depth(ext_u, 6)) == six_ref
    assert first == 9, first

    out = {
        'replays': {
            'turn130_p6_h05': float(p6),
            'turn130_p3_h20': str(p3),
            'closed_form_equals_fraction_dp': True,
            'turn134_loss_per_template': l134,
            'turn134_loss_independent_block': l134_ind,
            'turn134_convention_gap_rel': (l134 - l134_ind) / l134,
            'turn139_loss_h01': l139,
            'turn143_loss_h01_spv02': l143,
            'hstar_z6': hstar,
            'r10_0192_annual_loss': l_r10,
            'k_max_alpha05_at_hstar': k05,
            'k_max_alpha025_at_hstar': k025,
            'cdf_35_at_hstar': cdf35,
        },
        'r12_rules': ['x_U = max(5%, CP97.5(c))', 'h_U = CP97.5(k)/pi, canaries pay >= published feerate F', 'loss(h_U, h_U+x_U, Z) <= 1e-3/yr, per-template count', 'publish Z or extend by whole periods', 'no suspect-block rule (Turn 154)', 'k_max derived from h* at run time'],
        'r12_depth_table_n2016': depth_table,
        'c_max_before_margin_rises_n2016': cmax,
        'turn155_cross_check': {'first_passing_depth': first, 'six_bound_exact_match': six_match, 'linear_bound_by_z': lin},
        'revert_diagnosis': 'Turn 156 run counted independent block trials; Turns 134/139/143 count N*h_old template attempts per year.',
        'scope': 'First-seen race, no propagation delay, constant hashrates, one attempt per old-miner template block (upper bound). s and pi are published floors, not measurements. No bitcoind patch.',
        'source_sha256': hashlib.sha256(open(__file__, 'rb').read()).hexdigest(),
    }
    print(json.dumps(out, indent=1))
    per = {row['pickup']: row['periods_for_z6_at_k0'] for row in depth_table}
    print('PASS SIT-BIP-0401 R12: replays exact (per-template), h*=%.6f, k_max(0.05)=%d k_max(0.025)=%d; Z at k=0,c=0,n=2016: pi=1 -> %d, 1/2 -> %d, 1/5 -> %d (Turn 155 depth 9 matched, six-bound exact=%s); periods for Z=6: %s' % (hstar, k05, k025, zs['1'], zs['1/2'], zs['1/5'], six_match, per))


if __name__ == '__main__':
    main()
