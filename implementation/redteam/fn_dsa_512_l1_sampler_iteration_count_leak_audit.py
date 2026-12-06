#!/usr/bin/env python3
# Red-Team FN-DSA-L1: does the number of SamplerZ rejection rounds in Falcon-512 signing
# reveal the secret key on wallets that emulate floating point?
#
# On a soft-float signer each rejection round costs a fixed block of emulated arithmetic,
# so the round count is the dominant timing channel. Falcon scales the acceptance test by
# ccs = sigma_min/sigma_i. With b in {0,1}, z = b + (2b-1)z0 is a bijection onto Z, which gives
# the exact per-round acceptance probability
#   p(sigma, r) = (sigma_min/sigma) * sum_z exp(-(z-r)^2/(2 sigma^2)) / (2 S),
#   S = sum_{z0>=0} exp(-z0^2/(2 sigma_max^2)).
# By Poisson summation, p = p* (1 + 2 sum_k exp(-2 pi^2 sigma^2 k^2) cos(2 pi k r)), where
# p* does not depend on the key. This file checks that bound exactly, checks it by Monte Carlo,
# and counts the signatures an attacker would need. Without ccs (positive control), p is
# proportional to sigma_i, which is the kind of sampler leak Fouque et al. (2019) exploited.
#
# Scope: rejection-round channel only. The timing of individual emulated float operations
# (e.g. variable-time 64-bit multiply on Cortex-M3) and power/EM leakage are NOT covered.
# 0 consensus bytes. No new rule.
import hashlib, json, math, sys, time
import numpy as np
import mpmath as mp
from z3 import Reals, RealVal, Solver

T0 = time.time()


def log(m):
    print('[rt-fndsa-l1 %6.2fs] %s' % (time.time() - T0, m), flush=True)


N = 512
N_CALLS = 2 * N
Z_T = 4.5
SEED = 20261206
MC_N = 2000000
mp.mp.dps = 60
SMIN = mp.mpf('1.277833697')
SMAX = mp.mpf('1.8205')
ZR = range(-40, 41)
S = mp.fsum(mp.exp(-(mp.mpf(z) ** 2) / (2 * SMAX ** 2)) for z in range(0, 41))
P_STAR = SMIN * mp.sqrt(2 * mp.pi) / (2 * S)
DELTAS = [('0', 0.0), ('2^-50', 2.0 ** -50), ('2^-40', 2.0 ** -40)]
TWO_64 = 2.0 ** 64


def theta(sig, r):
    return mp.fsum(mp.exp(-((mp.mpf(z) - r) ** 2) / (2 * sig ** 2)) for z in ZR)


def p_exact(sig, r, ccs=True):
    v = theta(sig, r) / (2 * S)
    return v * (SMIN / sig) if ccs else v


Z3_EXPECTED = {
    'Z1_b0_exponent_negative': 'unsat',
    'Z2_b1_exponent_negative': 'unsat',
    'Z3_control_sigma_above_max': 'sat',
}


def z3_lemmas():
    s, r, z0 = Reals('s r z0')
    M = RealVal('1.8205')

    def run(extra, viol):
        so = Solver()
        so.set('timeout', 30000)
        so.add(s > 0, r >= 0, r < 1, z0 >= 0)
        for e in extra:
            so.add(e)
        so.add(viol)
        return str(so.check())

    return {
        'Z1_b0_exponent_negative': run([s <= M], (z0 + r) ** 2 * M * M < z0 * z0 * s * s),
        'Z2_b1_exponent_negative': run([s <= M], (1 + z0 - r) ** 2 * M * M < z0 * z0 * s * s),
        'Z3_control_sigma_above_max': run([s > M], (z0 + r) ** 2 * M * M < z0 * z0 * s * s),
    }


def exact_grid():
    sigs = [SMIN + (SMAX - SMIN) * i / 16 for i in range(17)]
    rs = [mp.mpf(j) / 32 for j in range(32)]
    worst = (mp.mpf(0), None, None)
    for sg in sigs:
        for r in rs:
            d = abs(p_exact(sg, r) / P_STAR - 1)
            if d > worst[0]:
                worst = (d, sg, r)
    bound = 2 * mp.fsum(mp.exp(-2 * mp.pi ** 2 * SMIN ** 2 * k * k) for k in range(1, 6))
    return worst, bound


def mc_cells():
    rng = np.random.default_rng(SEED)
    smin, smax = float(SMIN), float(SMAX)
    z0s = np.arange(0, 40)
    w = np.exp(-(z0s ** 2) / (2 * smax ** 2))
    cdf = np.cumsum(w) / w.sum()
    out = []
    for ccs in (True, False):
        for sg in (smin, 0.5 * (smin + smax), smax):
            for r in (0.0, 0.25, 0.5, 0.75):
                u = rng.random(MC_N)
                z0 = np.minimum(np.searchsorted(cdf, u, side='right'), 39)
                b = rng.integers(0, 2, size=MC_N)
                z = b + (2 * b - 1) * z0
                x = (z - r) ** 2 / (2 * sg * sg) - z0 ** 2 / (2 * smax * smax)
                pa = np.exp(-x) * ((smin / sg) if ccs else 1.0)
                acc = rng.random(MC_N) < pa
                ph = float(acc.mean())
                pe = float(p_exact(mp.mpf(sg), mp.mpf(r), ccs))
                se = math.sqrt(pe * (1 - pe) / MC_N)
                out.append(dict(ccs=ccs, sigma=round(sg, 6), r=r, p_hat=round(ph, 6),
                                p_exact=round(pe, 6), se=se, z=round((ph - pe) / se, 3),
                                pa_max=float(pa.max()), x_min=float(x.min())))
    return out


def per_sig(p):
    return N_CALLS / p, N_CALLS * (1 - p) / p ** 2


def n_sigs(pA, pB):
    mA, vA = per_sig(pA)
    mB, vB = per_sig(pB)
    d = abs(mA - mB)
    if d == 0:
        return float('inf')
    return float(Z_T ** 2 * (vA + vB) / d ** 2)


def main():
    z3r = z3_lemmas()
    log('z3 %s' % z3r)

    (eps_s, w_sig, w_r), bound = exact_grid()
    log('p* %s | worst dev %s at sigma %s r %s | Poisson bound %s' % (
        mp.nstr(P_STAR, 12), mp.nstr(eps_s, 6), mp.nstr(w_sig, 8), mp.nstr(w_r, 4), mp.nstr(bound, 6)))

    cells = mc_cells()
    ccs_cells = [c for c in cells if c['ccs']]
    nc_cells = [c for c in cells if not c['ccs']]
    max_abs_z = max(abs(c['z']) for c in cells)
    se_ref = max(c['se'] for c in ccs_cells)
    ccs_spread = max(c['p_hat'] for c in ccs_cells) - min(c['p_hat'] for c in ccs_cells)
    nc_lo = [c for c in nc_cells if c['r'] == 0.0][0]
    nc_hi = [c for c in nc_cells if c['r'] == 0.0][-1]
    ratio_hat = nc_hi['p_hat'] / nc_lo['p_hat']
    ratio_ex = nc_hi['p_exact'] / nc_lo['p_exact']
    z_nc = (nc_hi['p_hat'] - nc_lo['p_hat']) / math.sqrt(nc_hi['se'] ** 2 + nc_lo['se'] ** 2)
    log('MC: max |z| %.3f | ccs spread %.6f (2*4.5*SE %.6f) | no-ccs ratio %.5f vs exact %.5f, z %.1f' % (
        max_abs_z, ccs_spread, 2 * Z_T * se_ref, ratio_hat, ratio_ex, z_nc))

    sig_model = {}
    for name, dl in DELTAS:
        e = eps_s + mp.mpf(dl)
        sig_model['ccs_bound_delta_' + name] = n_sigs(P_STAR * (1 + e), P_STAR * (1 - e))
    sig_model['ccs_exact_extremes_r0'] = n_sigs(p_exact(SMIN, mp.mpf(0)), p_exact(SMAX, mp.mpf(0)))
    sig_model['noccs_extremes'] = n_sigs(p_exact(SMIN, mp.mpf('0.5'), False), p_exact(SMAX, mp.mpf('0.5'), False))
    mid = (SMIN + SMAX) / 2
    sig_model['noccs_0.1pct_shift'] = n_sigs(p_exact(mid, mp.mpf('0.5'), False), p_exact(mid * mp.mpf('1.001'), mp.mpf('0.5'), False))
    log('signatures needed: %s' % {k: '%.3e' % v for k, v in sig_model.items()})

    checks = {
        'C1_z3_as_expected': z3r == Z3_EXPECTED,
        'C2_dev_within_poisson_bound': bool(eps_s <= bound * (1 + mp.mpf('1e-6')) and eps_s >= bound / 2),
        'C2b_dev_below_1e-13': bool(eps_s < mp.mpf('1e-13')),
        'C3_mc_matches_exact': max_abs_z <= Z_T,
        'C3b_ccs_spread_within_noise': ccs_spread <= 2 * Z_T * se_ref,
        'C3c_accept_prob_le_1': max(c['pa_max'] for c in cells) <= 1 + 1e-12 and min(c['x_min'] for c in cells) >= -1e-12,
        'C4_noccs_control_ratio': abs(ratio_hat / ratio_ex - 1) < 0.01 and z_nc > 20,
        'C5_ccs_needs_over_2^64_sigs': all(sig_model['ccs_bound_delta_' + n] > TWO_64 for n, _ in DELTAS),
        'C6_noccs_leaks_fast': sig_model['noccs_extremes'] < 100 and sig_model['noccs_0.1pct_shift'] < 1e5,
    }
    failed = [k for k, v in checks.items() if not v]
    src = open(__file__, 'rb').read()
    out = {
        'audit': 'FN-DSA-L1 SamplerZ rejection-round leakage (Falcon-512)',
        'constants': {'N': N, 'calls_per_signature': N_CALLS, 'sigma_min': '1.277833697', 'sigma_max': '1.8205',
                      'S_base': mp.nstr(S, 15), 'p_star': mp.nstr(P_STAR, 15), 'z_threshold': Z_T},
        'z3': z3r, 'z3_expected': Z3_EXPECTED,
        'exact': {'worst_rel_dev': mp.nstr(eps_s, 8), 'at_sigma': mp.nstr(w_sig, 10), 'at_r': mp.nstr(w_r, 6),
                  'poisson_bound': mp.nstr(bound, 8), 'log2_worst_dev': float(mp.log(eps_s, 2))},
        'monte_carlo': {'draws_per_cell': MC_N, 'max_abs_z': max_abs_z, 'ccs_spread': ccs_spread,
                        'noccs_ratio_hat': round(ratio_hat, 6), 'noccs_ratio_exact': round(ratio_ex, 6),
                        'noccs_z': round(z_nc, 2),
                        'cells': [{k: v for k, v in c.items() if k != 'se'} for c in cells]},
        'signatures_needed': {k: ('%.4e' % v) for k, v in sig_model.items()},
        'log2_signatures_needed': {k: (round(math.log2(v), 2) if v > 0 and v != float('inf') else None) for k, v in sig_model.items()},
        'checks': checks, 'failed': failed,
        'scope_limits': ['rejection-round count channel only', 'assumes the attacker sees every round count exactly',
                         'per-operation emulated-float timing not covered', 'no power/EM',
                         'exp() approximation error modelled as assumed bound delta, not measured'],
        'note': '0 consensus bytes. No new rule.',
        'file_sha256': hashlib.sha256(src).hexdigest(),
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1))
    print('PASS: FN-DSA-L1 | dev %s (bound %s) | MC max|z| %.2f | noccs ratio %.4f | sigs ccs(d=2^-40) %.3e noccs 0.1%% %.3e | failed %s | %.2f s' % (
        mp.nstr(eps_s, 4), mp.nstr(bound, 4), max_abs_z, ratio_hat,
        sig_model['ccs_bound_delta_2^-40'], sig_model['noccs_0.1pct_shift'], failed, time.time() - T0))
    return 0 if not failed else 1


if __name__ == '__main__':
    sys.exit(main())
