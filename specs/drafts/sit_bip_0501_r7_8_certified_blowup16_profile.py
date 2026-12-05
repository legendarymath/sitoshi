#!/usr/bin/env python3
'''SIT-BIP-0501 R7.8: one certified (d, blowup, q, M) FRI profile for SR-1.

Answers Red-Team SR1-F15 (Turn 1259) and closes the profile half of SR1-F14
(Turn 1246). R7.4's virtual quotient has degree n + 2M - 1, so the old bound
D = 36,864 holds only M = 2,048 masks, while R7.7's q = 146 needs 46 * 146.
R7.8 adopts the cheapest fixed point F15 found and makes it the only profile.

R7.8a  Profile. Challenge field E = F_p[w]/(w^10 - 11) (R7.7a/b unchanged).
       Radix-4 folding, blowup 16: |L0| = 2^19, 7 committed layers
       (2^19 .. 2^7), 3 terminal E-coefficients, degree bound D = 49,152,
       rate 3/32. q = 121 queries, g = 20 grinding bits (nonce per R5),
       M = 8,192 base-field trace-mask coefficients. The proof carries no
       profile fields; a verifier uses these constants and rejects any other
       geometry.
 R7.8b Mask. M = 8,192 is the largest mask at D: Q has degree
       32,768 + 2*8,192 - 1 = 49,151 < 49,152, and M = 8,193 moves D to
       65,536. At D the extra masks cost no rate. They hide 121 distinct
       query groups when one group exposes at most floor(8192/121) = 67
       base coordinates.
R7.8c  Budget. R7.7c formula, one proven Johnson regime, including the
       hash-reduction bias B = (ceil(2^64/p) p / 2^64)^10:
         B*eps_C(m) + (sqrt(rho)(1 + 1/(2m)))^q * 2^-g <= 2^-224.
       q = 121 has an exact rational certificate (Python and Z3); q = 120
       has none on the F15 m-grid (m = 3 .. 402.75, step 0.25).
R7.8d  Rank obligation. Turn 1253 measured ranks 43/46 on THREE adjacent
       layers at blowup 8. R7.8 opens seven layers at blowup 16. The profile
       is adopted on condition that a measured 7-layer blowup-16 path rank is
       <= 67. Otherwise the pre-registered fallback is D = 65,536
       (rate 1/8), M <= 16,384, with q_fb computed below.
R7.8e  Carried over: R7.5c base-field mask, R7.6 Merkle opening before fold
       links, R7.7a field, R7.7b challenge derivation, R7.7e 40-byte values.
       Replaces R7.7c's q = 146 profile and R7.7d's mask statement.

Scope: profile, mask capacity, budget certificate and conformance only.
Wire figures are F15 depth-scaled estimates, not measured proofs. The HMAC
relation, the 7-layer joint mask rank and SR1-F8 complete weight are open.
'''
import importlib.util
import json
import math
import os
import sys
import time
from fractions import Fraction

import z3

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
F15_PATH = os.path.join(ROOT, 'implementation', 'redteam', 'sit_bip_0501_sr1_f15_mask_rate_fixed_point_audit.py')
R77_PATH = os.path.join(HERE, 'sit_bip_0501_r7_7_degree10_challenge_field.py')

PROFILE = dict(field_degree=10, fold_arity=4, blowup=16, layer0=524288, layers=7, terminal_len=3,
               degree_bound=49152, masks=8192, queries=121, grind_bits=20)
T1253_RANK_D10 = 46
R77_EST_BYTES = 194159
FAILS = []


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def bias_log2(p, deg):
    per = Fraction(-(-(2 ** 64) // p) * p, 2 ** 64)
    return deg * math.log1p(float(per - 1)) / math.log(2)


def certify(F14, target, d, q, g, m, bound, L0, sum_a, bias, use_z3=False):
    c = F14.commit_log2(m, d, L0, bound / L0, sum_a) + bias
    b_c = math.floor(-c - 1e-6)
    if b_c <= target:
        return dict(holds=False, commit_log2=round(c, 3), commit_bits_floor=b_c)
    k = b_c - target
    base = Fraction(bound, L0) * (1 + Fraction(1) / (2 * Fraction(m))) ** 2
    lhs = base ** q
    left = lhs.numerator * 2 ** (2 * target) * 4 ** k
    right = 4 ** g * (2 ** k - 1) ** 2 * lhs.denominator
    holds = left <= right
    out = dict(holds=holds, m=m, commit_log2=round(c, 3), commit_bits_floor=b_c)
    if use_z3:
        s = z3.Solver()
        s.add(z3.IntVal(left) <= z3.IntVal(right))
        out['z3'] = str(s.check())
        need(holds == (out['z3'] == 'sat'), 'python and z3 disagree')
    return out


def find_cert(F14, F15, d, q, g, bound, L0, layers, bias, prefer=None):
    grid = ([prefer] if prefer is not None else []) + list(F15.MGRID)
    for m in grid:
        c = certify(F14, F15.TARGET, d, q, g, m, bound, L0, 4 * layers, bias)
        if c['holds']:
            return certify(F14, F15.TARGET, d, q, g, m, bound, L0, 4 * layers, bias, use_z3=True)
    return None


def conforms(F14, F15, p, bias):
    sizes, length, bound, _cq, ok = F15.gplan(F15.N, p['masks'], p['blowup'])
    if not ok or bound != p['degree_bound'] or sizes[0] != p['layer0'] or len(sizes) != p['layers'] \
            or length != p['terminal_len'] or p['fold_arity'] != 4:
        return False, 'geometry'
    if p['masks'] > F15.capacity(bound) or p['masks'] < T1253_RANK_D10 * p['queries']:
        return False, 'mask'
    if find_cert(F14, F15, p['field_degree'], p['queries'], p['grind_bits'], bound, sizes[0], len(sizes), bias) is None:
        return False, 'budget'
    return True, 'ok'


def zcheck(out, label, expected, *conds):
    s = z3.Solver()
    s.add(*conds)
    r = s.check()
    need(r == expected, '%s: %s' % (label, r))
    out[label] = str(r)


def main():
    t0 = time.time()
    F15 = load('sit_bip_0501_sr1_f15_mask_rate_fixed_point_audit', F15_PATH)
    F14 = load('sit_bip_0501_sr1_f14_johnson_commit_term_audit', F15.F14_PATH)
    R77 = load('sit_bip_0501_r7_7_degree10_challenge_field', R77_PATH)
    N, TARGET = F15.N, F15.TARGET
    need(F14.P == R77.P == 2013265921 and R77.DEG == 10 and TARGET == 224, 'field/target provenance')
    bias = bias_log2(R77.P, R77.DEG)

    # Geometry
    sizes, length, bound, count_q, ok = F15.gplan(N, PROFILE['masks'], PROFILE['blowup'])
    geom = dict(layer_sizes=sizes, terminal_len=length, degree_bound=bound, q_degree_plus1=count_q + 1,
                rate=str(Fraction(bound, sizes[0])), capacity=F15.capacity(bound),
                bound_at_masks_plus_1=F15.gplan(N, PROFILE['masks'] + 1, PROFILE['blowup'])[2],
                bound_at_f15_masks=F15.gplan(N, 5566, PROFILE['blowup'])[2])
    need(ok and sizes[0] == 524288 and len(sizes) == 7 and length == 3 and bound == 49152, 'R7.8 geometry')
    need(geom['capacity'] == 8192 and geom['bound_at_masks_plus_1'] == 65536, 'mask is not the max at D')
    need(geom['bound_at_f15_masks'] == bound, 'F15 masks moved D')

    # F15 fixed points, recomputed
    fp16 = F15.fixed_point(F14, 10, 20, 16)
    fp8 = F15.fixed_point(F14, 10, 20, 8)
    need(fp16.get('feasible') and fp16['q'] == 121 and fp16['masks'] == 5566 and fp16['bound'] == 49152,
         'F15 blowup-16 fixed point changed')
    need(fp8.get('feasible') and fp8['est_wire_bytes_depth_scaled'] > fp16['est_wire_bytes_depth_scaled'],
         'blowup 16 should be cheaper than blowup 8')

    # Budget with bias; q-1 minimality on the grid
    L0, layers = sizes[0], len(sizes)
    cert = find_cert(F14, F15, 10, PROFILE['queries'], PROFILE['grind_bits'], bound, L0, layers, bias,
                     prefer=fp16.get('m'))
    need(cert is not None and cert['holds'] and cert.get('z3') == 'sat', 'q=121 certificate with bias')
    q_minus = [m for m in F15.MGRID
               if certify(F14, TARGET, 10, PROFILE['queries'] - 1, PROFILE['grind_bits'], m, bound, L0,
                          4 * layers, bias)['holds']]
    need(not q_minus, 'q=120 unexpectedly certifies at m=%s' % q_minus[:3])
    tot = None
    if cert:
        tot = F14.lse(F14.commit_log2(cert['m'], 10, L0, bound / L0, 4 * layers) + bias,
                      PROFILE['queries'] * math.log2(math.sqrt(bound / L0) * (1 + 1 / (2 * cert['m'])))
                      - PROFILE['grind_bits'])

    # Mask / rank margins in Z3
    z = {}
    M, r = z3.Int('M'), z3.Int('r')
    fits = [N + 2 * M - 1 <= bound, N + M <= bound, M >= 0]
    zcheck(z, 'M8192_fits_D49152', z3.sat, M == 8192, *fits)
    zcheck(z, 'M8193_fits_D49152', z3.unsat, M >= 8193, *fits)
    zcheck(z, 'M8192_hides_46x121', z3.sat, M == 8192, M >= T1253_RANK_D10 * PROFILE['queries'])
    zcheck(z, 'rank67_hideable', z3.sat, r == 67, r * PROFILE['queries'] <= 8192)
    zcheck(z, 'rank68_hideable', z3.unsat, r >= 68, r * PROFILE['queries'] <= 8192)
    max_rank = 8192 // PROFILE['queries']
    revealed = PROFILE['queries'] * (4 + (layers - 1) * 4 * 10) + length * 10
    need(revealed < bound, 'R7.7d dimension count exceeds D')

    # Pre-registered fallback (R7.8d)
    fb = F15.solve_q(F14, 10, 20, 65536, L0, layers)
    depth16 = sum(int(math.log2(s)) for s in sizes)
    fb_cert = find_cert(F14, F15, 10, fb['q'], 20, 65536, L0, layers, bias, prefer=fb['m'])
    need(fb_cert is not None, 'fallback certificate with bias')
    fallback = dict(degree_bound=65536, rate='1/8', masks_max=F15.capacity(65536), q=fb['q'],
                    max_hideable_rank=F15.capacity(65536) // fb['q'],
                    est_wire_bytes=int(F14.ext_upper_est(fb['q'], 10) * depth16 / F15.BASE_DEPTH))

    # Conformance controls
    ok_adopted, why = conforms(F14, F15, PROFILE, bias)
    need(ok_adopted, 'adopted profile fails conformance: ' + why)
    controls = {}
    for label, change, want in (('queries_120', dict(queries=120), 'budget'),
                                ('masks_8193', dict(masks=8193), 'geometry'),
                                ('masks_5565', dict(masks=5565), 'mask'),
                                ('bound_36864', dict(degree_bound=36864), 'geometry'),
                                ('blowup_8', dict(blowup=8), 'geometry'),
                                ('octic_field', dict(field_degree=8), 'budget')):
        p = dict(PROFILE)
        p.update(change)
        okc, reason = conforms(F14, F15, p, bias)
        controls[label] = reason
        need((not okc) and reason == want, 'control %s: %s' % (label, reason))

    out = dict(spec='SIT-BIP-0501 R7.8 certified blowup-16 FRI profile',
               target='Red-Team SR1-F15 (Turn 1259) and SR1-F14 profile; replaces R7.7c q=146 and R7.7d',
               profile=PROFILE, geometry=geom, bias_log2=bias,
               certificate=cert, total_log2=round(tot, 3) if tot is not None else None,
               q_minus_1_certifying_m=len(q_minus),
               f15_fixed_points=dict(blowup16=dict(q=fp16['q'], masks=fp16['masks'], rate=fp16['rate'],
                                                   est=fp16['est_wire_bytes_depth_scaled'],
                                                   headroom_wu=fp16['est_headroom_wu']),
                                     blowup8=dict(q=fp8['q'], masks=fp8['masks'], rate=fp8['rate'],
                                                  est=fp8['est_wire_bytes_depth_scaled'])),
               r77_est_bytes_unhideable=R77_EST_BYTES,
               mask=dict(masks=8192, needed_at_rank46=T1253_RANK_D10 * PROFILE['queries'],
                         max_hideable_rank_per_group=max_rank, r77d_revealed_dims_upper=revealed, D=bound),
               rank_obligation='Measure 7-layer blowup-16 path rank; adopt iff <= %d' % max_rank,
               fallback=fallback, conformance_controls=controls, z3=z,
               scope=('Profile, mask capacity, budget certificate and conformance. Wire figures are F15 '
                      'depth-scaled estimates. 7-layer joint mask rank, HMAC relation and SR1-F8 weight open.'),
               z3_version=z3.get_version_string(), elapsed_s=round(time.time() - t0, 2),
               status='FAIL' if FAILS else 'PASS', failures=FAILS)
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    print('PASS: R7.8 d10 b16 D=49152 rate 3/32 q=121 g=20 certified with bias (total 2^%.3f), q=120 none on grid; '
          'M=8192 max at D, hides rank<=%d/group (T1253: 46); est %d B vs R7.7 %d B; fallback D=65536 q=%d M<=16384 '
          'rank<=%d; %d conformance controls rejected'
          % (tot, max_rank, fp16['est_wire_bytes_depth_scaled'], R77_EST_BYTES, fb['q'],
             fallback['max_hideable_rank'], len(controls)))


if __name__ == '__main__':
    main()
