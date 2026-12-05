#!/usr/bin/env python3
'''Red-Team SR1-F13: the R7.4 hiding mask lowers the FRI code rate below 1/8.

R5.1 counts proven (Johnson) soundness as Bits = (1/2)*q*log2(b) + g. SR1-F12
(Turn 1239) and R5 took b = |L0|/n = 8. The R7.4 verifier, however, tests
degree < D, where D is the common degree bound returned by plan(). The code under
test is RS[L0, D], so the Johnson per-query term is (1/2)*log2(|L0|/D).

R7.4 plan(): the virtual quotient Q has n + 2m - 1 coefficients for m trace-mask
coefficients, and D rounds that up to a multiple of 4^rounds (4096 at n = 32768).
For every hiding mask 1 <= m <= 2048, D = 36864 = 9*4096, so |L0|/D = 64/9
(log2 = 2.830, not 3). Only m = 0, which gives no zero knowledge, yields D = n.

This audit:
  1. imports R7.4 unchanged and sweeps plan(n, m) for m = 0..2048;
  2. confirms on R7.4's small profile that the accepted code dimension is D:
     a mask with D coefficients is accepted and one with D + 1 is rejected;
  3. recomputes delivered bits for the F12 profiles at the true rate, and the
     minimal q by exact integer arithmetic: (|L0|/D)^q >= 2^(448 - 2g);
  4. checks the hiding budget m >= 4q (four trace points opened per layer-0 row)
     and the ideal floor with D = n + 8q - 1 (smallest hiding mask, no rounding);
  5. builds and verifies unmodified R7.4 proofs at q = 145, 150 and 159, calibrates
     q = 150 against F12's 113,684 B, and derives quartic and octic upper bounds.
Scope: Booleanity component and FRI query term. The HMAC relation, wiring argument
and complete-proof weight (SR1-F8) are not built.
'''
import hashlib
import importlib.util
import json
import math
import multiprocessing as mp
import os
import statistics
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
R74_PATH = os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0501_r7_4_virtual_quotient_wire.py')
TARGET = 224
N, MASKS = 32768, 2048
SMALL_N, SMALL_MASKS, SMALL_PATHS = 1024, 64, 16
STD_LIMIT_WU, SPEND_OVERHEAD_WU = 400000, 384
F12_Q150_BYTES = 113684
F12_OCTIC_UPPER = dict(q150_g0=181360, q136_g20=168760)
F12_CORRECTED_HEADROOM = 230856
NONCE_BYTES = 8


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def load_r74():
    spec = importlib.util.spec_from_file_location('sit_bip_0501_r7_4_virtual_quotient_wire', R74_PATH)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


R = load_r74()
SIZES, LENGTH, BOUND, SHIFTS, COUNT_Q = R.plan(N, MASKS)
TRACE = R.trace_column(N, MASKS)
MASK = R.mask_column(N, BOUND)


def meets(domain, bound, q, g):
    # 2*Bits = q*log2(domain/bound) + 2g >= 2*TARGET, decided exactly in integers
    need = 2 * TARGET - 2 * g
    if need <= 0:
        return True
    return domain ** q >= bound ** q * 2 ** need


def q_min(domain, bound, g):
    check(domain > bound, 'rate must be below 1')
    q = 1
    while not meets(domain, bound, q, g):
        q += 1
    return q


def q_min_ideal(n, g):
    # smallest q such that a mask of exactly 4q coefficients (D = n + 8q - 1, no rounding) meets R5.1
    q = 1
    while not meets(8 * n, n + 8 * q - 1, q, g):
        q += 1
    return q


def johnson_bits(domain, bound, q, g):
    return q * math.log2(domain / bound) / 2 + g


def job(paths):
    recorded = []
    orig = R.B.initial_queries

    def rec(state, terminals, q, p):
        out = orig(state, terminals, q, p)
        recorded.append((q, len(out), len(set(out))))
        return out

    R.B.initial_queries = rec
    try:
        t0 = time.perf_counter()
        wire, root, parts, a0 = R.build(N, MASKS, paths, TRACE, MASK)
        build_s = time.perf_counter() - t0
    finally:
        R.B.initial_queries = orig
    check(len(recorded) == 1, 'unexpected initial_queries calls')
    stride, drawn, distinct = recorded[0]
    times = []
    for _ in range(3):
        b = time.thread_time_ns()
        R.verify(wire, N, MASKS, paths, root)
        times.append(time.thread_time_ns() - b)
    tampered = bytearray(wire)
    tampered[-1] ^= 1
    try:
        R.verify(bytes(tampered), N, MASKS, paths, root)
        tamper = None
    except ValueError as exc:
        tamper = str(exc)
    check(tamper is not None, 'tampered proof accepted')
    return dict(paths=paths, wire_bytes=len(wire), parts=parts, sha256=hashlib.sha256(wire).hexdigest(),
                layer0_stride=stride, layer0_rows_drawn=drawn, layer0_rows_distinct=distinct,
                build_s=round(build_s, 2), verify_ms_median=round(statistics.median(times) / 1e6, 3),
                verify_thread_ns=times, tamper_rejection=tamper)


def extension_bounds(row, nonce_bytes):
    p = row['parts']
    layer0 = 32 * row['layer0_rows_distinct']  # trace + mask, 4 base values each, stay 4 B
    later = p['fields'] - layer0
    check(later >= 0, 'layer-0 accounting')
    fixed = p['header'] + p['roots'] + p['siblings'] + layer0 + nonce_bytes
    out = {}
    for name, k in (('base', 1), ('quartic', 4), ('octic', 8)):
        total = fixed + k * later + k * p['terminal']
        out[name] = dict(upper_bytes=total, headroom_bytes=STD_LIMIT_WU - SPEND_OVERHEAD_WU - total)
    out['layer0_field_bytes'] = layer0
    out['later_field_bytes_base'] = later
    out['nonce_bytes'] = nonce_bytes
    return out


def small_dimension_controls():
    sizes, length, bound, shifts, count_q = R.plan(SMALL_N, SMALL_MASKS)
    trace = R.trace_column(SMALL_N, SMALL_MASKS)
    mask = R.mask_column(SMALL_N, bound)
    wire, root, _, _ = R.build(SMALL_N, SMALL_MASKS, SMALL_PATHS, trace, mask)
    R.verify(wire, SMALL_N, SMALL_MASKS, SMALL_PATHS, root)
    xmask = R.mask_column(SMALL_N, bound, extra=True)
    xw, xr, _, _ = R.build(SMALL_N, SMALL_MASKS, SMALL_PATHS, trace, xmask, truncate=True)
    try:
        R.verify(xw, SMALL_N, SMALL_MASKS, SMALL_PATHS, xr)
        extra = None
    except ValueError as exc:
        extra = str(exc)
    check(extra is not None, 'mask with D + 1 coefficients accepted')
    check(bound > SMALL_N, 'small profile D unexpectedly equals n')
    return dict(n=SMALL_N, masks=SMALL_MASKS, paths=SMALL_PATHS, layer0_domain=sizes[0], quotient_coefficients=count_q,
                degree_bound_D=bound, nominal_rate=str(Fraction(SMALL_N, sizes[0])), true_rate=str(Fraction(bound, sizes[0])),
                true_log2_inv_rate=round(math.log2(sizes[0] / bound), 4),
                mask_with_D_coefficients='accepted', mask_with_D_plus_1_coefficients=extra,
                hiding_budget_m_ge_4q=SMALL_MASKS >= 4 * SMALL_PATHS)


def main():
    check(SIZES[0] == 8 * N, 'R7.4 layer-0 domain is not 8n')
    domain = SIZES[0]
    sweep = {}
    for m in range(0, MASKS + 1):
        sweep.setdefault(R.plan(N, m)[2], []).append(m)
    check(sweep.get(N) == [0], 'only m = 0 should give D = n')
    hiding_bounds = sorted(k for k in sweep if k != N)
    check(hiding_bounds == [36864] and BOUND == 36864, 'hiding masks do not all give D = 36864: %s' % hiding_bounds)
    rate = Fraction(BOUND, domain)
    check(rate == Fraction(9, 64), 'rate is not 9/64')

    nominal = dict(g0=q_min(8, 1, 0), g20=q_min(8, 1, 20))
    check(nominal == dict(g0=150, g20=136), 'R5 nominal q mismatch: %s' % nominal)
    true_q = dict(g0=q_min(domain, BOUND, 0), g20=q_min(domain, BOUND, 20))
    check(true_q == dict(g0=159, g20=145), 'true-rate q mismatch: %s' % true_q)
    check(not meets(domain, BOUND, 158, 0) and not meets(domain, BOUND, 144, 20), 'minimality')
    ideal = dict(g0=q_min_ideal(N, 0), g20=q_min_ideal(N, 20))
    check(ideal['g0'] > 150 and ideal['g20'] > 136, 'ideal hiding floor unexpectedly reaches R5 nominal q: %s' % ideal)

    delivered = {}
    for name, q, g in (('r7_4_q68_g0', 68, 0), ('f12_q136_g20', 136, 20), ('f12_q150_g0', 150, 0)):
        b = johnson_bits(domain, BOUND, q, g)
        delivered[name] = dict(q=q, g=g, nominal_b8_bits=q * 3 / 2 + g, true_rate_bits=round(b, 3),
                               quantum_bits=round(b / 2, 3), meets_224=meets(domain, BOUND, q, g))
        check(not delivered[name]['meets_224'], '%s unexpectedly meets 224 at the true rate' % name)
    hiding = {}
    for q in (true_q['g20'], true_q['g0']):
        hiding['q%d' % q] = dict(opened_trace_points=4 * q, mask_coefficients=MASKS, ok=MASKS >= 4 * q)
        check(hiding['q%d' % q]['ok'], 'hiding budget violated at q=%d' % q)

    small = small_dimension_controls()

    ctx = mp.get_context('fork')
    with ctx.Pool(3) as pool:
        rows = pool.map(job, [true_q['g20'], 150, true_q['g0']])
    by = {r['paths']: r for r in rows}
    check(by[150]['wire_bytes'] == F12_Q150_BYTES, 'calibration: q=150 gave %d B, F12 %d B' % (by[150]['wire_bytes'], F12_Q150_BYTES))
    for r in rows:
        check(r['layer0_rows_distinct'] == r['paths'], 'R5.3 distinct rows violated at q=%d' % r['paths'])

    profiles = {'f13_q159_g0': (true_q['g0'], 0), 'f13_q145_g20': (true_q['g20'], NONCE_BYTES)}
    bounds = {}
    for k, (q, nb) in profiles.items():
        # nonce_bytes is supplied by extension_bounds (same value nb); do not repeat it here
        bounds[k] = dict(q=q, johnson_bits=round(johnson_bits(domain, BOUND, q, 20 if nb else 0), 3),
                         measured_base_wire_bytes=by[q]['wire_bytes'] + nb, verify_ms_median=by[q]['verify_ms_median'],
                         **extension_bounds(by[q], nb))
        check(bounds[k]['nonce_bytes'] == nb, 'nonce accounting mismatch for %s' % k)
    best = min(bounds, key=lambda k: bounds[k]['octic']['upper_bytes'])
    corrected = bounds[best]['octic']['headroom_bytes']
    result = dict(
        target='SIT-BIP-0501 R7.4 (Turn 1221) and R5.1 rate accounting; corrects Red-Team SR1-F12 (Turn 1239)',
        finding='R7.4 tests degree < D = 36864 on |L0| = 262144, so the code rate is 9/64, not 1/8. F12 R5 profiles q=150/g0 and q=136/g20 deliver about 212 Johnson bits, below 224.',
        layer0_domain=domain, degree_bound_D=BOUND, quotient_coefficients=COUNT_Q, terminal_coefficients=LENGTH,
        rate=str(rate), log2_inv_rate=round(math.log2(domain / BOUND), 6),
        mask_sweep=dict(m_range=[0, MASKS], d_for_m0=N, d_for_all_hiding_m=BOUND),
        r5_nominal_q_b8=nominal, true_rate_q=true_q, ideal_unrounded_hiding_floor_q=ideal,
        delivered=delivered, hiding_budget=hiding, small_profile_dimension_controls=small,
        measured=rows, profiles=bounds, cheapest_profile=best,
        f12_octic_upper_bytes=F12_OCTIC_UPPER, f12_corrected_headroom_bytes=F12_CORRECTED_HEADROOM,
        f13_corrected_octic_headroom_bytes=corrected,
        headroom_shrink_vs_f12_bytes=F12_CORRECTED_HEADROOM - corrected,
        blockers_remaining=[
            'SR1-F13/F12: R7.x must state rho = D/|L0| in R5.1 and adopt q >= 159 (g=0) or q >= 145 with the R5.2 nonce (g=20) at the R7.4 geometry, then remeasure',
            'SR1-F11: batching and fold challenges in F_p^8 with an F_p^4 mask',
            'SR1-F8: complete seed proof (HMAC relation + wiring) must be built and weighed'],
        scope='Booleanity component and FRI query term only. Extension figures are upper bounds derived from measured base-field wires. Johnson per-query term uses the R5.1 convention with rho = D/|L0|.')
    print(json.dumps(result, indent=1, sort_keys=True))
    print('PASS: R7.4 rate %s (D=%d, |L0|=%d); F12 q150/g0 -> %.1f bits, q136/g20 -> %.1f bits < 224; need q=%d (g0) or q=%d (g20+nonce); ideal floor %d/%d; q150 calibrates %d B; cheapest %s octic upper %d B, headroom %d B (F12: %d B)'
          % (rate, BOUND, domain, delivered['f12_q150_g0']['true_rate_bits'], delivered['f12_q136_g20']['true_rate_bits'],
             true_q['g0'], true_q['g20'], ideal['g0'], ideal['g20'], by[150]['wire_bytes'], best,
             bounds[best]['octic']['upper_bytes'], corrected, F12_CORRECTED_HEADROOM))


if __name__ == '__main__':
    main()
