#!/usr/bin/env python3
'''Red-Team SR1-F12: R7.4/R7.5 production query profile vs. R5 normative soundness.

R5.1 (normative): Bits = (1/2)*q*log2(b) + g (Johnson radius); 112-bit quantum
soundness needs Bits >= 224. s = 1 (list-decoding conjecture) is informative only.
R5.2: grinding needs an 8-byte nonce on the wire; without it g = 0.

R7.3 / R7.4 / SR1-F9 / R7.5 measure n = 32768, blowup b = 8, q = 68 query rows.
This audit:
  1. imports R7.4 unchanged, rebuilds its production proof at q = 68 and checks the
     63,588 B figure from Turn 1221 (calibration), and that the wire has no nonce;
  2. computes the bits R7.4 actually delivers (g = 0, distinct layer-0 rows);
  3. derives R5-normative q for b = 8 (Z3-checked minimality);
  4. builds and verifies unmodified R7.4 proofs at q = 136 and q = 150, measuring
     bytes and one-core verify time;
  5. derives quartic (R7.5) and octic (SR1-F11) upper bounds, plus the 400k WU headroom
     left for the HMAC relation, replacing R7.5's 314,656 B figure.
Scope: Booleanity component and query term only. The HMAC relation, wiring argument
and complete-proof weight (SR1-F8) are not built here. Upper bounds count every
post-layer-0 field value and terminal coefficient at full extension width.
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

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
R74_PATH = os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0501_r7_4_virtual_quotient_wire.py')
TARGET = 224
N, MASKS, BLOWUP = 32768, 2048, 8
STD_LIMIT_WU, SPEND_OVERHEAD_WU = 400000, 384
R7_5_HEADROOM_CLAIM = 314656
T1221_BYTES = 63588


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
SIZES, LENGTH, BOUND, SHIFTS, _ = R.plan(N, MASKS)
TRACE = R.trace_column(N, MASKS)
MASK = R.mask_column(N, BOUND)


def q_needed(b, g, johnson):
    lg = b.bit_length() - 1
    need = TARGET - g
    return -(-2 * need // lg) if johnson else -(-need // lg)


def bits(b, g, q, johnson):
    lg = b.bit_length() - 1
    return (q * lg / 2 if johnson else q * lg) + g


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


def z3_checks():
    import z3
    res = {}
    q = z3.Int('q')
    # 2*Bits = q*lg + 2g (integers). b = 8 -> lg = 3.
    for g, qmin in ((0, 150), (20, 136)):
        s = z3.Solver()
        s.add(q >= 1, q < qmin, 3 * q + 2 * g >= 2 * TARGET)
        res['johnson_g%d_q_below_%d' % (g, qmin)] = str(s.check())
        s = z3.Solver()
        s.add(q == qmin, 3 * q + 2 * g >= 2 * TARGET)
        res['johnson_g%d_q_eq_%d' % (g, qmin)] = str(s.check())
    s = z3.Solver()
    s.add(q == 68, 3 * q + 0 >= 2 * TARGET)
    res['r7_4_q68_g0_meets_johnson'] = str(s.check())
    s = z3.Solver()
    s.add(q == 68, 2 * 3 * q + 2 * 20 >= 2 * TARGET)
    res['q68_g20_meets_conjectured_only'] = str(s.check())
    return res


def main():
    check(SIZES[0] == BLOWUP * N, 'R7.4 blowup is not 8')
    table = {}
    for g in (0, 20):
        table['g%d' % g] = dict(johnson_q=q_needed(BLOWUP, g, True), conjectured_q=q_needed(BLOWUP, g, False))
    check(table['g0']['johnson_q'] == 150 and table['g20']['johnson_q'] == 136, 'R5 Johnson q mismatch')
    check(table['g20']['conjectured_q'] == 68 and table['g0']['conjectured_q'] == 75, 'R5 conjectured q mismatch')
    z = z3_checks()
    check(z['johnson_g0_q_below_150'] == 'unsat' and z['johnson_g0_q_eq_150'] == 'sat', 'Z3 g0')
    check(z['johnson_g20_q_below_136'] == 'unsat' and z['johnson_g20_q_eq_136'] == 'sat', 'Z3 g20')
    check(z['r7_4_q68_g0_meets_johnson'] == 'unsat', 'Z3 q68')
    check(z['q68_g20_meets_conjectured_only'] == 'sat', 'Z3 q68 conj')

    ctx = mp.get_context('fork')
    with ctx.Pool(3) as pool:
        rows = pool.map(job, [68, 136, 150])
    by = {r['paths']: r for r in rows}
    base = by[68]
    check(base['wire_bytes'] == T1221_BYTES, 'calibration: R7.4 q=68 gave %d B, Turn 1221 %d B' % (base['wire_bytes'], T1221_BYTES))
    check('nonce' not in base['parts'], 'R7.4 wire unexpectedly carries a grinding nonce')
    for r in rows:
        check(r['layer0_rows_distinct'] == r['paths'], 'R5.3 distinct rows violated at q=%d' % r['paths'])

    delivered = dict(grind_bits=0, layer0_rows=base['layer0_rows_distinct'],
                     johnson_bits=bits(BLOWUP, 0, base['layer0_rows_distinct'], True),
                     conjectured_bits=bits(BLOWUP, 0, base['layer0_rows_distinct'], False))
    delivered['johnson_quantum_bits'] = delivered['johnson_bits'] / 2
    delivered['conjectured_quantum_bits'] = delivered['conjectured_bits'] / 2
    check(delivered['johnson_bits'] < TARGET and delivered['conjectured_bits'] < TARGET, 'q=68 unexpectedly meets 224')

    profiles = {
        'r7_4_as_measured_q68_g0': dict(row=68, nonce=0),
        'r5_normative_q150_g0': dict(row=150, nonce=0),
        'r5_normative_q136_g20': dict(row=136, nonce=8),
    }
    bounds = {k: dict(measured_base_wire_bytes=by[v['row']]['wire_bytes'] + v['nonce'],
                      verify_ms_median=by[v['row']]['verify_ms_median'],
                      **extension_bounds(by[v['row']], v['nonce'])) for k, v in profiles.items()}
    best = min(('r5_normative_q150_g0', 'r5_normative_q136_g20'),
               key=lambda k: bounds[k]['octic']['upper_bytes'])
    corrected_headroom = bounds[best]['octic']['headroom_bytes']
    result = dict(
        target='SIT-BIP-0501 R7.4 (Turn 1221) and R7.5 (Turn 1229) production profile vs. R5.1-R5.3',
        finding='R7.4 production profile (b=8, q=68, no nonce) is R5-nonconformant: 68 equals the informative conjectured count at g=20, and the wire carries no R5.2 nonce, so g=0.',
        r5_queries_b8=table, z3=z, delivered_by_r7_4=delivered, measured=rows, profiles=bounds,
        cheapest_normative_profile=best,
        r7_5_headroom_claim_bytes=R7_5_HEADROOM_CLAIM,
        corrected_octic_headroom_bytes=corrected_headroom,
        headroom_shrink_bytes=R7_5_HEADROOM_CLAIM - corrected_headroom,
        blockers_remaining=[
            'SR1-F12: R7.x must adopt an R5-normative query profile (q>=150 at g=0, or q>=136 with the R5.2 nonce at b=8) and remeasure',
            'SR1-F11: batching/fold challenges in F_p^8 with F_p^4 mask (quartic gives ~61.8 Grover bits)',
            'SR1-F8: complete seed proof (HMAC relation + wiring) must be built and weighed; ZKBoo baseline 5.53M WU'],
        scope='Booleanity component and FRI query term only. Extension figures are upper bounds derived from measured base-field wires. HMAC relation, copy/wiring argument and complete-proof weight are not built.')
    print(json.dumps(result, indent=1, sort_keys=True))
    print('PASS: R7.4 q=68 reproduces %d B with g=0 -> %.0f Johnson bits (%.0f quantum) < 224; R5 needs q=150 (g=0) or 136 (g=20); measured base %d B / %d B; cheapest normative octic upper bound %d B; corrected headroom %d B vs R7.5 claim %d B'
          % (base['wire_bytes'], delivered['johnson_bits'], delivered['johnson_quantum_bits'],
             by[150]['wire_bytes'], by[136]['wire_bytes'] + 8, bounds[best]['octic']['upper_bytes'],
             corrected_headroom, R7_5_HEADROOM_CLAIM))


if __name__ == '__main__':
    main()
