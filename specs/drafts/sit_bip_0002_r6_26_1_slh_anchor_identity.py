#!/usr/bin/env python3
"""SIT-BIP-0002 R6.26.1 -- SLH-DSA anchor-identity erratum for the frozen v0.8 price table.

No row, byte or consensus rule changes. R6.26 stays frozen. Only the measurement procedure
for rho and its re-pricing triggers becomes exact.

Problem: R6.26 defines rho = t_check / t_SLH but does not say which SLH-DSA verifier gives
t_SLH. Turn 1377 measured a cross-key verifier 3.60031x faster than stock liboqs on 1,024
inputs. Turn 1382 measured single-spend paths 3.1254x (AVX2 FORS, paired) and 3.2717x
(scalar, ratio of medians) faster. If a re-measurement divides by one of these, every row
crosses its trigger. Rows are never lowered in v0.8, so each new SLH optimization would raise
PQ fees again, even though no check got slower.

Normative text (R6.26.1):
  1. t_SLH in R6.26 sections 3-4 is the per-check time of the ANCHOR implementation:
     FIPS 205 SLH-DSA-SHA2-128s, pure, empty context, one signature per call through
     liboqs 0.18 OQS_SIG_verify (SLH_DSA_PURE_SHA2_128S), built with the same compiler flags
     and CPU-feature mask as the numerator, timed on the same pinned core in the same run.
  2. Batched, cross-key, multi-lane or otherwise optimized SLH verifiers may be used by nodes
     but never form the denominator. A report that times one must also time the anchor in
     the same paired run, and it must state rho against the anchor.
  3. The 1.2*H bound is absolute: 1.2 * 494 anchor verifications on the measuring CPU.
     A faster verifier for any algorithm can only shorten block validation, so it never
     triggers re-pricing.
  4. Numerator rule and triggers are unchanged from R6.26 (worst profile per row;
     tightening-only).
"""
import hashlib
import json
import math
import sys
from fractions import Fraction as Fr
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
R626 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_26_rho_envelope_freeze.py'
BENCH_1382 = ROOT / 'benchmarks' / 'slh128s_single_spend_fors.json'

BLOCK_WU = 4_000_000
H = BLOCK_WU // 8_094
CAP = Fr(6, 5) * H
MU = Fr(1, 4)

ROWS = {
    'ML-DSA-44': {'frozen_wu': 3256, 'witness_wu_min': 2423},
    'Falcon-512': {'frozen_wu': 1446, 'witness_wu_min': 669},
    'Falcon-padded-512': {'frozen_wu': 1446, 'witness_wu_min': 669},
}
SLH = {'frozen_wu': 6721, 'witness_wu_min': 7859}
PQ = list(ROWS)
# R6.26 per-row envelope (worst of 5 x86 profiles, stock-anchor denominator).
ENV = {'ML-DSA-44': Fr('0.1716'), 'Falcon-512': Fr('0.1026'), 'Falcon-padded-512': Fr('0.0885')}

# Measured SLH speedups over stock liboqs (archived RunPod outputs, stored as literals).
SPEEDUPS = {
    'T1382_single_spend_avx2_paired': Fr('3.1253517710279723'),
    'T1382_single_spend_scalar_median_ratio': Fr('435.36741666666666') / Fr('133.07189583333334'),
    'T1377_cross_key_16_paired': Fr('3.63276'),
    'T1377_cross_key_1024_paired': Fr('3.60031'),
}


def require(c, m):
    if not c:
        print('FAIL: ' + m)
        sys.exit(1)


def eff(r):
    return max(r['frozen_wu'], r['witness_wu_min'])


def q(x):
    x = Fr(x)
    return z3.Q(x.numerator, x.denominator)


def trigger(k):
    n = BLOCK_WU // eff(ROWS[k])
    return min(CAP / ((1 + MU) * n), Fr(ROWS[k]['frozen_wu']) * CAP / (BLOCK_WU * (1 + MU)))


def rho_break(k):
    return CAP / (BLOCK_WU // eff(ROWS[k]))


def required_wu(rho):
    return math.ceil(BLOCK_WU * rho * (1 + MU) / CAP)


def over_cap(rhos, slh_cost):
    """sat iff an integer mix of checks fits 4e6 WU and costs > CAP anchor verifications."""
    s = z3.Solver()
    n = {k: z3.Int('n_' + k.replace('-', '_')) for k in PQ}
    ns = z3.Int('n_slh')
    for v in list(n.values()) + [ns]:
        s.add(v >= 0)
    s.add(z3.Sum([n[k] * eff(ROWS[k]) for k in PQ]) + ns * eff(SLH) <= BLOCK_WU)
    s.add(z3.Sum([z3.ToReal(n[k]) * q(rhos[k]) for k in PQ]) + z3.ToReal(ns) * q(slh_cost) > q(CAP))
    r = s.check()
    model = None
    if r == z3.sat:
        m = s.model()
        model = {k: m.eval(n[k]).as_long() for k in PQ}
        model['SLH'] = m.eval(ns).as_long()
    return str(r), model


def lp_worst(rhos, slh_cost):
    """LP-relaxation upper bound on block cost (anchor units) and the densest check type."""
    dens = {k: rhos[k] / eff(ROWS[k]) for k in PQ}
    dens['SLH'] = Fr(slh_cost) / eff(SLH)
    best = max(dens, key=lambda k: dens[k])
    return dens[best] * BLOCK_WU, best


def find_key(obj, key):
    if isinstance(obj, dict):
        if key in obj and isinstance(obj[key], (int, float)):
            return obj[key]
        for v in obj.values():
            r = find_key(v, key)
            if r is not None:
                return r
    elif isinstance(obj, list):
        for v in obj:
            r = find_key(v, key)
            if r is not None:
                return r
    return None


def main():
    require(H == 494 and CAP == Fr(2964, 5), 'H/CAP moved')
    trig = {k: trigger(k) for k in PQ}
    require(round(float(trig['ML-DSA-44']), 4) == 0.3860, 'ML-DSA trigger drifted')
    require(round(float(trig['Falcon-512']), 4) == 0.1714, 'Falcon trigger drifted')

    # (A) R6.26 reproduced under the pinned stock anchor.
    base, _ = over_cap(ENV, 1)
    require(base == 'unsat', 'R6.26 envelope must fit 1.2*H with stock anchor')
    for k in PQ:
        require(ENV[k] <= trig[k] and required_wu(ENV[k]) <= ROWS[k]['frozen_wu'], 'frozen row broken: ' + k)

    # (B) Misreading: denominator = optimized SLH verifier. rho' = rho * s.
    rebased = {}
    for name, s in SPEEDUPS.items():
        rr = {k: ENV[k] * s for k in PQ}
        z, model = over_cap(rr, 1)
        rows = {k: {'rho_rebased': round(float(rr[k]), 4), 'trigger': round(float(trig[k]), 4),
                    'fires': rr[k] > trig[k], 'over_break_1p2H': rr[k] > rho_break(k),
                    'forced_row_wu': required_wu(rr[k]), 'frozen_wu': ROWS[k]['frozen_wu']} for k in PQ}
        worst_opt, dense = lp_worst(ENV, Fr(1) / s)
        h_opt = Fr(H) / s
        rebased[name] = {'speedup': round(float(s), 5), 'rows': rows, 'z3_over_cap_rebased': z,
                         'z3_witness_mix': model,
                         'misread_worst_over_optimized_H': round(float(worst_opt / h_opt), 3)}
        require(z == 'sat', 'rebased table must look over-cap for ' + name)
        require(all(v['fires'] and v['forced_row_wu'] > v['frozen_wu'] for v in rows.values()),
                'every row must be (spuriously) re-priced under ' + name)

    # (C) Pinned reading: nodes running an optimized SLH verifier, absolute anchor units.
    pinned = {}
    for name, s in SPEEDUPS.items():
        z, _ = over_cap(ENV, Fr(1) / s)
        worst, dense = lp_worst(ENV, Fr(1) / s)
        pinned[name] = {'z3_over_cap': z, 'lp_worst_anchor_units': round(float(worst), 2),
                        'densest': dense, 'worst_over_H': round(float(worst / H), 4)}
        require(z == 'unsat' and worst <= CAP, 'optimized-SLH node must stay within absolute cap')
    stock_worst, stock_dense = lp_worst(ENV, 1)
    require(stock_dense == 'SLH' and BLOCK_WU // eff(SLH) == 508, 'stock worst block should be 508 SLH')

    # (D) Discriminating controls on the pinned rule.
    slow = dict(ENV); slow['ML-DSA-44'] = Fr('0.40')
    ctrl_slow_fires = slow['ML-DSA-44'] > trig['ML-DSA-44']
    ctrl_slow_row = required_wu(slow['ML-DSA-44'])
    require(ctrl_slow_fires and ctrl_slow_row == 3374, 'numerator slowdown must still fire (3374 WU)')
    brk = dict(ENV); brk['Falcon-512'] = rho_break('Falcon-512') * Fr(101, 100)
    ctrl_break, _ = over_cap(brk, 1)
    require(ctrl_break == 'sat', 'Falcon at 1.01*rho_break must exceed cap')

    # (E) Ratchet demonstration: two successive SLH optimizations under the misreading.
    s1 = SPEEDUPS['T1382_single_spend_avx2_paired']
    s2 = SPEEDUPS['T1377_cross_key_1024_paired']
    ratchet = {k: [ROWS[k]['frozen_wu'], required_wu(ENV[k] * s1), required_wu(ENV[k] * s2)] for k in PQ}
    require(all(a < b <= c for a, b, c in ratchet.values()), 'ratchet must be monotone')

    bench = {'present': BENCH_1382.exists()}
    if bench['present']:
        try:
            v = find_key(json.loads(BENCH_1382.read_text()), 'stock_full_over_avx2_full')
            bench['stock_full_over_avx2_full'] = v
            bench['matches_literal'] = v is not None and abs(v - float(s1)) < 0.05
        except Exception as exc:
            bench['parsed'] = 'no (%s)' % type(exc).__name__

    out = {
        'spec': 'SIT-BIP-0002 R6.26.1 SLH anchor-identity erratum (0 rows, 0 consensus bytes)',
        'status': 'PASS', 'H': H, 'cap_anchor_verifies': float(CAP),
        'triggers': {k: round(float(v), 4) for k, v in trig.items()},
        'A_r626_stock_anchor_z3': base,
        'B_misread_rebased': rebased,
        'C_pinned_optimized_nodes': pinned,
        'stock_node_worst': {'lp_anchor_units': round(float(stock_worst), 2), 'integer_slh_checks': 508,
                             'over_H': round(508 / H, 4)},
        'D_controls': {'mldsa_rho_0.40_fires': ctrl_slow_fires, 'mldsa_rho_0.40_row_wu': ctrl_slow_row,
                       'falcon_1.01_break_z3': ctrl_break},
        'E_ratchet_wu_frozen_s3.125_s3.600': ratchet,
        'benchmark_1382': bench,
        'inputs_sha256': {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in [R626] if p.exists()},
        'z3_version': z3.get_version_string(),
        'scope': ('Speedups are archived x86 one-core results (Turns 1377, 1382). ARM64/Apple/RISC-V rho '
                  'against the pinned anchor remain unmeasured and are bounded by the unchanged triggers.'),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    w = rebased['T1377_cross_key_1024_paired']['rows']
    print('PASS: R6.26.1 misread denominator fires all 3 rows at every speedup (ML-DSA rho %.4f > %.4f, forced %d WU); '
          'pinned anchor unsat at 1.2xH on optimized nodes (worst %.2f anchor verifies = %.4fxH); '
          'control rho 0.40 -> 3374 WU; 0 rows changed'
          % (w['ML-DSA-44']['rho_rebased'], w['ML-DSA-44']['trigger'], w['ML-DSA-44']['forced_row_wu'],
             pinned['T1377_cross_key_1024_paired']['lp_worst_anchor_units'],
             pinned['T1377_cross_key_1024_paired']['worst_over_H']))
    return 0


if __name__ == '__main__':
    sys.exit(main())
