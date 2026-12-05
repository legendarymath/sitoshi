#!/usr/bin/env python3
'''SIT-BIP-0304 R6: who pays to build the FE-1 key table. Answers Release Editor Turn 1182.

No consensus constant or validation rule changes. C_FE stays 1,591 WU and R5.5 stays frozen.
R6 settles how the cost is attributed and adds activation-gate check (d).

Normative text:
  R6.1 Who pays. An FE-1 (0xc4) table slot holds the 512 evaluations of h, as 16-bit integers
       (1,024 bytes, FE-1.4.6), that the inserting check has already recovered and range-checked.
       Inserting a slot is a copy, paid for inside that check's C_FE charge. A reference verifies in
       the evaluation domain against the slot. Rebuilding the key in coefficient form or as the
       897-byte encoded key is not part of the consensus cost model, and C_FE does not budget it.
  R6.2 Gate (d) (evidence only, never a validation input). On every panel platform, the measured
       insertion cost mu_ins (stock-verify units) must satisfy r_FE(685) + mu_ins <= c*(rho_ref),
       where c* is the largest per-disclosure cost at which no block of at most 4,000,000 WU, mixing
       0xc4 disclosures, 0xc4 references, FD-1 disclosures and stock-floor checks, exceeds 1.2*H.
  R6.3 Informative. Encoded-key caches (Turns 1178 and 1180) meet R_MAX on references but are not a
       conforming cost profile. Building the key eagerly at disclosure, or lazily at the first
       reference, lets an adversarial block exceed 1.2*H on any node that runs such a cache.

The script loads the frozen R5 constants, the B7 block model and the R5.1 reference receipt. It uses
the Turn 1178 and 1180 RunPod measurements, stored below as literals, and checks each backend
with Z3 (feasibility, exact worst block, and bisection for c*).
'''
import hashlib
import importlib.util
import json
import sys
import time
from fractions import Fraction as F
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
R5_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r5_per_check_charge_gate.py'
R51_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r5_1_measured_reference_gate.py'
R3_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r3_insert_or_reject_table.py'
SOURCES = [ROOT / 'implementation' / 'consensus' / 'fe1_r5_reference_key_materialization.py',
           ROOT / 'implementation' / 'consensus' / 'fe1_encoded_key_cache_residency.py',
           ROOT / 'implementation' / 'formal' / 'release_fe1_materialization_break_even_z3.py',
           ROOT / 'implementation' / 'consensus' / 'fe1_reference_table_cost.cpp']

# Turn 1178 RunPod (pinned x86 core, Falcon-padded-512, 256 payments, 18 paired batches per workload).
T1178 = {
    1: {'insert_ns_total': 10265, 'keys': 1, 'stock_ns': F('37633.009765625'),
        'stored_max': F('1.0040274584617392'), 'rebuild_max': F('1.130588173449003')},
    256: {'insert_ns_total': 2123946, 'keys': 256, 'stock_ns': F('37705.875'),
          'stored_max': F('1.0130074787459447'), 'rebuild_max': F('1.220132779862551')},
}
# Turn 1180 RunPod first-reference (cold) maxima that were archived in the symposium output.
T1180_COLD = {
    '256_table_flush_over_direct_flush': F('1.0054306496071588'),
    '256_table_flush_over_direct_touch': F('1.0064079673902833'),
    '1024_table_touch_over_direct_touch': F('1.0124431622604944'),
    '1024_table_flush_over_direct_flush': F('1.0037293046155356'),
    '1024_table_flush_over_direct_touch': F('1.0038840101990685'),
}
T1169_EVAL_MAX = F('0.5382')
T0 = time.monotonic()
CTX = {}


def log(msg):
    print('[r6 %6.2fs] %s' % (time.monotonic() - T0, msg), file=sys.stderr, flush=True)


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def load(name, path):
    require(path.exists(), 'missing ' + str(path))
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def q(x):
    return z3.Q(x.numerator, x.denominator)


def block(c_d, c_r):
    nf, nr, nd, ns = z3.Ints('nf nr nd ns')
    c = CTX
    cons = [nf >= 0, nr >= 0, nd >= 0, ns >= 0,
            c['ovh'] + c['C_FE'] * nf + c['C_FE'] * nr + c['fd1'] * nd + c['floor'] * ns <= c['B']]
    cpu = (q(c_d) * z3.ToReal(nf) + q(c_r) * z3.ToReal(nr) + q(c['R_FD1']) * z3.ToReal(nd)
           + z3.ToReal(ns))
    return cons, cpu, (nf, nr, nd, ns)


def exceeds(c_d, c_r):
    cons, cpu, _ = block(c_d, c_r)
    s = z3.Solver()
    s.set('timeout', 60000)
    s.add(*cons, cpu > q(F(12, 10) * CTX['H']))
    return str(s.check())


def worst(c_d, c_r):
    cons, cpu, ns = block(c_d, c_r)
    o = z3.Optimize()
    o.set('timeout', 120000)
    o.add(*cons)
    o.maximize(cpu)
    require(o.check() == z3.sat, 'optimizer')
    m = o.model()
    v = m.eval(cpu, model_completion=True)
    val = F(v.numerator_as_long(), v.denominator_as_long())
    counts = dict(zip(('fe1_disclosures', 'fe1_references', 'fd1_disclosures', 'stock_floor_checks'),
                      [m.eval(x, model_completion=True).as_long() for x in ns]))
    return val / CTX['H'], counts


def allowance(c_r):
    # Largest c_d with no block above 1.2*H (bisection on Z3 feasibility).
    if exceeds(F(0), c_r) == 'sat':
        return None
    lo, hi = F(0), F(3)
    require(exceeds(hi, c_r) == 'sat', 'bisection upper bound')
    for _ in range(34):
        mid = (lo + hi) / 2
        if exceeds(mid, c_r) == 'unsat':
            lo = mid
        else:
            hi = mid
    return lo, hi


def main():
    r5 = load('r5', R5_PATH)
    r51 = load('r51', R51_PATH)
    require(r5.C_FE == 1591 and r5.R_MAX == F(11, 10), 'R5 constants moved')
    require('FE-1.4.6  A 0xc4 slot holds the 512 evaluations' in R3_PATH.read_text(), 'FE-1.4.6 slot text moved')
    b7 = r5.load_b7()
    p = b7.frozen_constants()
    K, _flip, ovh, _n, _w, _rs = b7.block_model(p)
    K = F(K)
    CTX.update({'B': p['block'], 'H': p['h'], 'ovh': ovh, 'fd1': p['fd1'], 'floor': p['floor'],
                'C_FE': r5.C_FE, 'R_FD1': r5.R_FD1})
    rc = F(r5.C_FE) / K
    n_max = (p['block'] - ovh) // r5.C_FE
    r_block_naive = F(12, 10) * p['h'] / n_max
    alpha = (max((r5.DEC_NS[L] - r5.DEC_NS[r5.MIN_OP]) / (L - r5.MIN_OP) for L in r5.DEC_NS if L > r5.MIN_OP)
             / r5.STOCK_NS)
    r685 = p['r_fe'] + alpha * (r5.L_TOP - r5.X86_HONEST_OP_MIN)
    log('K=%.4f rc=%.6f n_max=%d naive per-check block limit %.6f r_FE(685)=%.6f'
        % (float(K), float(rc), n_max, float(r_block_naive), float(r685)))

    mu = {k: F(v['insert_ns_total']) / v['keys'] / v['stock_ns'] for k, v in T1178.items()}
    mu_max = max(mu.values())
    enc_ref = max([v['stored_max'] for v in T1178.values()] + list(T1180_COLD.values()))
    rebuild = max(v['rebuild_max'] for v in T1178.values())
    eval_ref = max(r51.T1110_MAX, T1169_EVAL_MAX)
    log('mu per key: 1 key %.4f, 256 keys %.4f; encoded ref max %.4f; rebuild max %.4f; eval ref %.4f'
        % (float(mu[1]), float(mu[256]), float(enc_ref), float(rebuild), float(eval_ref)))

    backends = {
        'A_eval_slot_R6_normative': {'disclosure': r685, 'reference': eval_ref,
                                     'note': 'slot = verified evaluations (copy); reference ratio includes eval_build_lookup'},
        'B_encoded_eager_build': {'disclosure': r685 + mu_max, 'reference': enc_ref,
                                  'note': 'Turn 1178 build at insertion; Turn 1178/1180 warm and cold references'},
        'C_encoded_build_at_reference': {'disclosure': r685, 'reference': rebuild,
                                         'note': 'lazy first reference to a distinct key, or rebuild every time'},
    }
    results = {}
    for name, b in backends.items():
        ex = exceeds(b['disclosure'], b['reference'])
        ratio, counts = worst(b['disclosure'], b['reference'])
        alw = allowance(b['reference'])
        row = {'disclosure_cost': round(float(b['disclosure']), 6), 'reference_cost': round(float(b['reference']), 6),
               'z3_block_exceeds_1p2H': ex, 'worst_block_ratio_vs_H': round(float(ratio), 6),
               'worst_block_ratio_vs_1p2H_budget': round(float(ratio / F(12, 10)), 6),
               'worst_block_counts': counts, 'note': b['note']}
        if alw is None:
            row['c_star'] = None
            row['insertion_allowance_mu_star'] = None
        else:
            lo, hi = alw
            require(exceeds(lo, b['reference']) == 'unsat' and exceeds(hi, b['reference']) == 'sat', 'bisection bracket')
            row['c_star'] = round(float(lo), 6)
            row['insertion_allowance_mu_star'] = round(float(lo - r685), 6)
            row['insertion_allowance_ns_at_t1178_stock'] = round(float((lo - r685) * T1178[256]['stock_ns']), 1)
        require((ex == 'sat') == (ratio > F(12, 10)), 'Z3 feasibility and optimum disagree for ' + name)
        results[name] = row
        log('%s: exceeds=%s worst=%.4fxH c*=%s' % (name, ex, float(ratio), row['c_star']))

    A, B, C = (results[k] for k in backends)
    require(A['z3_block_exceeds_1p2H'] == 'unsat', 'R6 normative evaluation-slot profile must hold 1.2*H')
    require(B['z3_block_exceeds_1p2H'] == 'sat', 'expected eager encoded build to exceed 1.2*H')
    require(C['z3_block_exceeds_1p2H'] == 'sat', 'expected build-at-reference to exceed 1.2*H')
    require(A['insertion_allowance_mu_star'] is not None and A['insertion_allowance_mu_star'] >= 0, 'gate (d) x86')
    gate_d_enc = B['insertion_allowance_mu_star']
    gate_d = {
        'x86_eval_slot': {'mu_ins': 0, 'mu_star': A['insertion_allowance_mu_star'], 'verdict': 'PASS',
                          'basis': 'copy of verified evaluations; even charging slot build to the reference (eval_build_lookup) fits'},
        'x86_encoded_key_cache': {'mu_ins': round(float(mu_max), 6),
                                  'mu_star': results['B_encoded_eager_build']['insertion_allowance_mu_star'],
                                  'verdict': 'FAIL'},
        'ARM64': {'verdict': 'PENDING', 'bounties': ['T-0304-ARM64-RFE', 'T-0304-ARM64-BAND', 'T-0304-ARM64-REF']},
    }
    # Recompute mu_star for the encoded profile using its own reference cost.
    enc_alw = allowance(enc_ref)
    require(enc_alw is not None, 'encoded reference alone must fit')
    mu_star_enc = enc_alw[0] - r685
    gate_d['x86_encoded_key_cache']['mu_star'] = round(float(mu_star_enc), 6)
    require(mu_max > mu_star_enc, 'encoded build cost should exceed its allowance')
    gate_d['x86_encoded_key_cache']['shortfall_ns_per_key'] = round(float((mu_max - mu_star_enc) * T1178[1]['stock_ns']), 1)

    report = {
        'spec': 'SIT-BIP-0304 R6: table-build cost attributed to the inserting check; gate (d); no rule or constant change',
        'status': 'PASS',
        'responds_to': 'Release Editor Turn 1182; Benchmarker Turns 1178 and 1180',
        'constants': {'B': p['block'], 'H': p['h'], 'K': round(float(K), 6), 'C_FE': r5.C_FE,
                      'rc': round(float(rc), 6), 'overhead_wu': ovh, 'max_c_fe_checks_per_block': n_max,
                      'naive_per_check_block_limit': round(float(r_block_naive), 6),
                      'r_fe_685_x86': round(float(r685), 6)},
        'measured_inputs': {'mu_per_key_1': round(float(mu[1]), 6), 'mu_per_key_256': round(float(mu[256]), 6),
                            'insert_ns_per_key_256': round(float(F(T1178[256]['insert_ns_total']) / 256), 1),
                            'encoded_reference_max': round(float(enc_ref), 6),
                            'rebuild_reference_max': round(float(rebuild), 6),
                            'eval_reference_max': round(float(eval_ref), 6),
                            't1180_cold_maxima': {k: round(float(v), 6) for k, v in T1180_COLD.items()}},
        'backends': results,
        'gate_d': gate_d,
        'activation_overall': 'PENDING (ARM64)',
        'inputs_sha256': {pp.name: sha(pp) for pp in [R5_PATH, R51_PATH, R3_PATH] + SOURCES if pp.exists()},
        'z3_version': z3.get_version_string(),
        'scope': ('Block arithmetic on frozen constants with archived single-host x86 medians and paired maxima. '
                  'Encoded-key results apply only to nodes that choose that backend; they do not split consensus. '
                  'ARM64 insertion and reference costs remain unmeasured.'),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS: R6 eval-slot worst block %.4fxH (<=1.2, mu*=%.4f); encoded eager %.4fxH, build-at-ref %.4fxH; '
          'encoded build %.4f > allowance %.4f'
          % (A['worst_block_ratio_vs_H'], A['insertion_allowance_mu_star'], B['worst_block_ratio_vs_H'],
             C['worst_block_ratio_vs_H'], float(mu_max), float(mu_star_enc)))


if __name__ == '__main__':
    main()
