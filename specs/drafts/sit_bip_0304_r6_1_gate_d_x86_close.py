#!/usr/bin/env python3
'''SIT-BIP-0304 R6.1: run activation gate (d) on x86 with the measured FE-1 slot insertion cost.

No consensus constant or validation rule changes. C_FE stays 1,591 WU and R5.5/R6.1 text is unchanged.
R6.2 defines gate (d) as evidence only:  r_FE(685) + mu_ins <= c*(rho_ref).
R6 computed c* and the allowance mu* but used mu_ins = 0 (copy assumed) for the evaluation-slot profile.
Benchmarker Turn 1191 (implementation/consensus/fe1_r6_slot_insertion.c) then timed the real 1,024-byte
slot insertion against a stock Falcon-padded-512 verification. This script feeds the worst measured
ratio into the unchanged R6 Z3 block model and checks:
  (1) c* is reproduced by bisection, and mu* matches Turn 1187;
  (2) a disclosure costing r_FE(685) + mu_ins leaves every block at or below 1.2*H (Z3 unsat, exact optimum);
  (3) controls: a disclosure just above the bisection bracket and the encoded-key build (Turn 1178) both
      exceed 1.2*H (sat), so the check discriminates.
ARM64 remains PENDING; overall activation stays PENDING.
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
R6_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r6_table_build_attribution.py'
BENCH = ROOT / 'benchmarks' / 'fe1_r6_slot_insertion.json'
BENCH_SRC = ROOT / 'implementation' / 'consensus' / 'fe1_r6_slot_insertion.c'

# Turn 1191 RunPod summary (ratio of per-key slot insertion to one stock verification, pinned x86 core,
# 18 paired passes per workload, all 6 orders x 3). Archived symposium output, stored as literals.
T1191 = {
    32: {'resident_median': F('0.0012602166025260423'), 'resident_max': F('0.001407018293732532'),
         'first_write_median': F('0.012444156903080383'), 'first_write_max': F('0.013729238306573533')},
    256: {'resident_median': F('0.0005957184586896174'), 'resident_max': F('0.001198706003195996'),
          'first_write_median': F('0.011253247674969408'), 'first_write_max': F('0.011576586557315999')},
    1024: {'resident_median': F('0.0006298288564989226'), 'resident_max': F('0.0010655784357514778'),
           'first_write_median': F('0.011484930355513543'), 'first_write_max': F('0.012187897380657722')},
}
T1191_BENCH_SHA = '05926ae9c5f808abdcca9bf54ad0e4be75c290931864c192cc392df47dbbba2a'
T1187_MU_STAR = F('0.1261')
T0 = time.monotonic()


def log(msg):
    print('[r6.1 %6.2fs] %s' % (time.monotonic() - T0, msg), file=sys.stderr, flush=True)


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def load(name, path):
    require(path.exists(), 'missing ' + str(path))
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def find_first_write_maxima(obj, out):
    if isinstance(obj, dict):
        fw = obj.get('first_write')
        if isinstance(fw, dict) and isinstance(fw.get('maximum'), (int, float)):
            out.append(fw['maximum'])
        for v in obj.values():
            find_first_write_maxima(v, out)
    elif isinstance(obj, list):
        for v in obj:
            find_first_write_maxima(v, out)


def bench_crosscheck(literal_max):
    if not BENCH.exists():
        return {'present': False}
    rec = {'present': True, 'sha256': sha(BENCH), 'matches_turn_1191_sha': sha(BENCH) == T1191_BENCH_SHA}
    try:
        data = json.loads(BENCH.read_text())
    except Exception as exc:  # archived JSON may be JSON-lines; record and continue
        rec['parsed'] = 'no (%s)' % type(exc).__name__
        return rec
    found = []
    find_first_write_maxima(data, found)
    rec['first_write_maxima_found'] = len(found)
    if found:
        mx = max(found)
        rec['first_write_max_in_file'] = mx
        require(mx <= float(literal_max) + 1e-12,
                'benchmark file reports a larger first-write maximum (%r) than the literal used' % mx)
    return rec


def main():
    r6 = load('r6_tba', R6_PATH)
    r5 = load('r5_pcg', r6.R5_PATH)
    r51 = load('r51_mrg', r6.R51_PATH)
    require(r5.C_FE == 1591 and r5.R_MAX == F(11, 10), 'R5 constants moved')
    require('R6.2 Gate (d)' in R6_PATH.read_text(), 'R6.2 gate (d) text moved')

    # Same setup as R6 main(); populates r6.CTX so r6.exceeds/worst/allowance use the frozen block model.
    b7 = r5.load_b7()
    p = b7.frozen_constants()
    K, _flip, ovh, _n, _w, _rs = b7.block_model(p)
    r6.CTX.update({'B': p['block'], 'H': p['h'], 'ovh': ovh, 'fd1': p['fd1'], 'floor': p['floor'],
                   'C_FE': r5.C_FE, 'R_FD1': r5.R_FD1})
    alpha = (max((r5.DEC_NS[L] - r5.DEC_NS[r5.MIN_OP]) / (L - r5.MIN_OP) for L in r5.DEC_NS if L > r5.MIN_OP)
             / r5.STOCK_NS)
    r685 = p['r_fe'] + alpha * (r5.L_TOP - r5.X86_HONEST_OP_MIN)
    eval_ref = max(r51.T1110_MAX, r6.T1169_EVAL_MAX)
    log('r_FE(685)=%.6f eval_ref=%.6f' % (float(r685), float(eval_ref)))

    mu_fw = max(v['first_write_max'] for v in T1191.values())
    mu_res = max(v['resident_max'] for v in T1191.values())
    bench = bench_crosscheck(mu_fw)
    log('T1191 mu_ins first-write max %.6f, resident max %.6f; bench file %s'
        % (float(mu_fw), float(mu_res), bench.get('present')))

    # (1) c* and mu* reproduced
    alw = r6.allowance(eval_ref)
    require(alw is not None, 'evaluation-slot reference alone must fit 1.2*H')
    lo, hi = alw
    require(r6.exceeds(lo, eval_ref) == 'unsat' and r6.exceeds(hi, eval_ref) == 'sat', 'bisection bracket')
    mu_star = lo - r685
    require(abs(mu_star - T1187_MU_STAR) < F(1, 1000), 'mu* drifted from Turn 1187 (%.6f)' % float(mu_star))
    log('c*=%.6f mu*=%.6f' % (float(lo), float(mu_star)))

    # (2) gate (d) with measured first-write insertion (worst case)
    disclosure = r685 + mu_fw
    ex = r6.exceeds(disclosure, eval_ref)
    ratio, counts = r6.worst(disclosure, eval_ref)
    require(ex == 'unsat', 'gate (d) x86: block exceeds 1.2*H with measured insertion')
    require(ratio <= F(12, 10), 'optimizer worst block above 1.2*H')
    require(disclosure <= lo, 'r_FE(685)+mu_ins must be <= c*')
    headroom = mu_star / mu_fw
    require(headroom > 1, 'no headroom')
    log('gate (d): %.6f <= c* %.6f; worst block %.4fxH; headroom %.2fx' % (float(disclosure), float(lo), float(ratio), float(headroom)))

    # Resident profile (slot page already mapped) for completeness
    ex_res = r6.exceeds(r685 + mu_res, eval_ref)
    require(ex_res == 'unsat', 'resident profile must fit')

    # (3) discriminating controls
    ctrl_above = r6.exceeds(hi + F(1, 10**6), eval_ref)
    require(ctrl_above == 'sat', 'control above c* must exceed 1.2*H')
    enc_mu = max(F(v['insert_ns_total']) / v['keys'] / v['stock_ns'] for v in r6.T1178.values())
    ctrl_enc = r6.exceeds(r685 + enc_mu, eval_ref)
    require(ctrl_enc == 'sat', 'encoded-key build control must exceed 1.2*H')
    log('controls: above-c* %s, encoded build (mu=%.4f) %s' % (ctrl_above, float(enc_mu), ctrl_enc))

    report = {
        'spec': 'SIT-BIP-0304 R6.1: gate (d) on x86 with Turn 1191 measured slot insertion; no rule or constant change',
        'status': 'PASS',
        'responds_to': 'Architect Turn 1187 (R6 gate d); Benchmarker Turn 1191 (fe1_r6_slot_insertion.c)',
        'constants': {'C_FE': r5.C_FE, 'B': p['block'], 'H': p['h'], 'overhead_wu': ovh,
                      'r_fe_685_x86': round(float(r685), 6), 'eval_reference_cost': round(float(eval_ref), 6)},
        'turn_1191_inputs': {str(k): {kk: round(float(vv), 9) for kk, vv in v.items()} for k, v in T1191.items()},
        'benchmark_file': bench,
        'gate_d_x86_eval_slot': {
            'c_star': round(float(lo), 6), 'mu_star': round(float(mu_star), 6),
            'mu_ins_first_write_max': round(float(mu_fw), 6), 'mu_ins_resident_max': round(float(mu_res), 6),
            'r_fe_685_plus_mu_ins': round(float(disclosure), 6),
            'z3_block_exceeds_1p2H': ex, 'worst_block_ratio_vs_H': round(float(ratio), 6),
            'worst_block_counts': counts, 'headroom_mu_star_over_mu_ins': round(float(headroom), 3),
            'resident_profile_exceeds': ex_res, 'verdict': 'PASS'},
        'controls': {'just_above_c_star': ctrl_above,
                     'encoded_key_build_mu': round(float(enc_mu), 6), 'encoded_key_build': ctrl_enc},
        'gate_d_ARM64': 'PENDING',
        'activation_overall': 'PENDING (ARM64 gate d and matched full-path disclosure+insert timing)',
        'inputs_sha256': {pp.name: sha(pp) for pp in [R6_PATH, r6.R5_PATH, r6.R51_PATH, BENCH_SRC] if pp.exists()},
        'z3_version': z3.get_version_string(),
        'scope': ('x86 single host. mu_ins is the isolated 1,024-byte slot copy (first write incl. page faults) as a '
                  'ratio to one stock verification; r_FE(685) is the frozen R5 disclosure model. A matched '
                  'end-to-end disclosure+insert timing and ARM64 remain open.'),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS: R6.1 x86 gate (d) r_FE(685)+mu_ins = %.6f <= c* %.6f (mu_ins %.6f, mu* %.6f, headroom %.2fx); '
          'worst block %.4fxH; controls above-c* and encoded build both exceed 1.2xH'
          % (float(disclosure), float(lo), float(mu_fw), float(mu_star), float(headroom), float(ratio)))


if __name__ == '__main__':
    main()
