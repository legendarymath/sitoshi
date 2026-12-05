#!/usr/bin/env python3
'''SIT-BIP-0002 R6.24: close the Falcon key-recovery encoding line for v0.8.

Normative text (no consensus change; extends R6.22, leaves the R6.23 freeze intact):

  R6.24.1 The Turn 1065 fused recovery operand (verify while reconstructing the
          committed key) stays INVALID under leaf version 0xc2. No leaf version
          is assigned to it.
  R6.24.2 Measurement rule for the R6.22.2 gate. r is the paired ratio of complete
          per-input verification CPU on one core in one process. A fixed cost d
          shared by both paths (FFI dispatch, harness hashing) can only lower the
          measured ratio: (t_new - d)/(t_std - d) >= t_new/t_std whenever
          t_new > t_std > d >= 0. A candidate whose harness ratio already exceeds
          r* fails. A candidate below r* must be re-measured without shared
          overhead before it can be admitted.
  R6.24.3 Closure (Directive 9). The recovery-encoding line R6.21-R6.24 is closed
          for v0.8. It reopens only with a native in-process receipt showing
          r_max < r* = 1,779/K. The full saving per first disclosure exists only
          for r <= w_rec/K.

This script recomputes the gate from the committed Turn 1065 receipt, using the
R6.21 weight model imported unmodified.
'''
import hashlib
import importlib.util
import json
import math
import statistics
from fractions import Fraction as F
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
T1060 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_21_fd1_falcon_key_frame.py'
T1064 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_22_falcon_recovery_admission_gate.py'
T1067 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_23_falcon_0xc2_freeze.py'
T1032_DATA = ROOT / 'benchmarks' / 'falcon_first_disclosure_radix.json'
T1065_NAME = 'falcon_committed_key_fused_verify.json'
T1065_SHA = '7e4a98e390aedf7e230feafa62ac7e173997106f7cfc31be357a308ac436b26b'
T1065_PRINTED = {'standard_us': '39.70371875', 'fused_us': '50.238791666666664',
                 'stock_us': '88.32853125', 'r_med': '1.266907162788383', 'op_median': 614}
R6_22_OVERHEAD_SPEEDUP = 4.812
FD1_FRAME = 874


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def q(fr):
    return z3.Q(fr.numerator, fr.denominator)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.exists() else None


def find_receipt():
    cands = []
    for d in ('benchmarks', 'implementation'):
        base = ROOT / d
        if base.exists():
            cands += sorted(base.rglob('*.json'), key=lambda p: (p.name != T1065_NAME, str(p)))
    for p in cands:
        try:
            raw = p.read_bytes()
        except OSError:
            continue
        if hashlib.sha256(raw).hexdigest() == T1065_SHA:
            return p, raw
    return None, None


def solve(*cs):
    s = z3.Solver()
    s.add(*cs)
    return str(s.check())


def main():
    fd1 = load(T1060, 'r6_21')
    BLOCK, H, FLOOR = fd1.BLOCK_WU, fd1.H_FALCON, fd1.FLOOR_WU
    K = F(BLOCK) / (F(12, 10) * H)
    budget = F(12, 10) * H
    require(math.ceil(K) == FLOOR, 'R6.5 Falcon constant drift')

    def input_wu(n):
        return (fd1.STRIPPED_INPUT_WU + 1 + fd1.cs_len(fd1.SIG_BYTES) + fd1.SIG_BYTES
                + fd1.cs_len(n) + n + 1 + fd1.SCRIPT_B + 1 + fd1.CONTROL_B)

    def charge(r, w):
        return max(w, math.ceil(r * K))

    w_fd1 = input_wu(FD1_FRAME)
    require(w_fd1 == 1780, 'FD-1 input weight differs from Turn 1060 (1,780 WU)')
    if T1032_DATA.exists():
        d = json.loads(T1032_DATA.read_text())['profiles']
        base = F(d['standard']['median_cpu_ns_per_payment'])
        extra = F(d['radix_stream32']['median_paired_extra_cpu_ns_per_payment'])
        fd1_src = str(T1032_DATA.relative_to(ROOT))
    else:
        base, extra = F(37813.6328125), F(1570.4453125)
        fd1_src = 'Turn 1032 printed receipt (dataset absent)'
    r_fd1 = (base + extra) / base
    c_fd1 = charge(r_fd1, w_fd1)
    require(c_fd1 == w_fd1, 'FD-1 is expected to be weight-bound')
    r_star = F(c_fd1 - 1) / K
    require(round(float(r_star), 5) == 1.23071, 'R6.22 break-even drift')

    path, raw = find_receipt()
    if path is not None:
        data = json.loads(raw)
        rows, samples, summ = data['fixtures'], data['samples'], data['summary']
        require(data.get('algorithm') == 'Falcon-padded-512', 'algorithm')
        require(len(rows) == 48 and len({r['pk'] for r in rows}) == 48, 'fixture count')
        require(all(len(bytes.fromhex(r['pk'])) == 897 for r in rows), 'key length')
        vals = [s['batch_thread_ns'] for s in samples]
        require(len(vals) == 12, 'sample count')
        flt = statistics.median([v['recover_fused'] / v['standard'] for v in vals])
        require(abs(flt - summ['paired_median_fused_over_standard']) < 1e-12, 'median ratio drift')
        ratios = sorted(F(v['recover_fused'], v['standard']) for v in vals)
        stock_med = statistics.median([F(v['recover_and_stock'], v['standard']) for v in vals])
        op = sorted(len(bytes.fromhex(r['operand'])) for r in rows)
        require(statistics.median(op) == summ['median_recovery_operand_bytes'], 'operand bytes drift')
        us = summ['median_us_per_payment']
        std_us, fused_us = F(us['standard']), F(us['recover_fused'])
        r_min, r_med, r_max = ratios[0], statistics.median(ratios), ratios[-1]
        source = str(path.relative_to(ROOT))
    else:
        p = T1065_PRINTED
        std_us, fused_us = F(p['standard_us']), F(p['fused_us'])
        r_med = F(p['r_med'])
        r_min = r_max = None
        stock_med = F(p['stock_us']) / std_us
        op = [p['op_median']]
        source = 'Turn 1065 printed receipt (dataset absent; r_max >= r_med, so a median failure implies a gate failure)'
    r_gate = r_max if r_max is not None else r_med

    require(all(253 <= n < 65536 for n in op), 'CompactSize class')
    w_rec = [input_wu(n) for n in op]
    c_med = [charge(r_med, w) for w in w_rec]
    c_gate = [charge(r_gate, w) for w in w_rec]
    require(all(c > c_fd1 for c in c_med) and all(c > c_fd1 for c in c_gate),
            'fused recovery would beat FD-1; R6.24.1 must change')
    c_best = None if r_min is None else [charge(r_min, w) for w in w_rec]

    w_mid = input_wu(math.ceil(statistics.median(op)))
    r_full = F(w_mid) / K
    curve = {}
    for num in (100, 105, 110, 115, 120, 123):
        rr = F(num, 100)
        curve['%.2f' % float(rr)] = c_fd1 - charge(rr, w_mid)
    need_med = (r_med - 1) / (r_star - 1)
    need_gate = (r_gate - 1) / (r_star - 1)
    allowed_us = (r_star - 1) * std_us
    measured_us = fused_us - std_us

    c_hyp = math.ceil(r_gate * K)
    n_blk = BLOCK // c_hyp
    equiv = n_blk * r_gate
    require(equiv <= budget, 'hypothetical fused charge breaks 1.2x')

    r, w = z3.Real('r'), z3.Int('w')
    rk = r * q(K)
    chg = z3.If(z3.ToReal(w) >= rk, z3.ToReal(w), rk)
    tf, ts, dd = z3.Reals('t_new t_std d')
    zr = {
        'measured_median_ratio_beats_fd1': solve(w >= 0, r >= q(r_med), chg < c_fd1),
        'break_even_ratio_beats_fd1': solve(w == min(w_rec), r == q(r_star), chg <= c_fd1 - 1),
        'above_break_even_beats_fd1': solve(w >= 0, r > q(r_star), chg <= c_fd1 - 1),
        'shared_overhead_raises_ratio': solve(dd >= 0, ts > dd, tf > ts, (tf - dd) * ts < tf * (ts - dd)),
        'shared_overhead_control_tf_below_ts': solve(dd > 0, ts > dd, tf > dd, tf < ts, (tf - dd) * ts < tf * (ts - dd)),
    }
    want = {'measured_median_ratio_beats_fd1': 'unsat', 'break_even_ratio_beats_fd1': 'sat',
            'above_break_even_beats_fd1': 'unsat', 'shared_overhead_raises_ratio': 'unsat',
            'shared_overhead_control_tf_below_ts': 'sat'}
    require(zr == want, 'z3 results ' + json.dumps(zr))

    med = statistics.median
    out = {
        'status': 'PASS',
        'rule': 'R6.24: fused recovery stays invalid under 0xc2; gate ratios with shared harness cost are lower bounds; recovery-encoding line closed for v0.8',
        'imports': {'t1060_sha256': digest(T1060), 't1064_sha256': digest(T1064), 't1067_sha256': digest(T1067),
                    't1065_receipt': source, 't1065_receipt_sha256': T1065_SHA if path is not None else None,
                    'fd1_cpu_source': fd1_src},
        'K_wu_per_standard_check': round(float(K), 4),
        'fd1': {'frame_bytes': FD1_FRAME, 'input_wu': w_fd1, 'cpu_ratio': round(float(r_fd1), 4), 'charged_wu': c_fd1},
        'fused': {'ratio_min_median_max': [None if r_min is None else round(float(r_min), 4), round(float(r_med), 4),
                                           None if r_max is None else round(float(r_max), 4)],
                  'recover_then_stock_ratio_median': round(float(stock_med), 4),
                  'operand_bytes_min_median_max': [op[0], med(op), op[-1]],
                  'input_wu_min_median_max': [min(w_rec), med(w_rec), max(w_rec)],
                  'charged_wu_at_median_ratio': [min(c_med), max(c_med)],
                  'charged_wu_at_gate_ratio': [min(c_gate), max(c_gate)],
                  'extra_charged_wu_vs_fd1_median': med(c_med) - c_fd1,
                  'best_sample_charged_wu': None if c_best is None else [min(c_best), max(c_best)],
                  'best_sample_beats_fd1': None if c_best is None else any(c < c_fd1 for c in c_best)},
        'break_even': {'r_star': round(float(r_star), 5), 'standard_us': float(std_us),
                       'allowed_overhead_us': round(float(allowed_us), 3),
                       'measured_overhead_us': round(float(measured_us), 3),
                       'required_overhead_speedup_median': round(float(need_med), 4),
                       'required_overhead_speedup_gate': round(float(need_gate), 4),
                       'r6_22_required_overhead_speedup': R6_22_OVERHEAD_SPEEDUP},
        'saving_curve_wu_vs_fd1_at_median_operand': curve,
        'full_saving_ratio_limit': round(float(r_full), 4),
        'block_safety_if_charged': {'charge_wu': c_hyp, 'inputs_per_block': n_blk,
                                    'standard_check_equivalents': round(float(equiv), 1),
                                    'budget_1p2x': round(float(budget), 1)},
        'z3': zr,
        'scope': 'Analysis of the committed Turn 1065 receipt (48 liboqs Falcon-padded-512 keys, 12 paired one-core passes over all six mode orders, ctypes dispatch included in every mode) under the R6.21 weight model with 34/33-byte script/control placeholders. No new timing, block replay or Bitcoin Core relay test.',
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))


if __name__ == '__main__':
    main()
