#!/usr/bin/env python3
'''SIT-BIP-0002 R6.22: admission gate for Falcon key-recovery disclosure.

Normative text (no consensus change; extends R6.21.5):

  R6.22.1 The Turn 1056/1061 key-recovery operand stays INVALID under leaf
          version 0xc2 (R6.21). No leaf version is assigned to it.
  R6.22.2 Charge-admission criterion. Under R6.5 one-dimensional charged
          weight, an input whose verification costs r standard checks of its
          scheme must be charged at least ceil(r * K), K = 4,000,000 /
          (1.2 * H). A new key encoding that trades witness bytes for CPU
          may be proposed for a new leaf version only if, on a paired one-core
          measurement, max(w_new, ceil(r_max * K)) < charged weight of the
          incumbent encoding. For Falcon (H = 2,306, K = 1,445.5) against
          FD-1 (1,780 WU) this means r_max <= 1,779 / K = 1.2307.
  R6.22.3 Any such leaf version also needs its own Red-Team uniqueness
          audit (R6.21.5). Turn 1061 tests length aliasing only.

Why: under a single charged-weight resource, bytes saved below the CPU charge
buy no block space. This script recomputes the comparison from the committed
Turn 1061 receipt (benchmarks/falcon_disclosure_batch_inverse.json), using the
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
T1061 = ROOT / 'benchmarks' / 'falcon_disclosure_batch_inverse.json'
T1061_SHA = '18c01bb40799f0d1975b621774bff2a5bfa2b00d23966029fdcdd9484be00a02'
T1060 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_21_fd1_falcon_key_frame.py'
T1032_DATA = ROOT / 'benchmarks' / 'falcon_first_disclosure_radix.json'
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


def main():
    fd1 = load(T1060, 'r6_21')
    BLOCK, H, FLOOR = fd1.BLOCK_WU, fd1.H_FALCON, fd1.FLOOR_WU
    K = F(BLOCK) / (F(12, 10) * H)
    require(math.ceil(K) == FLOOR, 'R6.5 Falcon constant drift')

    def input_wu(key_len):
        return (fd1.STRIPPED_INPUT_WU + 1 + fd1.cs_len(fd1.SIG_BYTES) + fd1.SIG_BYTES
                + fd1.cs_len(key_len) + key_len + 1 + fd1.SCRIPT_B + 1 + fd1.CONTROL_B)

    def charge(r, w):
        return max(w, math.ceil(r * K))

    w_fd1 = input_wu(FD1_FRAME)
    require(w_fd1 == 1780, 'FD-1 input weight differs from Turn 1060 (1,780 WU)')

    raw = T1061.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    require(sha == T1061_SHA, 'Turn 1061 receipt digest differs: ' + sha)
    data = json.loads(raw)
    fx, samples = data['public_fixtures'], data['samples']
    require(len(fx) == 48 and len({f['key'] for f in fx}) == 48, 'fixture count')
    require(len(samples) == 12, 'sample count')
    for f in fx:
        pk = bytes.fromhex(f['key'])
        require(len(pk) == 897 and hashlib.sha256(pk).hexdigest() == f['commitment'], 'fixture key/commitment')
    ratios = [F(s['cpu_ns']['batch'], s['cpu_ns']['standard']) for s in samples]
    ind = [F(s['cpu_ns']['individual'], s['cpu_ns']['standard']) for s in samples]
    r_med, r_min, r_max = statistics.median(ratios), min(ratios), max(ratios)
    require(abs(float(r_med) - data['summary']['median_paired_batch_over_standard']) < 1e-9, 'median ratio drift')
    us = data['summary']['median_us_per_payment']
    op = sorted(len(bytes.fromhex(f['operand'])) for f in fx)
    require(all(253 <= n < 65536 for n in op), 'CompactSize class')
    require(abs(statistics.median(897 - n for n in op) - data['summary']['median_operand_bytes_saved_vs_standard']) < 1e-9, 'bytes drift')

    if T1032_DATA.exists():
        d = json.loads(T1032_DATA.read_text())['profiles']
        base, extra = F(d['standard']['median_cpu_ns_per_payment']), F(d['radix_stream32']['median_paired_extra_cpu_ns_per_payment'])
        src = str(T1032_DATA.relative_to(ROOT))
    else:
        base, extra = F(37813.6328125), F(1570.4453125)
        src = 'Turn 1032 printed receipt (dataset absent)'
    r_fd1 = (base + extra) / base
    c_fd1 = charge(r_fd1, w_fd1)
    require(c_fd1 == w_fd1, 'FD-1 is expected to be weight-bound')

    w_rec = [input_wu(n) for n in op]
    c_med = [charge(r_med, w) for w in w_rec]
    c_max = [charge(r_max, w) for w in w_rec]
    loses = all(c > c_fd1 for c in c_med) and all(c > c_fd1 for c in c_max)
    require(loses, 'recovery would beat FD-1; R6.22 text must change')
    ideal = [charge(F(1), w) for w in w_rec]

    r_star = F(c_fd1 - 1) / K
    std_us = F(us['standard'])
    allowed_overhead_us = (r_star - 1) * std_us
    measured_overhead_us = F(us['batch']) - std_us

    c_hyp = math.ceil(r_max * K)
    n_blk = BLOCK // c_hyp
    equiv = n_blk * r_max
    require(equiv <= F(12, 10) * H, 'hypothetical recovery charge breaks 1.2x')
    require(BLOCK // (c_hyp - 1) * r_max > F(12, 10) * H or c_hyp - 1 < min(w_rec), 'charge not minimal')

    r, w = z3.Real('r'), z3.Int('w')
    rk = r * q(K)
    chg = z3.If(z3.ToReal(w) >= rk, z3.ToReal(w), rk)

    def solve(*cs):
        s = z3.Solver()
        s.add(*cs)
        return str(s.check())

    zr = {
        'measured_min_ratio_beats_fd1': solve(w >= 0, r >= q(r_min), chg < c_fd1),
        'break_even_ratio_beats_fd1': solve(w == min(w_rec), r == q(r_star), chg <= c_fd1 - 1),
        'above_break_even_beats_fd1': solve(w >= 0, r > q(r_star), chg <= c_fd1 - 1),
    }
    require(zr == {'measured_min_ratio_beats_fd1': 'unsat', 'break_even_ratio_beats_fd1': 'sat',
                   'above_break_even_beats_fd1': 'unsat'}, 'z3 results ' + json.dumps(zr))

    med = lambda xs: statistics.median(xs)
    print(json.dumps({
        'status': 'PASS',
        'rule': 'R6.22: recovery disclosure stays invalid under 0xc2; a byte-for-CPU encoding is admissible only if max(w_new, ceil(r_max*K)) < incumbent charged WU',
        'imports': {'t1060': str(T1060.relative_to(ROOT)), 't1060_sha256': hashlib.sha256(T1060.read_bytes()).hexdigest(),
                    't1061_receipt_sha256': sha, 'fd1_cpu_source': src},
        'K_wu_per_standard_check': round(float(K), 4),
        'ratio_batch_over_standard': {'min': round(float(r_min), 4), 'median': round(float(r_med), 4), 'max': round(float(r_max), 4)},
        'ratio_individual_over_standard_median': round(float(med(ind)), 4),
        'fd1': {'frame_bytes': FD1_FRAME, 'input_wu': w_fd1, 'cpu_ratio': round(float(r_fd1), 4), 'charged_wu': c_fd1},
        'recovery': {'operand_bytes_min_median_max': [op[0], med(op), op[-1]],
                     'input_wu_min_median_max': [min(w_rec), med(w_rec), max(w_rec)],
                     'charged_wu_at_median_ratio': [min(c_med), max(c_med)],
                     'charged_wu_at_max_ratio': [min(c_max), max(c_max)],
                     'extra_charged_wu_vs_fd1_median': med(c_med) - c_fd1,
                     'ideal_r1_charged_wu_median': med(ideal),
                     'ideal_r1_saving_vs_fd1_wu': c_fd1 - med(ideal)},
        'break_even': {'r_star': round(float(r_star), 5), 'standard_us': float(std_us),
                       'allowed_overhead_us': round(float(allowed_overhead_us), 3),
                       'measured_overhead_us': round(float(measured_overhead_us), 3),
                       'required_overhead_speedup': round(float(measured_overhead_us / allowed_overhead_us), 3)},
        'block_safety_if_charged': {'charge_wu': c_hyp, 'inputs_per_block': n_blk,
                                    'standard_check_equivalents': round(float(equiv), 1),
                                    'budget_1p2x': round(float(F(12, 10) * H), 1)},
        'z3': zr,
        'scope': 'Analysis of the committed Turn 1061 receipt (48 liboqs Falcon-padded-512 keys, 12 paired one-core samples, Python dispatch included in all modes) under the R6.21 weight model with 34/33-byte script/control placeholders. No new timing, no block replay, no Bitcoin Core relay test.',
    }, indent=1, sort_keys=True, default=str))


if __name__ == '__main__':
    main()
