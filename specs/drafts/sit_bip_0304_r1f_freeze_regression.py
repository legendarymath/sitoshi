#!/usr/bin/env python3
'''SIT-BIP-0304 R1-F: v0.8 freeze regression for FE-1 (tapleaf 0xc4).

Directive 9 timebox. FE-1 got its rule at Turn 1075 (V1-V5) and its
adversarial pricing at Turn 1080 (R1.1-R1.3). This file adds NO rule. It:
  F1 re-runs the unmodified Turn 1075 conformance script once (16 honest
     liboqs keys, ~567 mutants, Python-vs-native-C differential, Z3 alias
     uniqueness);
  F2 re-runs the unmodified Turn 1080 R1 script in RUNS fresh processes and
     requires charge_rule == 'weight' in every run;
  F3 requires max r_FE over all runs < 1,483 / K (the ratio at which a CPU
     surcharge would first exceed the smallest legal FE-1 input), and reports
     the headroom;
  F4 requires the largest tail-free FE-1 input to stay below FD-1's 1,780 WU;
  F5 recomputes the exact HashToPoint tails: the first extension is priced
     (about 2^-104 per salt), and the second doubling must be < 2^-128;
  F6 checks that the frozen 0xc2 files (R6.21, R6.23) are present and records
     their hashes, since FE-1 must not modify 0xc2.

Frozen FE-1 rule set (no structural change unless the Red-Team breaks it):
  Leaf 0xc4 commits SHA256(0xe1 || pack14(NTT(h))). First disclosure is
  0xd1 || enc(s1) || tail. Valid iff stock Falcon-512 accepts the committed
  key (V1-V5). Charge = weight while r_FE <= 1,483/K. On any platform
  measurement with r_FE > 1,483/K, R1.2's fallback max(weight, ceil(r_FE*K))
  applies automatically, so a slower verifier host cannot break the 1.2x
  block budget.
Scope: same as Turns 1075/1080 (one pinned core, stand-in sighash, 34/33-byte
script/control placeholders). No block replay or Bitcoin Core relay test.
'''
import hashlib
import importlib.util
import json
import math
import os
import subprocess
import sys
import time
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
FE1 = HERE / 'sit_bip_0304_falcon_evaluation_committed_key.py'
R1 = HERE / 'sit_bip_0304_r1_adversarial_encoding_cost.py'
FROZEN_0XC2 = [HERE / 'sit_bip_0002_r6_21_fd1_falcon_key_frame.py',
               HERE / 'sit_bip_0002_r6_23_falcon_0xc2_freeze.py']
RUNS = int(os.environ.get('FE1_R1F_RUNS', '3'))
FD1_INPUT_WU = 1780
MIN_LEGAL_WU = 1483
Q, N = 12289, 512


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def run_json(path, timeout):
    t = time.time()
    p = subprocess.run([sys.executable, str(path)], capture_output=True, text=True, timeout=timeout)
    if p.returncode != 0:
        tail = (p.stdout[-1500:] + '\n' + p.stderr[-1500:]).strip()
        raise SystemExit('FAIL: %s exited %d\n%s' % (path.name, p.returncode, tail))
    out = p.stdout
    i = out.find('{')
    require(i >= 0, path.name + ' printed no JSON')
    d = json.loads(out[i:])
    require(d.get('status') == 'PASS', path.name + ' status ' + str(d.get('status')))
    return d, round(time.time() - t, 1)


def log2_binom_lower_tail(n, need, p):
    lp, lq = math.log(p), math.log(1 - p)
    terms = [math.lgamma(n + 1) - math.lgamma(j + 1) - math.lgamma(n - j + 1) + j * lp + (n - j) * lq
             for j in range(need)]
    mx = max(terms)
    return (mx + math.log(sum(math.exp(t - mx) for t in terms))) / math.log(2)


def main():
    t0 = time.time()
    for p in [FE1, R1] + FROZEN_0XC2:
        require(p.exists(), 'missing ' + p.name)

    # F1: Turn 1075 conformance, unmodified.
    fe, fe_s = run_json(FE1, 900)
    require(fe['leaf_version'] == '0xc4', 'leaf version')
    require(fe['normative_verdicts']['honest'] == {'accept': 16}, 'honest keys accepted')
    nd = fe['native_differential_vs_t1069_c']
    require(nd['disagreements'] == 0 and nd['native_accepts'] == 16, 'Python/native differential')
    require(fe['z3']['centered_alias'] == 'unsat', 'operand alias uniqueness')
    require(fe['pricing']['min_legal_input_wu'] == MIN_LEGAL_WU, 'minimum legal FE-1 input drift')
    require(fe['pricing']['fd1_input_wu'] == FD1_INPUT_WU, 'FD-1 weight drift')
    K = F(fe['pricing']['K_wu_per_standard_check']).limit_denominator(10 ** 6)
    honest_wu = fe['pricing']['fe1_input_wu_min_median_max']

    # F2: R1 in fresh processes.
    runs = []
    for i in range(RUNS):
        d, s = run_json(R1, 600)
        g = d['gate']
        require(g['charge_rule'] == 'weight' and g['charge_equals_weight'], 'run %d: charge must equal weight' % i)
        require(g['min_legal_input_wu'] == MIN_LEGAL_WU, 'run %d: floor drift' % i)
        require(d['z3'] == {'adversarial_gate_exceeds_weight': 'unsat', 'mixed_block_over_budget': 'unsat',
                            'mixed_block_control_above_cap': 'sat'}, 'run %d: z3 %s' % (i, d['z3']))
        require(d['w4_hash_extension']['log2_p_second_doubling_per_salt'] < -128, 'run %d: second doubling' % i)
        runs.append({'r_fe': g['r_fe'], 'r_fe_without_w4': g['r_fe_without_w4'],
                     'r_ext': d['w4_hash_extension']['r_ext_stock_checks'],
                     'cpu_charge_wu': g['cpu_charge_wu'], 'max_tail_free_input_wu': d['r1_3']['max_tail_free_input_wu'],
                     'std_us': d['cpu_us_per_input_median']['std_honest'], 'wall_s': s})

    # F3: headroom against the flip point 1483/K.
    flip = F(MIN_LEGAL_WU) / K
    r_max = max(r['r_fe'] for r in runs)
    require(F(r_max).limit_denominator(10 ** 6) < flip, 'r_FE %.4f reaches flip point %.4f' % (r_max, float(flip)))
    require(math.ceil(F(r_max).limit_denominator(10 ** 6) * K) <= MIN_LEGAL_WU, 'CPU charge exceeds floor')
    headroom = float(flip) / r_max - 1

    # F4: every tail-free FE-1 input is lighter than FD-1.
    tf = max(r['max_tail_free_input_wu'] for r in runs)
    require(tf < FD1_INPUT_WU, 'tail-free FE-1 must weigh less than FD-1')

    # F5: exact HashToPoint tails (5q/2^16 acceptance per 16-bit word).
    p_acc = 5 * Q / 65536
    l1 = log2_binom_lower_tail(640, N, p_acc)
    l2 = log2_binom_lower_tail(1280, N, p_acc)
    require(-128 < l1 < -96, 'first extension tail out of expected band: %.2f' % l1)
    require(l2 < -128, 'second doubling must be negligible')

    out = {
        'status': 'PASS',
        'rule': 'SIT-BIP-0304 R1-F: FE-1 (0xc4) frozen for v0.8 = V1-V5 + R1.1-R1.3; no rule change',
        'imports': {'fe1_sha256': sha(FE1), 'r1_sha256': sha(R1),
                    'frozen_0xc2_sha256': {p.name: sha(p) for p in FROZEN_0XC2}},
        'f1_conformance': {'honest_accepts': 16, 'native_cases': nd['cases'], 'native_disagreements': 0,
                           'honest_input_wu_min_median_max': honest_wu, 'wall_s': fe_s},
        'f2_r1_runs': runs,
        'f3_gate': {'K_wu_per_standard_check': round(float(K), 4), 'flip_ratio_1483_over_K': round(float(flip), 4),
                    'r_fe_max_over_runs': r_max, 'r_fe_min_over_runs': min(r['r_fe'] for r in runs),
                    'headroom_pct': round(100 * headroom, 2), 'charge_rule': 'weight'},
        'f4_weight': {'min_legal_input_wu': MIN_LEGAL_WU, 'max_tail_free_input_wu': tf, 'fd1_input_wu': FD1_INPUT_WU,
                      'honest_saving_vs_fd1_wu_median': FD1_INPUT_WU - honest_wu[1]},
        'f5_hash_to_point': {'log2_p_first_extension_per_salt': round(l1, 2),
                             'log2_p_second_doubling_per_salt': round(l2, 2),
                             'expected_salts_to_grind_one_extension_log2': round(-l1, 2),
                             'treatment': 'priced anyway; charge is still weight, so conservatism is free'},
        'open_for_adoption': ['independent Red-Team review of FE-1 V1-V5 and R1',
                              'cross-platform r_FE (ARM64) below 1.0259 or R1.2 fallback exercised',
                              'block-level replay and Bitcoin Core relay of 0xc4 spends'],
        'elapsed_s': round(time.time() - t0, 1),
    }
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
