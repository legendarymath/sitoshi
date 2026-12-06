#!/usr/bin/env python3
'''SIT-BIP-0304 R6.2: gate (d) as three published limits that any CPU can check without Z3.

No consensus constant or validation rule changes. C_FE stays 1,591 WU. R5.x and R6.1 text is unchanged.
This replaces the Turn 1604 R6.2 attempt, which was reverted after its Z3 bisections exceeded 180 s.

Normative text (evidence only, never a validation input):
  R6.2.1 Merge lemma. An FE-1 disclosure and an FE-1 reference are both charged C_FE WU. In any block, a mix
         of nf disclosures (CPU c_d each) and nr references (CPU c_r each) costs at most
         max(c_d, c_r) * (nf + nr), and an all-max block reaches that cost. The worst block therefore depends
         only on m = max(c_d, c_r).
  R6.2.2 Exact allowance. Let cap = B - overhead, and for n FE-1 checks let
           g(n) = max over nd >= 0 of R_FD1*nd + floor((cap - C_FE*n - FD1_WU*nd) / FLOOR_WU),
         the most FD-1 plus stock-floor work that fits in the remaining weight. Then
           c* = min over 1 <= n <= floor(cap / C_FE) of (1.2*H - g(n)) / n,
         provided g(0) <= 1.2*H. No block exceeds 1.2*H if and only if m <= c*.
  R6.2.3 Published limits. A platform passes gate (d) if and only if all three of these hold, with each
         limit rounded down (6 decimals for c*, 9 for 1/K):
           L1  r_FE(685) + mu_ins <= C_STAR_PUB
           L2  rho_ref            <= C_STAR_PUB
           L3  alpha              <= ALPHA_PUB   (alpha*K <= 1, i.e. R5.4(b))
         R5.4(a) and R5.4(c) (each ratio <= R_MAX = 1.1) still apply unchanged.

Checks run here:
  (1) g(n) by vectorized integer enumeration for every n, cross-checked against a scalar loop at sampled n;
  (2) the merge lemma on a reduced-capacity instance, by full nf/nr/nd enumeration for 300 random (c_d, c_r);
  (3) Turn 1187's mu* = 0.1261 reproduced within 0.001;
  (4) six Z3 calls on the unchanged R6 block model: c* unsat and c* + 1e-9 sat (disclosure side and
      reference side), x86 R6.1 vector unsat, encoded-key control sat;
  (5) the portable checker agrees with Z3 on every vector, and the ARM64 row is PENDING.
'''
import hashlib
import importlib.util
import json
import random
import sys
import time
from fractions import Fraction as F
from pathlib import Path

import numpy as np
import z3

ROOT = Path(__file__).resolve().parents[2]
R61_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r6_1_gate_d_x86_close.py'
T1187_MU_STAR = F('0.1261')
T0 = time.monotonic()


def log(msg):
    print('[r6.2 %6.2fs] %s' % (time.monotonic() - T0, msg), file=sys.stderr, flush=True)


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


def floor_dec(x, digits):
    s = 10 ** digits
    return F((x.numerator * s) // x.denominator, s)


def g_vector(R, fd1, floor_wu, num, den):
    # Returns scaled g (times den) for remaining capacity R, plus the argmax (nd, ns).
    nd = np.arange(R // fd1 + 1, dtype=np.int64)
    ns = (R - fd1 * nd) // floor_wu
    v = num * nd + den * ns
    i = int(v.argmax())
    return int(v[i]), int(nd[i]), int(ns[i])


def g_scalar(R, fd1, floor_wu, num, den):
    best = 0
    for nd in range(R // fd1 + 1):
        v = num * nd + den * ((R - fd1 * nd) // floor_wu)
        best = max(best, v)
    return best


def brute4(cd, cr, rfd1, cap, c_fe, fd1, floor_wu):
    # Independent 4-way enumeration (ns maximized last; each ns adds +1 so greedy ns is optimal).
    best = F(0)
    for nf in range(cap // c_fe + 1):
        for nr in range((cap - c_fe * nf) // c_fe + 1):
            rem0 = cap - c_fe * (nf + nr)
            for nd in range(rem0 // fd1 + 1):
                ns = (rem0 - fd1 * nd) // floor_wu
                v = cd * nf + cr * nr + rfd1 * nd + ns
                if v > best:
                    best = v
    return best


def merged(cd, cr, rfd1, cap, c_fe, fd1, floor_wu):
    m = max(cd, cr)
    num, den = rfd1.numerator, rfd1.denominator
    return max(m * n + F(g_scalar(cap - c_fe * n, fd1, floor_wu, num, den), den)
               for n in range(cap // c_fe + 1))


def main():
    r61 = load('r61_gate', R61_PATH)
    r6 = load('r6_tba', r61.R6_PATH)
    r5 = load('r5_pcg', r6.R5_PATH)
    r51 = load('r51_mrg', r6.R51_PATH)
    require(r5.C_FE == 1591 and r5.R_MAX == F(11, 10), 'R5 constants moved')
    require('R6.2 Gate (d)' in r61.R6_PATH.read_text(), 'R6.2 gate (d) text moved in R6')

    b7 = r5.load_b7()
    p = b7.frozen_constants()
    K, _flip, ovh, _n, _w, _rs = b7.block_model(p)
    K = F(K)
    B, H, fd1, floor_wu, C_FE, R_FD1 = p['block'], p['h'], p['fd1'], p['floor'], r5.C_FE, r5.R_FD1
    r6.CTX.update({'B': B, 'H': H, 'ovh': ovh, 'fd1': fd1, 'floor': floor_wu, 'C_FE': C_FE, 'R_FD1': R_FD1})
    lim = F(12, 10) * H
    cap = B - ovh
    n_max = cap // C_FE
    num, den = R_FD1.numerator, R_FD1.denominator
    log('B=%d H=%d ovh=%d cap=%d n_max=%d fd1=%d floor=%d R_FD1=%d/%d' % (B, H, ovh, cap, n_max, fd1, floor_wu, num, den))

    # (1) g(n) table
    gt = [g_vector(cap - C_FE * n, fd1, floor_wu, num, den) for n in range(n_max + 1)]
    rng = random.Random(0x0304062)
    sample = sorted(set([0, 1, n_max, n_max - 1] + [rng.randrange(n_max + 1) for _ in range(24)]))
    for n in sample:
        require(gt[n][0] == g_scalar(cap - C_FE * n, fd1, floor_wu, num, den), 'g vector/scalar mismatch at n=%d' % n)
    require(F(gt[0][0], den) <= lim, 'a block with no FE-1 checks must fit 1.2*H')
    cands = [((lim - F(gt[n][0], den)) / n, n) for n in range(1, n_max + 1)]
    c_star, n_star = min(cands)
    log('g(n) table built; c* = %s = %.9f at n=%d (g=%.6f, nd=%d, ns=%d)'
        % (c_star, float(c_star), n_star, gt[n_star][0] / den, gt[n_star][1], gt[n_star][2]))

    def worst_exact(m):
        return max(m * n + F(gt[n][0], den) for n in range(n_max + 1))

    require(worst_exact(c_star) <= lim, 'c* must keep worst block <= 1.2*H')
    require(worst_exact(c_star + F(1, 10 ** 9)) > lim, 'c* + 1e-9 must exceed 1.2*H')

    # (2) merge lemma on reduced instances (full nf/nr enumeration)
    lemma_cases = 0
    for cap_s in (9000, 14000, 20000):
        for _ in range(100):
            cd = F(rng.randrange(0, 2000), 1000)
            cr = F(rng.randrange(0, 2000), 1000)
            a = brute4(cd, cr, R_FD1, cap_s, C_FE, fd1, floor_wu)
            b = merged(cd, cr, R_FD1, cap_s, C_FE, fd1, floor_wu)
            require(a == b, 'merge lemma failed at cap=%d cd=%s cr=%s' % (cap_s, cd, cr))
            lemma_cases += 1
    log('merge lemma: %d reduced-capacity cases, 0 mismatches' % lemma_cases)

    # Inputs identical to R6.1
    alpha = (max((r5.DEC_NS[L] - r5.DEC_NS[r5.MIN_OP]) / (L - r5.MIN_OP) for L in r5.DEC_NS if L > r5.MIN_OP)
             / r5.STOCK_NS)
    r685 = p['r_fe'] + alpha * (r5.L_TOP - r5.X86_HONEST_OP_MIN)
    eval_ref = max(r51.T1110_MAX, r6.T1169_EVAL_MAX)
    mu_fw = max(v['first_write_max'] for v in r61.T1191.values())
    enc_mu = max(F(v['insert_ns_total']) / v['keys'] / v['stock_ns'] for v in r6.T1178.values())
    enc_ref = max([v['stored_max'] for v in r6.T1178.values()] + list(r6.T1180_COLD.values()))

    # (3) Turn 1187 mu*
    mu_star = c_star - r685
    require(abs(mu_star - T1187_MU_STAR) < F(1, 1000), 'mu* %.6f drifted from Turn 1187' % float(mu_star))

    # Published limits
    C_STAR_PUB = floor_dec(c_star, 6)
    ALPHA_PUB = floor_dec(1 / K, 9)
    require(C_STAR_PUB <= c_star and c_star - C_STAR_PUB < F(1, 10 ** 6), 'c* rounding')
    require(ALPHA_PUB * K <= 1, 'alpha limit rounding')

    def gate_d_portable(row):
        vals = (row.get('r_fe_685'), row.get('mu_ins'), row.get('rho_ref'), row.get('alpha'))
        if any(v is None for v in vals):
            return 'PENDING', {}
        r, mu, rho, a = vals
        ch = {'L1_disclosure_plus_insert': bool(r + mu <= C_STAR_PUB),
              'L2_reference': bool(rho <= C_STAR_PUB),
              'L3_slope': bool(a <= ALPHA_PUB)}
        return ('PASS' if all(ch.values()) else 'FAIL'), ch

    rows = {
        'x86_eval_slot_R6_1': {'r_fe_685': r685, 'mu_ins': mu_fw, 'rho_ref': eval_ref, 'alpha': alpha},
        'ARM64_T_0304A': {'r_fe_685': None, 'mu_ins': None, 'rho_ref': None, 'alpha': None},
        'control_encoded_key_build': {'r_fe_685': r685, 'mu_ins': enc_mu, 'rho_ref': enc_ref, 'alpha': alpha},
        'control_just_above_c_star': {'r_fe_685': r685, 'mu_ins': C_STAR_PUB - r685 + F(1, 10 ** 6),
                                      'rho_ref': eval_ref, 'alpha': alpha},
    }
    verdicts = {k: gate_d_portable(v) for k, v in rows.items()}
    require(verdicts['x86_eval_slot_R6_1'][0] == 'PASS', 'x86 must pass portable gate (d)')
    require(verdicts['ARM64_T_0304A'][0] == 'PENDING', 'ARM64 must be PENDING')
    require(verdicts['control_encoded_key_build'][0] == 'FAIL', 'encoded build must fail')
    require(verdicts['control_just_above_c_star'][0] == 'FAIL', 'just-above control must fail')

    # (4) six Z3 calls on the unchanged R6 block model
    eps = F(1, 10 ** 9)
    zr = {
        'disclosure_at_c_star': r6.exceeds(c_star, eval_ref),
        'disclosure_above_c_star': r6.exceeds(c_star + eps, eval_ref),
        'reference_at_c_star': r6.exceeds(F(0), c_star),
        'reference_above_c_star': r6.exceeds(F(0), c_star + eps),
        'x86_r6_1_vector': r6.exceeds(r685 + mu_fw, eval_ref),
        'encoded_key_control': r6.exceeds(r685 + enc_mu, enc_ref),
    }
    z_exp = {'disclosure_at_c_star': 'unsat', 'disclosure_above_c_star': 'sat', 'reference_at_c_star': 'unsat',
             'reference_above_c_star': 'sat', 'x86_r6_1_vector': 'unsat', 'encoded_key_control': 'sat'}
    for k, v in z_exp.items():
        require(zr[k] == v, 'Z3 %s expected %s got %s' % (k, v, zr[k]))
    log('z3 %s' % zr)

    # (5) portable verdict agrees with Z3 (PASS => unsat, FAIL => sat for these vectors)
    agree = {'x86_eval_slot_R6_1': verdicts['x86_eval_slot_R6_1'][0] == 'PASS' and zr['x86_r6_1_vector'] == 'unsat',
             'control_encoded_key_build': verdicts['control_encoded_key_build'][0] == 'FAIL'
             and zr['encoded_key_control'] == 'sat'}
    require(all(agree.values()), 'portable checker disagrees with Z3')
    x86_worst = worst_exact(max(r685 + mu_fw, eval_ref)) / H
    require(x86_worst <= F(12, 10), 'x86 exact worst block above 1.2*H')
    runtime = time.monotonic() - T0
    require(runtime < 150, 'runtime budget exceeded (%.1f s)' % runtime)

    report = {
        'spec': 'SIT-BIP-0304 R6.2: exact c* by integer enumeration; gate (d) as three published limits; no rule or constant change',
        'status': 'PASS',
        'responds_to': 'Architect Turn 1604 (R6.2 reverted at 180 s); Release Editor Turn 1610 (ARM64 gate d open)',
        'constants': {'B': B, 'H': H, 'overhead_wu': ovh, 'C_FE': C_FE, 'FD1_WU': fd1, 'FLOOR_WU': floor_wu,
                      'R_FD1': str(R_FD1), 'K': str(K), 'max_fe1_checks_per_block': n_max},
        'exact_c_star': {'value': str(c_star), 'decimal': round(float(c_star), 9), 'argmin_n': n_star,
                         'g_at_argmin': round(gt[n_star][0] / den, 6), 'fd1_at_argmin': gt[n_star][1],
                         'stock_floor_at_argmin': gt[n_star][2],
                         'vs_R_MAX': 'c* above R_MAX; R5.4(a)/(c) stay the tighter per-ratio caps' if c_star > r5.R_MAX
                         else 'c* at or below R_MAX'},
        'published_limits': {'C_STAR_PUB': str(C_STAR_PUB), 'ALPHA_PUB_per_byte': str(ALPHA_PUB),
                             'L1': 'r_FE(685) + mu_ins <= C_STAR_PUB', 'L2': 'rho_ref <= C_STAR_PUB',
                             'L3': 'alpha <= ALPHA_PUB'},
        'mu_star': {'value': round(float(mu_star), 6), 'turn_1187': float(T1187_MU_STAR)},
        'merge_lemma_cases': lemma_cases,
        'g_vector_scalar_samples': len(sample),
        'portable_verdicts': {k: {'verdict': v[0], 'checks': v[1]} for k, v in verdicts.items()},
        'x86_inputs': {'r_fe_685': round(float(r685), 6), 'mu_ins_first_write_max': round(float(mu_fw), 6),
                       'rho_ref_eval': round(float(eval_ref), 6), 'alpha_per_byte': float(alpha),
                       'alpha_times_K': round(float(alpha * K), 6),
                       'exact_worst_block_vs_H': round(float(x86_worst), 6)},
        'controls': {'encoded_mu': round(float(enc_mu), 6), 'encoded_ref': round(float(enc_ref), 6)},
        'z3': zr, 'z3_expected': z_exp, 'z3_calls': len(zr), 'z3_version': z3.get_version_string(),
        'portable_agrees_with_z3': agree,
        'gate_d_ARM64': 'PENDING (no qualifying T-0304A result in the digest)',
        'activation_overall': 'PENDING (ARM64)',
        'inputs_sha256': {pp.name: sha(pp) for pp in [R61_PATH, r61.R6_PATH, r6.R5_PATH, r6.R51_PATH] if pp.exists()},
        'runtime_s': round(runtime, 2),
        'scope': ('Block arithmetic on frozen constants. x86 ratios are archived single-host measurements (Turns 1165, '
                  '1110/1169, 1178/1180, 1191). The published limits let an ARM64 submitter check gate (d) with '
                  'four measured ratios and no solver. ARM64 itself is unmeasured.'),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS: R6.2 exact c* = %.9f (n=%d), mu* = %.6f (T1187 0.1261); limits C*_pub=%s alpha_pub=%s; '
          'x86 L1 %.6f PASS, encoded build FAIL; merge lemma %d/%d; Z3 %d calls as expected; %.1f s'
          % (float(c_star), n_star, float(mu_star), C_STAR_PUB, ALPHA_PUB, float(r685 + mu_fw),
             lemma_cases, lemma_cases, len(zr), runtime))


if __name__ == '__main__':
    main()
