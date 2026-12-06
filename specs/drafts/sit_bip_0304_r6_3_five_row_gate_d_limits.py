#!/usr/bin/env python3
'''SIT-BIP-0304 R6.3: gate (d) cutoff recomputed with all five check types in the block.

No consensus constant or validation rule changes. C_FE stays 1,591 WU. R5.x, R6.1, the R6.2 merge lemma
and R6.2 limit L3 are unchanged. R6.3 replaces only the value of C_STAR_PUB used by L1 and L2.

Why: R6.2 computed c* from a block holding FE-1, FD-1 and stock Falcon checks only. A block may also hold
ML-DSA-44 (3,256 WU) and SLH-DSA-128s (6,721 WU) checks, which carry slightly more verify work per WU than
stock Falcon. Turns 1640 and 1651 put the five-type FE-1 ceiling at 7062907/6415360.

Normative text (evidence only, never a validation input):
  R6.3.1 Five-type allowance. Let room = 4,000,000 - 1,018 WU. For r WU let G(r) be the most verify work,
         in stock-Falcon units, of any mix of FD-1 (1,780 WU, R_FD1 each), Falcon (1,446 WU, 1),
         ML-DSA-44 (3,256 WU, 2306/1024) and SLH-DSA-128s (6,721 WU, 2306/496) checks of total weight
         at most r. Then
           c* = min over 1 <= n <= floor(room / 1591) of (1.2 * 2306 - G(room - 1591 n)) / n,
         provided G(room) <= 1.2 * 2306. No block exceeds 1.2x honest work iff max(c_d, c_r) <= c*.
  R6.3.2 C_STAR_PUB = c* rounded down to 6 decimals. R6.2.3 L1 and L2 use this value; L3 is unchanged.
  R6.3.3 Every platform row judged under R6.2 is re-judged under R6.3.2. ARM64 stays PENDING.

Checks: exact int64 knapsack for G at every weight; c* as an exact Fraction for FD-1 = 0 and for the
recorded R_FD1; equality with 7062907/6415360; tightness (c* fits, c* + 1e-9 exceeds); direct enumeration
of the 26 tightest FE-1 counts; Red-Team Turn 1651 exact_max agrees exactly (new cutoff tight, old R6.2
cutoff above 1.2x); x86 row re-judged with R6.2's own inputs.
Usage for testers: --check R_FE685 MU_INS RHO_REF  (decimal strings; prints L1/L2 verdict, no Z3).
'''
import hashlib
import importlib.util
import json
import math
import sys
import time
from fractions import Fraction as F
from pathlib import Path

import numpy as np

T0 = time.monotonic()
ROOT = Path(__file__).resolve().parents[2]
RT1651 = ROOT / 'implementation' / 'redteam' / 'sit_bip_0001_v09_fd1_joint_polygon_and_stale_fd1_claim_audit.py'
R61 = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r6_1_gate_d_x86_close.py'

BLOCK, OVH = 4000000, 1018
ROOM = BLOCK - OVH
FE_WU, FD_WU = 1591, 1780
FAL_WU, FAL_H = 1446, 2306
ML_WU, ML_H = 3256, 1024
SLH_WU, SLH_H = 6721, 496
LIMIT = F(6 * FAL_H, 5)
TARGET = F(7062907, 6415360)
REC_FD = F(5041162, 4840145)
W_ML, W_SLH = F(FAL_H, ML_H), F(FAL_H, SLH_H)
N_MAX = ROOM // FE_WU
BRUTE_R_MAX = 300000

D = 1
for _v in (LIMIT, REC_FD, W_ML, W_SLH):
    D = math.lcm(D, _v.denominator)
LD = int(LIMIT * D)


def log(m):
    print('[r6.3 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


def require(c, m):
    if not c:
        print('FAIL: ' + m)
        sys.exit(1)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def floor_dec(x, digits):
    s = 10 ** digits
    return F((x.numerator * s) // x.denominator, s)


def items(d, five):
    it = [(FD_WU, d), (FAL_WU, F(1))]
    if five:
        it += [(ML_WU, W_ML), (SLH_WU, W_SLH)]
    return it


def envelope(its):
    # Exact unbounded knapsack in scaled int64: best[r] = max work (times D) within r WU.
    # Binary splitting: copies of cost w*2^k, each used at most once, cover every count <= r // w.
    best = np.zeros(ROOM + 1, dtype=np.int64)
    for w, v in its:
        vd = v * D
        require(vd.denominator == 1, 'item value not integral after scaling')
        work, cost = int(vd), w
        if work == 0:
            continue
        while cost <= ROOM:
            np.maximum(best[cost:], best[:-cost] + work, out=best[cost:])
            cost *= 2
            work *= 2
    return best


def ceiling(best):
    require(int(best[ROOM]) <= LD, 'a block with no FE-1 checks exceeds 1.2x')
    cands = sorted((F(LD - int(best[ROOM - FE_WU * n]), n * D), n) for n in range(1, N_MAX + 1))
    return cands[0][0], cands[0][1], cands


def worst(best, c):
    return max(c * n + F(int(best[ROOM - FE_WU * n]), D) for n in range(N_MAX + 1))


def brute(r, d, five):
    dd = int(d * D)
    wml, wslh = int(W_ML * D), int(W_SLH * D)
    best, wit = -1, None
    for s in range((r // SLH_WU + 1) if five else 1):
        r1 = r - SLH_WU * s
        for m in range((r1 // ML_WU + 1) if five else 1):
            r2 = r1 - ML_WU * m
            fd = np.arange(r2 // FD_WU + 1, dtype=np.int64)
            val = dd * fd + D * ((r2 - FD_WU * fd) // FAL_WU)
            i = int(val.argmax())
            tot = int(val[i]) + m * wml + s * wslh
            if tot > best:
                k = int(fd[i])
                best = tot
                wit = {'slh_128s': s, 'ml_dsa_44': m, 'fd1': k, 'falcon': (r2 - FD_WU * k) // FAL_WU}
    return best, wit


def rejudge_x86(c_pub, b5):
    try:
        r61 = load('r61_gate', R61)
        r6 = load('r6_tba', r61.R6_PATH)
        r5 = load('r5_pcg', r6.R5_PATH)
        r51 = load('r51_mrg', r6.R51_PATH)
        b7 = r5.load_b7()
        p = b7.frozen_constants()
        _K, _flip, ovh, _n, _w, _rs = b7.block_model(p)
        consts = (p['block'], p['h'], p['floor'], p['fd1'], ovh, r5.C_FE, F(r5.R_FD1))
        match = consts == (BLOCK, FAL_H, FAL_WU, FD_WU, OVH, FE_WU, REC_FD)
        alpha = (max((r5.DEC_NS[L] - r5.DEC_NS[r5.MIN_OP]) / (L - r5.MIN_OP) for L in r5.DEC_NS if L > r5.MIN_OP)
                 / r5.STOCK_NS)
        r685 = F(p['r_fe'] + alpha * (r5.L_TOP - r5.X86_HONEST_OP_MIN))
        eval_ref = F(max(r51.T1110_MAX, r6.T1169_EVAL_MAX))
        mu_fw = F(max(v['first_write_max'] for v in r61.T1191.values()))
    except Exception as e:
        return {'verdict': 'NOT_REJUDGED', 'reason': repr(e)[:240]}
    l1 = r685 + mu_fw <= c_pub
    l2 = eval_ref <= c_pub
    wr = worst(b5, max(r685 + mu_fw, eval_ref)) / FAL_H
    ok = l1 and l2 and wr <= F(12, 10)
    return {'verdict': 'PASS' if ok else 'FAIL', 'model_constants_match_r6_chain': match,
            'r6_chain_constants': [str(x) for x in consts],
            'r_fe_685_plus_mu_ins': round(float(r685 + mu_fw), 6), 'rho_ref': round(float(eval_ref), 6),
            'L1': l1, 'L2': l2, 'exact_worst_block_vs_honest': round(float(wr), 9),
            'margin_L1_to_new_cutoff': round(float(c_pub - r685 - mu_fw), 6)}


def main():
    argv = sys.argv[1:]
    envs, res = {}, {}
    for label, d, five in (('five_fd0', F(0), True), ('five_fdrec', REC_FD, True),
                           ('three_fd0', F(0), False), ('three_fdrec', REC_FD, False)):
        b = envelope(items(d, five))
        c, n, cands = ceiling(b)
        envs[label] = (b, d, five, cands)
        res[label] = {'c_star': str(c), 'decimal': round(float(c), 9), 'argmin_n': n}
        log('%s c* = %s = %.9f at n=%d' % (label, c, float(c), n))
    c5 = min(envs['five_fd0'][3][0][0], envs['five_fdrec'][3][0][0])
    c3 = envs['three_fdrec'][3][0][0]
    c_pub = floor_dec(c5, 6)
    c_pub_old = floor_dec(c3, 6)

    if argv[:1] == ['--check']:
        require(len(argv) == 4, 'usage: --check R_FE685 MU_INS RHO_REF')
        r, mu, rho = (F(a) for a in argv[1:4])
        ch = {'L1_disclosure_plus_insert': r + mu <= c_pub, 'L2_reference': rho <= c_pub}
        print(json.dumps({'C_STAR_PUB': str(c_pub), 'checks': ch,
                          'verdict': 'PASS' if all(ch.values()) else 'FAIL',
                          'note': 'L3 (alpha) and R5.4(a)/(c) apply per R6.2, unchanged'}))
        return

    require(envs['five_fd0'][3][0][0] == TARGET, 'five-type c* at FD-1 = 0 is not 7062907/6415360')
    require(envs['five_fdrec'][3][0][0] == TARGET, 'five-type c* at recorded FD-1 is not 7062907/6415360')
    for label in ('five_fd0', 'five_fdrec'):
        b = envs[label][0]
        require(worst(b, c5) == LIMIT, '%s: c* not tight' % label)
        require(worst(b, c5 + F(1, 10 ** 9)) > LIMIT, '%s: c* + 1e-9 still admissible' % label)
    require(c_pub <= c5 and c5 - c_pub < F(1, 10 ** 6), 'C_STAR_PUB rounding')
    log('five-type c* tight; C_STAR_PUB %s (old three-type %s)' % (c_pub, c_pub_old))

    brute_rep = {}
    for label in ('five_fd0', 'five_fdrec', 'three_fdrec'):
        b, d, five, cands = envs[label]
        checked, argmin_wit = 0, None
        for _c, n in cands[:26]:
            r = ROOM - FE_WU * n
            if r > BRUTE_R_MAX:
                continue
            v, wit = brute(r, d, five)
            require(v == int(b[r]), '%s: knapsack %d != enumeration %d at n=%d' % (label, int(b[r]), v, n))
            checked += 1
            if n == cands[0][1]:
                argmin_wit = dict(wit, fe1=n, weight_WU=OVH + FE_WU * n + FD_WU * wit['fd1'] + FAL_WU * wit['falcon']
                                  + ML_WU * wit['ml_dsa_44'] + SLH_WU * wit['slh_128s'])
        require(argmin_wit is not None, '%s: argmin n not enumerated' % label)
        require(argmin_wit['weight_WU'] <= BLOCK, '%s: witness over block weight' % label)
        brute_rep[label] = {'tight_n_enumerated': checked, 'argmin_block': argmin_wit}
    log('enumeration agrees: %s' % {k: v['tight_n_enumerated'] for k, v in brute_rep.items()})

    b5 = envs['five_fdrec'][0]
    defect = c_pub_old > c5
    w_old = worst(b5, c_pub_old)
    if defect:
        require(w_old > LIMIT, 'old cutoff above c* yet admissible')

    require(RT1651.exists(), 'Red-Team Turn 1651 audit missing')
    h = sha(RT1651)
    rt = load('rt1651_joint', RT1651)
    w_new_rt, wit_new_rt = rt.exact_max(c5, REC_FD)
    w_old_rt, wit_old_rt = rt.exact_max(c_pub_old, REC_FD)
    require(sha(RT1651) == h, 'Red-Team source changed during use')
    require(w_new_rt == LIMIT, 'Red-Team exact_max at new c* is %s, not %s' % (w_new_rt, LIMIT))
    require(w_old_rt == w_old, 'Red-Team exact_max %s disagrees with knapsack %s at old cutoff' % (w_old_rt, w_old))
    if defect:
        require(w_old_rt > LIMIT, 'Red-Team finds old cutoff admissible')
    log('Red-Team exact_max: new %s, old %.9fx' % (w_new_rt, float(w_old_rt / FAL_H)))

    x86 = rejudge_x86(c_pub, b5)
    log('x86 re-judge: %s' % x86.get('verdict'))
    runtime = time.monotonic() - T0
    require(runtime < 170, 'runtime budget exceeded (%.1f s)' % runtime)

    report = {
        'spec': 'SIT-BIP-0304 R6.3: gate (d) cutoff over five check types; no rule or constant change',
        'status': 'PASS',
        'responds_to': 'Architect Turn 1666 (file never written); Release Editor Turns 1640/1657; Red-Team Turn 1651',
        'constants': {'room_WU': ROOM, 'C_FE': FE_WU, 'FD1_WU': FD_WU, 'falcon_WU': FAL_WU, 'ml_dsa_44_WU': ML_WU,
                      'slh_128s_WU': SLH_WU, 'honest_counts': [FAL_H, ML_H, SLH_H], 'R_FD1': str(REC_FD),
                      'limit_falcon_units': str(LIMIT), 'scale_D': D, 'max_fe1_checks': N_MAX},
        'c_star_by_model': res,
        'published': {'C_STAR_PUB_R6_3': str(c_pub), 'C_STAR_PUB_R6_2_three_type': str(c_pub_old),
                      'r6_2_defect_confirmed': defect,
                      'gap_1e-6_units': int((c_pub_old - c_pub) * 10 ** 6),
                      'L1': 'r_FE(685) + mu_ins <= C_STAR_PUB_R6_3', 'L2': 'rho_ref <= C_STAR_PUB_R6_3',
                      'L3': 'unchanged from R6.2'},
        'old_cutoff_worst_block_vs_honest': round(float(w_old / FAL_H), 9),
        'enumeration': brute_rep,
        'redteam_1651': {'sha256': h, 'exact_max_new': str(w_new_rt), 'exact_max_old': str(w_old_rt),
                         'witness_new': wit_new_rt, 'witness_old': wit_old_rt},
        'x86_row': x86,
        'gate_d_ARM64': 'PENDING (bounty T-0304B; testers run --check)',
        'runtime_s': round(runtime, 2),
        'scope': ('Modeled verify work at archived R6.5 honest counts and 1,018 WU fixed overhead. x86 inputs are '
                  'the archived single-host ratios R6.2 used. No timing was rerun. ARM64 is unmeasured.'),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS: R6.3 five-type c* = %s (%.9f), C_STAR_PUB %s vs R6.2 %s (defect %s, old worst %.9fx); '
          'Red-Team exact_max agrees; x86 %s; %.1f s' % (c5, float(c5), c_pub, c_pub_old, defect,
                                                       float(w_old / FAL_H), x86.get('verdict'), runtime))


if __name__ == '__main__':
    main()
