#!/usr/bin/env python3
'''SIT-BIP-0304 R6.5.6: FE-1 mixed-block bound at the full 4,000,000 WU and freeze of the x86 FE-1 charge.

0 new consensus bytes. C_FE = 1,602 WU and K_FE = 3 (R6.5.5) are unchanged.

Normative text:
  R6.5.6-a Mixed budget. For any block of at most 4,000,000 WU containing n >= 0 FE-1 disclosures, B extension
           bytes (3 WU each) and stock checks at the W3.3 charges (ML-DSA-44 3,256 / Falcon 1,446 / SLH-DSA 7,859 WU),
           work in Falcon-verify units (FU) is n*(C_STAR_BAND_PUB + u) + ALPHA_G*B + sum n_k * 2306/H_k
           with H = 1024 / 2306 / 496. The FE-1 uplift budget is U_mix(C) = C * LIM / 4,000,000 - C_STAR_BAND_PUB.
  R6.5.6-b Lemma. LIM / 4,000,000 = 3459/5,000,000 = ALPHA_G / 3 exactly, and every W3.3 stock class earns
           strictly less work per WU. If u <= U_mix(C), every class earns at most LIM/4M per WU, so work <= LIM.
           The bound needs no framing deduction, so it replaces R6.5.5's 3,998,982 WU room.
  R6.5.6-c Gate. R6.5.5-c/d are re-evaluated with U_mix in place of U_max: C_FE is the smallest C with
           U_mix(C) >= 2 x Turn 1954's uplift, archived medians must lie within U_mix/2, and every archived
           pass must lie within U_mix.
  R6.5.6-d Freeze (Directive 9). This is the sixth consecutive R6.5 turn (1924, 1929, 1937, 1954, 1958, this).
           The x86 FE-1 charge is frozen. Only ARM64 T-304A paired trials or a measured uplift above
           U_mix/2 may reopen it.

Scope: metered PQ checks and FE-1 length-dependent work only. Legacy quadratic sighash and SR-1H lie outside
the meter. This script measures no timings; it re-gates the archived Turn 1954 and Turn 1958 measurements.
'''
import hashlib
import json
import random
import re
import sys
import time
from fractions import Fraction as F
from pathlib import Path

import z3

T0 = time.monotonic()
ROOT = Path(__file__).resolve().parents[2]
DR = ROOT / 'specs' / 'drafts'
R654P = DR / 'sit_bip_0304_r6_5_4_per_byte_surcharge_envelope.py'
R655P = DR / 'sit_bip_0304_r6_5_5_band_top_content_reprice.py'
W34P = DR / 'sit_bip_0001_w3_4_t005_report_admission.py'

BLOCK = 4_000_000
ROOM = 3_998_982
C_FE, C_PREV, K_FE, L0, ENC = 1602, 1601, 3, 685, 3585
EXT_CAP = ENC - L0
FAL_H = 2306
ALPHA_PUB = F(3459, 5000000)
ALPHA_G = K_FE * ALPHA_PUB
STAR = F(550467, 500000)
LIM = F(6, 5) * FAL_H
ANCHOR = F('34273.4')
U1954 = F('123.38') / ANCHOR
HEAD = 2
STOCK = {'ML-DSA-44': (3256, 1024), 'Falcon-padded-512': (1446, 2306), 'SLH-DSA-128s': (7859, 496)}
R655_UMAX_REPORTED = 0.007611752403846154
ARCHIVE = {
    'turn_1954': {'uplift_median_ns': F('123.38'), 'alpha_env': F('0.000980')},
    'turn_1958': {'uplift_median_ns': F('108.65234375'), 'uplift_max_pass_ns': F('112.08'),
                  'alpha_env': F('0.0003154373686623186')},
}


def log(m):
    print('[r6.5.6 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


def require(c, m):
    if not c:
        print('FAIL: ' + m)
        sys.exit(1)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def zq(x):
    x = F(x)
    return z3.RealVal('%d/%d' % (x.numerator, x.denominator))


def ceil_frac(x):
    return -((-x.numerator) // x.denominator)


def ns(u):
    return float(u * ANCHOR)


def pins():
    for p in (R654P, R655P, W34P):
        require(p.exists(), 'missing %s' % p)
    t4, t5, tw = R654P.read_text(), R655P.read_text(), W34P.read_text()
    need = [
        (t4, r'C_FE,\s*ROOM,\s*FAL_H\s*=\s*1591,\s*3998982,\s*2306'),
        (t4, r'ALPHA_PUB\s*=\s*F\(3459,\s*5000000\)'),
        (t4, r'STAR\s*=\s*F\(550467,\s*500000\)'),
        (t4, r'LIM\s*=\s*F\(6,\s*5\)\s*\*\s*FAL_H'),
        (t4, r'K_FE\s*=\s*3\b'),
        (t5, r'C_FE_OLD,\s*C_FE_NEW,\s*HEAD\s*=\s*1591,\s*1602,\s*2'),
        (t5, r"U1954_NS\s*=\s*F\('123\.38'\)"),
        (t5, r'ENC\s*=\s*3585'),
        (tw, r'HONEST\s*=\s*\{ML:\s*1024,\s*FAL:\s*2306,\s*SLH:\s*496\}'),
        (tw, r'W33\s*=\s*\{ML:\s*3256,\s*FAL:\s*1446,\s*SLH:\s*7859\}'),
    ]
    for text, pat in need:
        require(re.search(pat, text) is not None, 'pinned constant missing: ' + pat)
    return {p.name: sha(p) for p in (R654P, R655P, W34P)}


def u_mix(C):
    return C * ALPHA_PUB - STAR


def u_max_room(C):
    best = None
    for n in range(1, ROOM // C + 1):
        b = min((ROOM - n * C) // 3, n * EXT_CAP)
        v = (LIM - ALPHA_G * b) / n - STAR
        if best is None or v < best:
            best = v
    return best


def work(n, B, a, f, s, u):
    return (n * (STAR + u) + ALPHA_G * B + a * F(FAL_H, 1024) + f + s * F(FAL_H, 496))


def weight(n, B, a, f, s, C):
    return C * n + 3 * B + 3256 * a + 1446 * f + 7859 * s


def part_a():
    r_star = LIM / BLOCK
    require(r_star == ALPHA_PUB, 'LIM/4M %s != ALPHA_PUB' % r_star)
    require(ALPHA_G / K_FE == r_star, 'extension-byte rate differs from LIM/4M')
    stock_rate = {k: F(FAL_H, h) / c for k, (c, h) in STOCK.items()}
    for k, v in stock_rate.items():
        require(v < r_star, '%s rate %s not below LIM/4M' % (k, v))
    density = {k: float(v * BLOCK / FAL_H) for k, v in stock_rate.items()}
    um, up = u_mix(C_FE), u_mix(C_PREV)
    need = HEAD * U1954
    cmin = ceil_frac((STAR + need) / ALPHA_PUB)
    require(cmin == C_FE, 'smallest C under mixed bound is %d, not %d' % (cmin, C_FE))
    require(up < need <= um, 'minimality at 1601/1602')
    ur = u_max_room(C_FE)
    require(abs(float(ur) - R655_UMAX_REPORTED) < 1e-15, 'R6.5.5 U_max replay %r' % float(ur))
    require(ur > um, 'room budget should exceed the mixed budget')
    return {
        'r_star_fu_per_wu': str(r_star),
        'stock_rate_fu_per_wu': {k: str(v) for k, v in stock_rate.items()},
        'stock_density_ref_blocks_per_4M': density,
        'u_mix_1602_exact': str(um), 'u_mix_1602_fu': float(um), 'u_mix_1602_ns': ns(um),
        'u_mix_1601_fu': float(up), 'u_mix_1601_ns': ns(up),
        'needed_2x_t1954_fu': float(need), 'needed_2x_t1954_ns': ns(need),
        'smallest_C_mixed_2x': cmin, 'headroom_over_t1954': float(um / U1954),
        'r655_room_umax_fu': float(ur), 'r655_room_umax_ns': ns(ur),
        'withdrawn_room_dependent_ns': ns(ur) - ns(um),
    }


def py_witness(C, u, W):
    top = W // C
    best = None
    for n in range(top, max(0, top - 40) - 1, -1):
        for s in range(3):
            for f in range(5):
                for a in range(3):
                    R = W - C * n - 7859 * s - 1446 * f - 3256 * a
                    if R < 0:
                        continue
                    B = min(R // 3, n * EXT_CAP)
                    w = work(n, B, a, f, s, u)
                    if best is None or w > best[0]:
                        best = (w, (n, B, a, f, s))
    w, mix = best
    require(weight(*mix, C) <= W, 'witness overweight')
    return {'mix_n_B_ml_fal_slh': list(mix), 'work_minus_lim_fu': float(w - LIM), 'exceeds': w > LIM}


def z3_exceeds(C, u, W, integer=True, min_fe=0, max_fe=None):
    mk = z3.Ints if integer else z3.Reals
    n, B, a, f, s = mk('n B a f s')
    R = z3.ToReal if integer else (lambda x: x)
    sv = z3.Solver()
    sv.set(timeout=60000)
    sv.add(n >= min_fe, B >= 0, a >= 0, f >= 0, s >= 0, B <= EXT_CAP * n,
           C * n + 3 * B + 3256 * a + 1446 * f + 7859 * s <= W)
    if max_fe is not None:
        sv.add(n <= max_fe)
    w = (zq(STAR + u) * R(n) + zq(ALPHA_G) * R(B) + zq(F(FAL_H, 1024)) * R(a) + R(f)
         + zq(F(FAL_H, 496)) * R(s))
    sv.add(w > zq(LIM))
    res = sv.check()
    wit = None
    if res == z3.sat and integer:
        m = sv.model()
        vals = [m.eval(v, model_completion=True).as_long() for v in (n, B, a, f, s)]
        require(weight(*vals, C) <= W and work(*vals, u) > LIM, 'z3 witness fails exact recheck')
        wit = vals
    return str(res), wit


def part_b(a):
    um = F(a['u_mix_1602_exact'])
    need = HEAD * U1954
    ur = u_max_room(C_FE)
    plan = [
        ('mix4M_C1602_at_u_mix', C_FE, um, BLOCK, True, 0, None, 'unsat'),
        ('mix4M_C1602_at_2x_t1954', C_FE, need, BLOCK, True, 0, None, 'unsat'),
        ('mix4M_C1601_at_2x_t1954', C_PREV, need, BLOCK, True, 0, None, 'sat'),
        ('mix4M_C1602_at_u_mix_plus_1e-6', C_FE, um + F(1, 10 ** 6), BLOCK, True, 0, None, 'sat'),
        ('relax4M_C1602_at_u_mix_plus_1e-9_n_ge_1', C_FE, um + F(1, 10 ** 9), BLOCK, False, 1, None, 'sat'),
        ('mix4M_C1602_at_r655_room_umax', C_FE, ur, BLOCK, True, 0, None, 'sat'),
        ('stock_only_4M', C_FE, F(0), BLOCK, True, 0, 0, 'unsat'),
    ]
    z, wits, py = {}, {}, {}
    for label, C, u, W, integer, lo, hi, want in plan:
        res, wit = z3_exceeds(C, u, W, integer, lo, hi)
        if want == 'sat' and integer:
            pw = py_witness(C, u, W)
            py[label] = pw
            if res != 'sat':
                require(pw['exceeds'], '%s: z3 %s and no python witness' % (label, res))
                res = 'sat(python_witness)'
        else:
            require(res == want, '%s: z3 %s, want %s' % (label, res, want))
        require(res.startswith(want), '%s: %s, want %s' % (label, res, want))
        z[label] = res
        if wit:
            wits[label] = wit
    info, _ = z3_exceeds(C_FE, ur, ROOM, True, 0, None)
    tight = py_witness(C_FE, um, BLOCK)
    require(not tight['exceeds'], 'exact neighbourhood exceeds LIM at U_mix')
    return {'z3': z, 'z3_witnesses_n_B_ml_fal_slh': wits, 'python_witnesses': py,
            'informative_room_C1602_at_r655_umax_with_stock': info,
            'u_mix_best_neighbourhood_minus_lim_fu': tight['work_minus_lim_fu'],
            'z3_version': z3.get_version_string()}


def part_c(a, samples=50000):
    um = F(a['u_mix_1602_exact'])
    rng = random.Random(0x6560)
    worst = None
    for _ in range(samples):
        n = rng.randint(0, BLOCK // C_FE)
        rem = BLOCK - C_FE * n
        s = rng.randint(0, rem // 7859)
        rem -= 7859 * s
        f = rng.randint(0, rem // 1446)
        rem -= 1446 * f
        a_ = rng.randint(0, rem // 3256)
        rem -= 3256 * a_
        B = min(rem // 3, n * EXT_CAP)
        w = work(n, B, a_, f, s, um)
        d = w - LIM
        if worst is None or d > worst:
            worst = d
    require(worst <= 0, 'random mix exceeds LIM by %s' % worst)
    return {'samples': samples, 'max_work_minus_lim_fu': float(worst)}


def part_d(a):
    um = F(a['u_mix_1602_exact'])
    half = um / HEAD
    rows, ok = {}, True
    for turn, rec in ARCHIVE.items():
        g1 = rec['alpha_env'] <= ALPHA_G
        med = rec['uplift_median_ns'] / ANCHOR
        g2a = med <= half
        g2b = True
        if 'uplift_max_pass_ns' in rec:
            g2b = rec['uplift_max_pass_ns'] / ANCHOR <= um
        rows[turn] = {'alpha_env_ok': bool(g1), 'median_within_half': bool(g2a), 'max_pass_within_budget': bool(g2b),
                      'median_ns': float(rec['uplift_median_ns']), 'half_budget_ns': ns(half),
                      'margin_ns': ns(half) - float(rec['uplift_median_ns'])}
        ok = ok and g1 and g2a and g2b
    verdict = 'FREEZE_ADOPT_X86' if ok else 'REPRICE'
    require(verdict == 'FREEZE_ADOPT_X86', 'archived measurements exceed the mixed budget: %s' % rows)
    return {'rows': rows, 'verdict': verdict,
            'freeze': {'loop_turns': [1924, 1929, 1937, 1954, 1958, 'R6.5.6'], 'directive_9_cap': 6,
                       'frozen': {'C_FE': C_FE, 'K_FE': K_FE, 'charge': 'C_FE + 2*(L-685)',
                                  'mixed_budget_fu': str(um)},
                       'reopen_only_on': ['ARM64 T-304A paired trials',
                                          'a measured band-top uplift median above U_mix/2 = %.2f ns' % ns(half)]}}


def main():
    p = pins()
    a = part_a()
    log('A: U_mix 1602 %.2f ns | 1601 %.2f ns | need %.2f | R6.5.5 room %.2f ns withdrawn' % (
        a['u_mix_1602_ns'], a['u_mix_1601_ns'], a['needed_2x_t1954_ns'], a['r655_room_umax_ns']))
    b = part_b(a)
    log('B: z3 %s | room-info %s' % (b['z3'], b['informative_room_C1602_at_r655_umax_with_stock']))
    c = part_c(a)
    log('C: %d random mixes, max work-LIM %.6f FU' % (c['samples'], c['max_work_minus_lim_fu']))
    d = part_d(a)
    log('D: %s' % d['verdict'])
    runtime = time.monotonic() - T0
    require(runtime < 280, 'runtime %.1f s' % runtime)
    report = {'spec': 'SIT-BIP-0304 R6.5.6: FE-1 mixed-block bound at 4,000,000 WU; x86 charge frozen; 0 consensus bytes',
              'source_sha256': sha(__file__), 'pinned_sources': p,
              'partA_rate_lemma': a, 'partB_z3': b, 'partC_random': c, 'partD_archive_gate': d,
              'scope': 'Metered W3.3 stock checks plus FE-1 length-dependent work; archived x86 timings only (Turns 1954, 1958); ARM64 T-304A, legacy quadratic sighash and SR-1H are outside this bound.',
              'status': 'PASS', 'runtime_s': round(runtime, 2)}
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS: R6.5.6 | U_mix(1602) %.2f ns (%.3fx T1954) | 1601 %.2f ns < %.2f | R6.5.5 room %.2f ns withdrawn | '
          'z3 mixed unsat at U_mix | %s | %.1f s' % (
              a['u_mix_1602_ns'], a['headroom_over_t1954'], a['u_mix_1601_ns'], a['needed_2x_t1954_ns'],
              a['r655_room_umax_ns'], d['verdict'], runtime))


if __name__ == '__main__':
    main()
