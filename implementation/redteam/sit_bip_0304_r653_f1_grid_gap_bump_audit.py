#!/usr/bin/env python3
'''Red-Team 0304-R653-F1: R6.5.3's bracket bound for FE-1 grid gaps rests on an unchecked monotonicity assumption.

SIT-BIP-0304 R6.5.3 (Turn 1918, Architect) requires each gate-(d) trial to report the FE-1 work profile r_FE(L)
at every byte on [685, 874] and on any grid of lengths up to ENC_MAX_OP = 3585. Gaps in the grid are covered by a
bracket bound: for L between grid points g_i < L < g_{i+1}, r_FE(L) <= r_FE(g_{i+1}). The gate derives alpha from
that profile. Turn 1918's script did not land (VERIFY_FAILED_REVERTED, file not found), so this audit rebuilds the
decision from the published constants. It does not import the missing file.

Worst block (R6.5.2 Part A geometry): ROOM = 3,998,982 WU holds 2,513 disclosures at C_FE = 1,591 WU with 799 WU
spare. No stock item fits in 799 WU, so one operand can grow to 685 + 799 = 1,484 B.
For a row at both limits (r + mu = C_STAR_BAND_PUB = 550467/500000, alpha = ALPHA_PUB = 3459/5000000):
    1.2 * 2306 - 2513 * 550467/500000 - 799 * 3459/5000000 = 549/5000000 Falcon verifies.

Audit:
  A  exact headroom and constant cross-checks against R6.4 / R6.5.2 / Red-Team R652-F1;
  B  for each grid family, the attack profile. Grid values lie on a line of slope s = ALPHA_PUB / rho, the largest
     slope the bracket admits, where rho = max over gaps (g_{i+1} - 685)/(g_i + 1 - 685). One bump d sits at the
     largest unmeasured length L* <= 1,484. The gate ADOPTs because alpha_gate = ALPHA_PUB and r + mu = STAR.
     The block overruns 1.2x iff d > d_crit = max(H, s (g_next - L*)), with H = LIM - 2513 STAR - s (L* - 685).
     The second term is the non-monotone requirement. A per-byte sweep leaves no L* and closes the attack;
  C  Z3: (i) bracket + monotone -> overrun unsat; (ii) bracket without monotone -> sat; (iii) L* measured -> unsat;
  D  scale: same-run Falcon-padded-512 verify time converts d_crit to ns. A C99 timing of malloc + memcpy + free
     for a 1,484-byte operand gives the size of one realistic residue-dependent slow path (misaligned large
     operand copied to an aligned heap buffer while aligned grid lengths decode in place). D is informational.

Finding 0304-R653-F1. Sampling cannot detect a dip in decoder work between grid lengths. Demand R6.5.3-g:
the profile must cover every byte on [685, ENC_MAX_OP] (2,901 lengths); drop the bracket option. FE-1 is not in
v0.9; this blocks FE-1 adoption only.
'''
import ctypes
import hashlib
import importlib.util
import json
import statistics
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as F
from pathlib import Path

import z3

T0 = time.monotonic()
ROOT = Path(__file__).resolve().parents[2]
DR = ROOT / 'specs' / 'drafts'
R64P = DR / 'sit_bip_0304_r6_4_gate_d_closure.py'
R652P = DR / 'sit_bip_0304_r6_5_2_above_band_filler_ceiling.py'
R653P = DR / 'sit_bip_0304_r6_5_3_full_range_alpha_profile.py'
F1P = ROOT / 'implementation' / 'redteam' / 'sit_bip_0304_r652_f1_filler_domain_and_independent_band_audit.py'

C_FE, W_FIXED = 1591, 906
BAND_TOP, PB_TOP, ENC_MAX_OP = 685, 874, 3585
ROOM = 3998982
STAR = F(550467, 500000)
ALPHA = F(3459, 5000000)
FAL_H = 2306
LIM = F(6, 5) * FAL_H
N_W = ROOM // C_FE
X_W = ROOM - N_W * C_FE
L_MAX_W = C_FE - W_FIXED + X_W


def log(m):
    print('[rt-r653 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


def require(c, m):
    if not c:
        print('FAIL: ' + m)
        sys.exit(1)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def zq(x):
    x = F(x)
    return z3.RealVal('%d/%d' % (x.numerator, x.denominator))


def cross_check():
    out = {}
    require(F1P.exists() and 'F(550467, 500000)' in F1P.read_text(), 'C_STAR_BAND_PUB not found in R652-F1 audit')
    t652 = R652P.read_text()
    require('C_FE = 1591' in t652 and 'W_FIXED = 906' in t652, 'R6.5.2 charges moved')
    out['r6_5_2_sha256'] = sha(R652P)
    out['r652_f1_sha256'] = sha(F1P)
    try:
        spec = importlib.util.spec_from_file_location('r64_rt653', str(R64P))
        M = importlib.util.module_from_spec(spec)
        sys.modules['r64_rt653'] = M
        spec.loader.exec_module(M)
        loaded = True
    except Exception as ex:
        loaded = False
        out['r6_4_load_error'] = repr(ex)[:200]
    if loaded:
        require(M.ROOM == ROOM and M.ALPHA_PUB == ALPHA and M.FAL_H == FAL_H and M.FAL_WU == 1446,
                'R6.4 constants differ: ROOM %s ALPHA %s FAL_H %s' % (M.ROOM, M.ALPHA_PUB, M.FAL_H))
        out['r6_4_constants'] = 'match'
        out['r6_4_sha256'] = sha(R64P)
    out['r6_5_3_file_present'] = R653P.exists()
    if R653P.exists():
        out['r6_5_3_sha256'] = sha(R653P)
    return out


def g_stride(P, k):
    pts = list(range(BAND_TOP, min(P, ENC_MAX_OP) + 1))
    g = P + k
    while g < ENC_MAX_OP:
        pts.append(g)
        g += k
    if pts[-1] != ENC_MAX_OP:
        pts.append(ENC_MAX_OP)
    return sorted(set(pts))


def g_aligned(P, k):
    pts = list(range(BAND_TOP, P + 1))
    g = (P // k + 1) * k
    while g < ENC_MAX_OP:
        pts.append(g)
        g += k
    pts.append(ENC_MAX_OP)
    return sorted(set(pts))


def analyze(pts):
    S = set(pts)
    rho = F(1)
    for a, b in zip(pts, pts[1:]):
        if b - a >= 2:
            rho = max(rho, F(b - BAND_TOP, a + 1 - BAND_TOP))
    off = [L for L in range(BAND_TOP + 1, L_MAX_W + 1) if L not in S]
    res = {'measured_lengths': len(pts), 'rho': str(rho), 'rho_float': float(rho)}
    if not off:
        res.update({'closed': True, 'd_crit': None})
        return res
    Ls = max(off)
    gn = min(p for p in pts if p > Ls)
    gp = max(p for p in pts if p < Ls)
    s = ALPHA / rho
    e = Ls - BAND_TOP
    require((N_W - 1) * C_FE + W_FIXED + Ls <= ROOM, 'witness weight exceeds ROOM')
    H = LIM - N_W * STAR - s * e
    nm = s * (gn - Ls)
    dcrit = max(H, nm)
    require(H > 0, 'no headroom: row itself overruns')
    alpha_gate = s * rho
    require(alpha_gate == ALPHA, 'gate alpha != ALPHA_PUB')
    require(s * (gn - BAND_TOP) <= ALPHA * (gp + 1 - BAND_TOP), 'bracket chord at the L* gap exceeds ALPHA_PUB')
    mono_work = N_W * STAR + s * (gn - BAND_TOP)
    require(mono_work <= LIM, 'monotone profile already overruns: bracket unsound even with monotone work')
    d = dcrit + F(1, 10 ** 9)
    work = N_W * STAR + s * e + d
    require(work > LIM and s * e + d > s * (gn - BAND_TOP), 'bump at d_crit+1e-9 does not overrun')
    res.update({'closed': False, 'L_star': Ls, 'g_prev': gp, 'g_next': gn, 'slope_s': str(s),
                'slope_over_alpha_pub': float(s / ALPHA), 'H_overrun': float(H), 'nonmonotone_term': float(nm),
                'd_crit_falcon_units': float(dcrit), 'd_crit_exact': str(dcrit),
                'ratio_at_d_crit_plus': float(work / LIM * F(6, 5)),
                'true_chord_over_alpha_pub_at_d_crit': float((s + dcrit / e) / ALPHA)})
    return res, (gp, gn, Ls)


def z3_lemmas(gp, gn, Ls):
    e = Ls - BAND_TOP
    pn, ps = z3.Reals('pn ps')
    base = [pn >= 0, ps >= 0, pn <= zq(ALPHA) * (gp + 1 - BAND_TOP), zq(N_W * STAR) + ps > zq(LIM)]
    out = {}
    s1 = z3.Solver()
    s1.add(*base)
    s1.add(ps <= pn)
    out['bracket_plus_monotone_overrun'] = str(s1.check())
    s2 = z3.Solver()
    s2.add(*base)
    r2 = s2.check()
    out['bracket_without_monotone_overrun'] = str(r2)
    if r2 == z3.sat:
        m = s2.model()
        v = m.eval(ps, model_completion=True)
        out['witness_ps_minus_r685'] = str(v)
    s3 = z3.Solver()
    s3.add(*base)
    s3.add(ps <= zq(ALPHA) * e)
    out['L_star_measured_overrun'] = str(s3.check())
    return out


def falcon_verify_ns():
    try:
        import oqs
        sg = oqs.Signature('Falcon-padded-512')
        pk = sg.generate_keypair()
        msg = bytes(range(32))
        sig = sg.sign(msg)
        v = oqs.Signature('Falcon-padded-512')
        require(v.verify(msg, sig, pk), 'Falcon fixture does not verify')
        require(not v.verify(bytes([1]) + msg[1:], sig, pk), 'Falcon accepted an altered digest')
        for _ in range(50):
            v.verify(msg, sig, pk)
        ts = []
        for _ in range(400):
            t = time.perf_counter_ns()
            v.verify(msg, sig, pk)
            ts.append(time.perf_counter_ns() - t)
        return float(statistics.median(ts))
    except SystemExit:
        raise
    except Exception as ex:
        log('falcon timing unavailable: %r' % ex)
        return None


C_SRC = r'''
#define _POSIX_C_SOURCE 199309L
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
static volatile uint64_t sink;
static double now_ns(void){ struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (double)t.tv_sec * 1e9 + (double)t.tv_nsec; }
double heap_copy_ns(const uint8_t *src, int L, int reps){
  double t0 = now_ns();
  for (int i = 0; i < reps; i++){
    uint8_t *h = (uint8_t *)malloc((size_t)L + 64);
    if (!h) return -1.0;
    memcpy(h, src, (size_t)L);
    __asm__ volatile("" : : "r"(h) : "memory");
    sink += h[i % L];
    free(h);
  }
  return (now_ns() - t0) / reps;
}
double empty_ns(const uint8_t *src, int L, int reps){
  double t0 = now_ns();
  for (int i = 0; i < reps; i++){ __asm__ volatile("" : : "r"(src) : "memory"); sink += src[i % L]; }
  return (now_ns() - t0) / reps;
}
'''


def heap_copy_bump_ns(L):
    try:
        d = Path(tempfile.mkdtemp())
        src = d / 'bump.c'
        so = d / 'bump.so'
        src.write_text(C_SRC)
        subprocess.run(['gcc', '-std=c99', '-O2', '-shared', '-fPIC', str(src), '-o', str(so)],
                       check=True, capture_output=True, timeout=60)
        lib = ctypes.CDLL(str(so))
        for fn in (lib.heap_copy_ns, lib.empty_ns):
            fn.restype = ctypes.c_double
            fn.argtypes = [ctypes.c_char_p, ctypes.c_int, ctypes.c_int]
        buf = bytes((i * 131 + 7) & 0xFF for i in range(L))
        lib.heap_copy_ns(buf, L, 2000)
        hc = [lib.heap_copy_ns(buf, L, 20000) for _ in range(9)]
        em = [lib.empty_ns(buf, L, 20000) for _ in range(9)]
        return float(statistics.median(hc) - statistics.median(em)), [round(x, 2) for x in hc]
    except Exception as ex:
        log('C heap-copy timing unavailable: %r' % ex)
        return None, None


def main():
    report = {'audit': 'Red-Team 0304-R653-F1: grid-gap bumps under R6.5.3 bracket bound', 'source_sha256': sha(__file__)}
    # A
    require((N_W, X_W, L_MAX_W) == (2513, 799, 1484), 'witness geometry moved: %s' % ((N_W, X_W, L_MAX_W),))
    report['constants'] = cross_check()
    H0 = LIM - N_W * STAR - X_W * ALPHA
    require(H0 == F(549, 5000000), 'headroom moved: %s' % H0)
    require(N_W * STAR <= LIM, 'row overruns without extension')
    log('A: headroom at r+mu=STAR, alpha=ALPHA_PUB, 2513 FE + 799 B = %s Falcon units; R6.5.3 file present: %s'
        % (H0, report['constants']['r6_5_3_file_present']))
    report['partA'] = {'n_fe': N_W, 'slack_wu': X_W, 'max_operand_bytes': L_MAX_W,
                       'headroom_exact': str(H0), 'headroom_falcon_units': float(H0)}

    # B
    cases = [('per_byte_full_range', g_stride(ENC_MAX_OP, 1))]
    for k in (2, 4, 8, 16, 32, 64):
        cases.append(('per_byte_to_874_then_stride_%d' % k, g_stride(PB_TOP, k)))
    cases.append(('per_byte_to_874_then_multiples_of_64', g_aligned(PB_TOP, 64)))
    for k in (2, 3, 8, 64):
        cases.append(('per_byte_to_1400_then_stride_%d' % k, g_stride(1400, k)))
    partB = {}
    zgeom = None
    for name, pts in cases:
        r = analyze(pts)
        if isinstance(r, tuple):
            r, geom = r
            if name == 'per_byte_to_874_then_stride_2':
                zgeom = geom
            require(F(r['d_crit_exact']) >= H0, '%s: d_crit below boundary headroom' % name)
        partB[name] = r
    require(partB['per_byte_full_range']['closed'], 'per-byte full range left an unmeasured length')
    open_cases = [k for k, v in partB.items() if not v['closed']]
    require(len(open_cases) == len(cases) - 1, 'a gapped grid reported closed')
    log('B: per-byte closed; d_crit (Falcon units): %s' % {k: round(v['d_crit_falcon_units'], 6) for k, v in partB.items() if not v['closed']})
    report['partB_grids'] = partB

    # C
    require(zgeom is not None, 'z3 geometry missing')
    zl = z3_lemmas(*zgeom)
    require(zl['bracket_plus_monotone_overrun'] == 'unsat', 'monotone lemma not unsat: %s' % zl)
    require(zl['bracket_without_monotone_overrun'] == 'sat', 'non-monotone lemma not sat: %s' % zl)
    require(zl['L_star_measured_overrun'] == 'unsat', 'per-byte lemma not unsat: %s' % zl)
    zl['geometry'] = {'g_prev': zgeom[0], 'g_next': zgeom[1], 'L_star': zgeom[2]}
    zl['z3_version'] = z3.get_version_string()
    log('C: z3 monotone %s | no-monotone %s | L* measured %s' % (zl['bracket_plus_monotone_overrun'],
        zl['bracket_without_monotone_overrun'], zl['L_star_measured_overrun']))
    report['partC_z3'] = zl

    # D (informational)
    tf = falcon_verify_ns()
    hb, hraw = heap_copy_bump_ns(L_MAX_W)
    partD = {'falcon_verify_median_ns_python_call': tf, 'heap_copy_1484B_ns': hb, 'heap_copy_runs_ns': hraw,
             'note': 'Falcon time includes Python-binding overhead, which inflates ns conversions and so understates exposure.'}
    breakable = []
    if tf:
        partD['headroom_ns'] = float(H0) * tf
        partD['d_crit_ns'] = {k: v['d_crit_falcon_units'] * tf for k, v in partB.items() if not v['closed']}
        if hb is not None and hb > 0:
            breakable = sorted(k for k, ns in partD['d_crit_ns'].items() if ns < hb)
        n_len = ENC_MAX_OP - BAND_TOP + 1
        mean_fu = float(F(11, 10) + ALPHA * (n_len - 1) / 2)
        partD['per_byte_sweep_cost'] = {'lengths': n_len, 'trials': 8, 'reps_per_length': 1000,
                                        'est_seconds': n_len * 8 * 1000 * mean_fu * tf / 1e9}
    partD['grids_breakable_by_one_heap_copy'] = breakable
    log('D: falcon %s ns | heap copy %s ns | breakable grids %s' % (tf, hb, breakable))
    report['partD_scale'] = partD

    findings = ['0304-R653-F1: the bracket bound is sound only if FE-1 work never dips between grid lengths. Sampling cannot check that. At both limits the margin is 549/5,000,000 Falcon verifies.']
    if not report['constants']['r6_5_3_file_present']:
        findings.append('0304-R653-F2: specs/drafts/sit_bip_0304_r6_5_3_full_range_alpha_profile.py is absent (Turn 1918 VERIFY_FAILED_REVERTED). R6.5.3 has no executable gate in the repository.')
    runtime = time.monotonic() - T0
    require(runtime < 170, 'runtime %.1f s' % runtime)
    report.update({
        'findings': findings,
        'demand': 'R6.5.3-g: the gate-(d) profile must measure every byte on [685, ENC_MAX_OP] (2,901 lengths) across >= 8 trials. Remove the bracket option. Missing lengths give RESUBMIT.',
        'release_blocking': False,
        'scope': 'Exact rational model of R6.5.2 Part A witness geometry with R6.5.3 bracket rule as described in Turn 1918 (code absent). Linear grid values at the largest slope the bracket admits. One bump per block (n = 2513); multi-bump blocks with fewer disclosures not searched, so d_crit is an upper bound on the bump size needed. Part D is a single-host illustration, not a gate measurement. FE-1 is not in v0.9.',
        'status': 'PASS', 'runtime_s': round(runtime, 2)})
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    dmin = min(v['d_crit_falcon_units'] for v in partB.values() if not v['closed'])
    print('PASS: 0304-R653-F1 | headroom %s FU | per-byte closed | min d_crit %.6f FU over %d gapped grids | z3 %s/%s/%s | R6.5.3 file %s | %.1f s'
          % (H0, dmin, len(open_cases), zl['bracket_plus_monotone_overrun'], zl['bracket_without_monotone_overrun'],
             zl['L_star_measured_overrun'], 'present' if report['constants']['r6_5_3_file_present'] else 'ABSENT', runtime))


if __name__ == '__main__':
    main()
