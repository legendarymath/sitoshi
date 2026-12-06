#!/usr/bin/env python3
'''SIT-BIP-0304 R6.4: gate (d) closure for Red-Team findings 0304-R63-F2, F3 and F4 (Turn 1675).

No consensus constant or validation rule changes. C_FE stays 1,591 WU. C_STAR_PUB stays 137617/125000 (R6.3).
R6.4 changes only how testers judge a platform row.

Normative text (evidence only, never a validation input):
  R6.4.1 Honest work (F2). On platform P, honest work is the slowest stock reference block:
           H_P = max(2306 t_FAL, 1024 t_ML44, 496 t_SLH128s).
         The 1.2x budget is 1.2 H_P. Lemma: write w_ml = (2306/1024)(1+d1), w_slh = (2306/496)(1+d2) in stock-Falcon
         units and let d = max(0, d1, d2). Any ML/SLH mix within the block room adds at most
         2306 d (m/1024 + s/496) <= 2306 d * room/3333616 < 1.2 * 2306 d units of work over x86, and the budget
         rises by exactly 1.2 * 2306 d. Therefore c*_P >= c*_x86 for every ratio vector, and C_STAR_PUB needs no ML-DSA or
         SLH-DSA timing input.
  R6.4.2 L4 (F3). rho_FD1 <= RHO_FD1_PUB = 1.231660 (FD-1 verify cost in stock-Falcon units). c*(rho) is
         non-increasing in rho. RHO_FD1_PUB is at or below the largest 6-decimal rho with exact c* >= C_STAR_PUB.
         L4 composes with R6.4.1 because the lemma's bound does not depend on rho.
  R6.4.3 Portable check (F4). A row passes gate (d) iff all six hold:
           R5.4(a) r_FE(685) <= R_MAX = 11/10       R5.4(c) rho_ref <= R_MAX
           L1 r_FE(685) + mu_ins <= C_STAR_PUB      L2 rho_ref <= C_STAR_PUB
           L3 alpha <= ALPHA_PUB = 3459/5000000     L4 rho_FD1 <= RHO_FD1_PUB
  R6.4.4 T-0304B/C verdicts produced with the R6.3 three-input --check are void; resubmit with this file's --check.

Usage for testers: --check R685 MU RHO ALPHA RHO_FD1   (exit 0 PASS, 2 FAIL; no Z3, no knapsack)
'''
import hashlib
import importlib.util
import json
import math
import subprocess
import sys
import time
from fractions import Fraction as F
from pathlib import Path

T0 = time.monotonic()
ROOT = Path(__file__).resolve().parents[2]
R63 = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r6_3_five_row_gate_d_limits.py'
RT1671 = ROOT / 'implementation' / 'redteam' / 'sit_bip_0304_r62_f1_three_type_cutoff_five_row_overrun_audit.py'

# Published constants (R6.4.3). Full mode re-derives every one of them.
C_STAR_PUB = F(137617, 125000)
R_MAX = F(11, 10)
ALPHA_PUB = F(3459, 5000000)
RHO_FD1_PUB = F(1231660, 10 ** 6)

BLOCK, OVH = 4000000, 1018
ROOM = BLOCK - OVH
FE_WU, FD_WU = 1591, 1780
FAL_WU, FAL_H = 1446, 2306
ML_WU, ML_H = 3256, 1024
SLH_WU, SLH_H = 6721, 496
REC_FD = F(5041162, 4840145)
W_ML, W_SLH = F(FAL_H, ML_H), F(FAL_H, SLH_H)
TARGET = F(7062907, 6415360)
N_MAX = ROOM // FE_WU


def log(m):
    print('[r6.4 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


def require(c, m):
    if not c:
        print('FAIL: ' + m)
        sys.exit(1)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def load(name, path):
    require(Path(path).exists(), 'missing %s' % path)
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def floor6(x):
    return F((x.numerator * 10 ** 6) // x.denominator, 10 ** 6)


def gate(r, mu, rho, a, rfd):
    ch = {'R5_4a_r_fe_685_le_R_MAX': bool(r <= R_MAX), 'R5_4c_rho_ref_le_R_MAX': bool(rho <= R_MAX),
          'L1_disclosure_plus_insert': bool(r + mu <= C_STAR_PUB), 'L2_reference': bool(rho <= C_STAR_PUB),
          'L3_slope': bool(a <= ALPHA_PUB), 'L4_fd1_ratio': bool(rfd <= RHO_FD1_PUB)}
    return ('PASS' if all(ch.values()) else 'FAIL'), ch


def check_mode(argv):
    if len(argv) != 5:
        print('usage: --check R685 MU RHO ALPHA RHO_FD1')
        sys.exit(1)
    v, ch = gate(*(F(a) for a in argv))
    print(json.dumps({'gate_d_r6_4': v, 'checks': ch, 'C_STAR_PUB': str(C_STAR_PUB), 'R_MAX': str(R_MAX),
                      'ALPHA_PUB': str(ALPHA_PUB), 'RHO_FD1_PUB': str(RHO_FD1_PUB),
                      'note': 'honest work = slowest stock reference block (R6.4.1); no ML/SLH timing input'},
                     sort_keys=True))
    sys.exit(0 if v == 'PASS' else 2)


def cstar_exact(rho, wml, wslh, norm):
    import numpy as np
    vals = [rho, F(1), wml, wslh]
    honest = F(FAL_H) if norm == 'falcon' else max(F(FAL_H), ML_H * wml, SLH_H * wslh)
    limit = F(6, 5) * honest
    D = 1
    for v in vals + [limit]:
        D = math.lcm(D, v.denominator)
    LD = limit * D
    require(LD.denominator == 1, 'limit not integral after scaling')
    LD = int(LD)
    require(LD < 2 ** 60, 'int64 headroom: scaled limit %d too large' % LD)
    best = np.zeros(ROOM + 1, dtype=np.int64)
    for w, v in zip((FD_WU, FAL_WU, ML_WU, SLH_WU), vals):
        vd = v * D
        require(vd.denominator == 1, 'item not integral after scaling')
        work, cost = int(vd), w
        if work == 0:
            continue
        while cost <= ROOM:
            np.maximum(best[cost:], best[:-cost] + work, out=best[cost:])
            cost *= 2
            work *= 2
    require(int(best.max()) < 2 ** 61, 'int64 headroom exceeded in envelope')
    c = min(F(LD - int(best[ROOM - FE_WU * n]), n * D) for n in range(1, N_MAX + 1))
    return c, int(best[ROOM]) <= LD


def run(args, timeout=300):
    return subprocess.run([sys.executable, '-B', *args], cwd=str(ROOT), capture_output=True, text=True,
                          timeout=timeout)


def main():
    argv = sys.argv[1:]
    if argv[:1] == ['--check']:
        check_mode(argv[1:])
        return
    report = {'spec': 'SIT-BIP-0304 R6.4: gate (d) closure of 0304-R63-F2/F3/F4; 0 consensus bytes',
              'source_sha256': sha(__file__)}

    # Part 0: constants match R6.3 and the R6.2 chain
    M = load('r63_consts_for_r64', R63)
    same = (M.ROOM, M.FE_WU, M.FD_WU, M.FAL_WU, M.FAL_H, M.ML_WU, M.ML_H, M.SLH_WU, M.SLH_H, M.REC_FD, M.TARGET) == \
           (ROOM, FE_WU, FD_WU, FAL_WU, FAL_H, ML_WU, ML_H, SLH_WU, SLH_H, REC_FD, TARGET)
    require(same, 'R6.4 model constants differ from R6.3')
    require(floor6(TARGET) == C_STAR_PUB, 'C_STAR_PUB != floor6(7062907/6415360)')
    rt71 = load('rt1671_for_r64', RT1671)
    I = rt71.r62_inputs()
    require(F(I['R_MAX']) == R_MAX, 'R_MAX %s != 11/10' % I['R_MAX'])
    require(F(I['ALPHA_PUB']) == ALPHA_PUB, 'ALPHA_PUB %s != 3459/5000000' % I['ALPHA_PUB'])
    log('constants match R6.3 and R6.2 chain (R_MAX %s, ALPHA_PUB %s)' % (R_MAX, ALPHA_PUB))

    # Part A: F2 lemma (Z3) and exact grid
    import z3
    m, s = z3.Reals('m s')
    sl = z3.Solver()
    sl.add(m >= 0, s >= 0, ML_WU * m + SLH_WU * s <= ROOM, m / ML_H + s / SLH_H >= z3.RealVal('6/5'))
    lin = str(sl.check())
    require(lin == 'unsat', 'linear mix lemma: %s' % lin)
    lp_max = F(ROOM, min(ML_WU * ML_H, SLH_WU * SLH_H))
    require(lp_max < F(6, 5), 'LP vertex bound >= 6/5')
    d1, d2, dm = z3.Reals('d1 d2 dm')
    sn = z3.Solver()
    sn.set('timeout', 30000)
    sn.add(m >= 0, s >= 0, ML_WU * m + SLH_WU * s <= ROOM, dm >= 0, dm >= d1, dm >= d2,
           m * d1 / ML_H + s * d2 / SLH_H > z3.RealVal('6/5') * dm)
    nonlin = str(sn.check())
    require(nonlin != 'sat', 'nonlinear F2 lemma has a counterexample')
    log('F2 lemma: linear %s, full nonlinear %s, LP max %.6f < 1.2' % (lin, nonlin, float(lp_max)))

    grid = [F(-1, 20), F(0), F(1, 1000), F(1, 20), F(1, 4)]
    pts, worst_rec, worst_pub = 0, None, None
    for a in grid:
        for b in grid:
            wml, wslh = W_ML * (1 + a), W_SLH * (1 + b)
            c1, ok1 = cstar_exact(REC_FD, wml, wslh, 'max')
            require(ok1 and c1 >= TARGET, 'max-norm at R_FD1, d=(%s,%s): c* %s < x86 c*' % (a, b, c1))
            if a == 0 and b == 0:
                require(c1 == TARGET, 'x86 point c* %s != 7062907/6415360' % c1)
            c2, ok2 = cstar_exact(RHO_FD1_PUB, wml, wslh, 'max')
            require(ok2 and c2 >= C_STAR_PUB, 'max-norm at RHO_FD1_PUB, d=(%s,%s): c* %s < C_STAR_PUB' % (a, b, c2))
            worst_rec = c1 if worst_rec is None else min(worst_rec, c1)
            worst_pub = c2 if worst_pub is None else min(worst_pub, c2)
            pts += 2
    log('F2 exact grid: %d points, min c* %.9f (R_FD1) / %.9f (RHO_FD1_PUB); 0 violations'
        % (pts, float(worst_rec), float(worst_pub)))
    cf, okf = cstar_exact(REC_FD, W_ML * F(1001, 1000), W_SLH, 'falcon')
    require(cf < C_STAR_PUB, 'Falcon-only normalization unexpectedly safe at ML +0.1%')
    cfs, okfs = cstar_exact(REC_FD, W_ML, W_SLH * F(1001, 1000), 'falcon')
    require(cfs < C_STAR_PUB, 'Falcon-only normalization unexpectedly safe at SLH +0.1%')
    log('contrast: Falcon-only normalization c* %.9f (ML +0.1%%), %.9f (SLH +0.1%%) < C_STAR_PUB'
        % (float(cf), float(cfs)))
    report['F2_honest_work'] = {
        'rule': 'H_P = max(2306 t_FAL, 1024 t_ML44, 496 t_SLH128s)', 'z3_linear': lin, 'z3_nonlinear': nonlin,
        'lp_max_honest_unit_sum': str(lp_max), 'exact_grid_points': pts, 'grid_rel_slowdowns': [str(g) for g in grid],
        'min_c_star_at_R_FD1': str(worst_rec), 'min_c_star_at_RHO_FD1_PUB': str(worst_pub),
        'falcon_only_contrast': {'ml_plus_0.1pct': {'c_star': str(cf), 'no_fe1_ok': okf},
                                 'slh_plus_0.1pct': {'c_star': str(cfs), 'no_fe1_ok': okfs}}}

    # Part B: F3 exact search for the FD-1 ratio limit (stock x86 ML/SLH ratios; R6.4.1 extends it)
    def safe(k):
        c, ok = cstar_exact(F(k, 10 ** 6), W_ML, W_SLH, 'falcon')
        return ok and c >= C_STAR_PUB
    lo, hi = 1231000, 1233000
    require(safe(lo) and not safe(hi), 'F3 bracket wrong')
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if safe(mid):
            lo = mid
        else:
            hi = mid
    k_max = lo
    require(RHO_FD1_PUB * 10 ** 6 <= k_max, 'RHO_FD1_PUB above exact limit %d' % k_max)
    require(safe(int(RHO_FD1_PUB * 10 ** 6)), 'RHO_FD1_PUB not exactly safe')
    require(not safe(k_max + 1), 'k_max + 1 safe')
    require(REC_FD <= RHO_FD1_PUB, 'recorded x86 R_FD1 fails L4')
    head = float(RHO_FD1_PUB / REC_FD - 1)
    log('F3: largest safe 6-decimal rho %.6f; RHO_FD1_PUB %.6f; x86 R_FD1 %.6f (headroom %.3f%%)'
        % (k_max / 1e6, float(RHO_FD1_PUB), float(REC_FD), head * 100))
    report['F3_L4'] = {'largest_safe_rho_6dp': '%.6f' % (k_max / 1e6), 'first_unsafe_rho_6dp': '%.6f' % ((k_max + 1) / 1e6),
                       'RHO_FD1_PUB': str(RHO_FD1_PUB), 'recorded_x86_R_FD1': '%.6f' % float(REC_FD),
                       'x86_headroom': round(head, 6), 'matches_redteam_1675_value': RHO_FD1_PUB == F(1231660, 10 ** 6)}

    # Part C: F4 portable check versus R6.3 and Turn 1671
    r685 = F(I['r685'])
    mu = F(I['mu_fw'])
    rho_ref = F(I['eval_ref'])
    a86 = F(I['alpha'])
    v86, ch86 = gate(r685, mu, rho_ref, a86, REC_FD)
    require(v86 == 'PASS', 'x86 row fails R6.4 gate: %s' % ch86)
    cp = '%.6f' % float(C_STAR_PUB)
    rows = [
        ('x86', [str(r685), str(mu), str(rho_ref), str(a86), str(REC_FD)], 'PASS'),
        ('F4_r_at_cutoff', [cp, '0', cp, str(ALPHA_PUB), str(REC_FD)], 'FAIL'),
        ('F4_alpha', ['1.05', '0', '1.05', '1/100', str(REC_FD)], 'FAIL'),
        ('L1_over', ['1.1', '0.01', '1.0', '0', str(REC_FD)], 'FAIL'),
        ('L4_only', ['1.0', '0', '1.0', '0', '1.3'], 'FAIL'),
    ]
    crows = []
    for label, args, want in rows:
        p = run([str(Path(__file__).resolve()), '--check', *args])
        mine = json.loads(p.stdout.strip().splitlines()[-1])
        require(mine['gate_d_r6_4'] == want and p.returncode == (0 if want == 'PASS' else 2),
                '%s: R6.4 --check %s rc %d, wanted %s' % (label, mine['gate_d_r6_4'], p.returncode, want))
        p71 = run([str(RT1671), '--check', *args[:4]])
        v71 = 'PASS' if p71.returncode == 0 else ('FAIL' if p71.returncode == 2 else 'ERROR')
        p63 = run([str(R63), '--check', args[0], args[1], args[2]])
        v63 = json.loads(p63.stdout.strip().splitlines()[-1]).get('verdict') if p63.returncode == 0 else 'ERROR'
        expect71 = 'PASS' if label == 'L4_only' else want
        require(v71 == expect71, '%s: Turn 1671 --check %s, expected %s' % (label, v71, expect71))
        crows.append({'row': label, 'args': args, 'r6_4': mine['gate_d_r6_4'], 'turn1671': v71, 'r6_3': v63})
    require(any(r['r6_3'] == 'PASS' and r['r6_4'] == 'FAIL' for r in crows if r['row'].startswith('F4')),
            'F4 contrast not reproduced')
    log('F4: --check rows %s' % [(r['row'], r['r6_4'], r['turn1671'], r['r6_3']) for r in crows])
    report['F4_check'] = {'rows': crows, 'x86_checks': ch86,
                          'agreement': 'R6.4 equals Turn 1671 on every row except L4_only (L4 is new)'}

    runtime = time.monotonic() - T0
    require(runtime < 170, 'runtime budget exceeded (%.1f s)' % runtime)
    report.update({
        'status': 'PASS', 'runtime_s': round(runtime, 2),
        'published': {'C_STAR_PUB': str(C_STAR_PUB), 'R_MAX': str(R_MAX), 'ALPHA_PUB': str(ALPHA_PUB),
                      'RHO_FD1_PUB': str(RHO_FD1_PUB), 'check_usage': '--check R685 MU RHO ALPHA RHO_FD1'},
        'responds_to': 'Red-Team Turn 1675 (0304-R63-F2, F3, F4)',
        'gate_d_ARM64': 'PENDING: resubmit with R6.4 --check (bounty T-0304D)',
        'scope': ('Modeled verify work at archived R6.5 honest counts, 1,018 WU overhead, room 3,998,982 WU. Exact int64 '
                  'knapsacks on a finite ratio grid plus a Z3 lemma covering all ratio vectors. No timing rerun; ARM64 '
                  'unmeasured. FD-1 and FE-1 stay outside the honest reference set.')})
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS: R6.4 F2 honest_P = slowest stock block (Z3 %s/%s, %d exact points, 0 violations); F3 L4 rho_FD1 <= %s '
          '(exact limit %.6f); F4 --check 6 rules, matches Turn 1671 except L4; x86 PASS; %.1f s'
          % (lin, nonlin, pts, RHO_FD1_PUB, k_max / 1e6, runtime))


if __name__ == '__main__':
    main()
