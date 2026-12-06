#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0304 R6.4 (Turn 1679): closure of 0304-R63-F2/F3/F4 and new finding 0304-R64-F5.

Part A  F2: an exact algebraic certificate replaces R6.4's 30 s nonlinear Z3 call (which accepts 'unknown').
        For d_i <= dm and m, s >= 0: m d1/1024 + s d2/496 <= dm (m/1024 + s/496) <= dm * room/3333616 < 6/5 dm.
        Exact LP vertices, 4,000 random rational samples, then 24 exact int64 knapsacks (R6.4's own cstar_exact)
        at ratio vectors outside R6.4's grid (seed 1684).
Part B  F3: L4 exactly safe at RHO_FD1_PUB = 1.231660 and exactly unsafe at 1.231662. An independent five-item
        knapsack (FE-1 as an item, not a min over n) must find the worst block <= 1.2x at C_STAR_PUB and > 1.2x
        at C_STAR_PUB + 1e-6, reproducing Turn 1671.
Part C  F4: R6.4 --check versus an independent six-rule gate written from the rule text, 7 boundary rows.
Part D  0304-R64-F5: R6.4 --check accepts physically impossible inputs (negative mu_ins, alpha, rho_FD1; zero
        ratios) and exits 1 with a traceback (neither PASS nor FAIL) on NaN or 1/0. L1 headroom at
        r_FE(685) = R_MAX is 117/125000 of one Falcon verify, so a 0.2% noise sign flip on mu_ins passes a row
        whose true FE-1 cost 1.102 gives a worst block above 1.2x (computed exactly).
Part E  Fix R6.4.5 (0 consensus bytes): D0 parse/finite, D1 r > 0, D2 rho_ref > 0, D3 rho_FD1 > 0, D4 mu_ins >= 0,
        D5 alpha >= 0, and (R6.4.5b) every ratio reported as the worst of >= 8 paired trials. This file's
        --check R685 MU RHO ALPHA RHO_FD1 applies D0-D5 plus the six R6.4 rules (exit 0 PASS, 2 FAIL).
'''
import hashlib, importlib.util, json, math, random, subprocess, sys, time
from fractions import Fraction as F
from pathlib import Path
import numpy as np

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
R64 = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r6_4_gate_d_closure.py'

# Rule-text constants, written independently of the R6.4 module
C_PUB = F(137617, 125000)
R_MAX = F(11, 10)
A_PUB = F(3459, 5000000)
RFD_PUB = F(1231660, 10 ** 6)


def log(m):
    print('[rt-0304-r64 %7.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


def require(c, m):
    if not c:
        print('FAIL: ' + m)
        sys.exit(1)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def load(path, name):
    require(Path(path).exists(), 'missing %s' % path)
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def parse(x):
    try:
        return F(x)
    except (ValueError, ZeroDivisionError, TypeError):
        return None


def rules6(r, mu, rho, a, rfd):
    return {'R5_4a': r <= R_MAX, 'R5_4c': rho <= R_MAX, 'L1': r + mu <= C_PUB, 'L2': rho <= C_PUB,
            'L3': a <= A_PUB, 'L4': rfd <= RFD_PUB}


def gate645(args):
    vals = [parse(a) for a in args]
    dom = {'D0_parses_finite': len(vals) == 5 and all(v is not None for v in vals)}
    if not dom['D0_parses_finite']:
        return 'FAIL', dom, {}
    r, mu, rho, a, rfd = vals
    dom.update({'D1_r_fe_685_pos': r > 0, 'D2_rho_ref_pos': rho > 0, 'D3_rho_fd1_pos': rfd > 0,
                'D4_mu_ins_nonneg': mu >= 0, 'D5_alpha_nonneg': a >= 0})
    ch = rules6(r, mu, rho, a, rfd)
    ok = all(dom.values()) and all(ch.values())
    return ('PASS' if ok else 'FAIL'), dom, ch


def check_mode(argv):
    v, dom, ch = gate645(argv)
    print(json.dumps({'gate_d_r6_4_5': v, 'domain': {k: bool(x) for k, x in dom.items()},
                      'rules': {k: bool(x) for k, x in ch.items()},
                      'note': 'R6.4.5b: each ratio must be the worst of >= 8 paired trials'}, sort_keys=True))
    sys.exit(0 if v == 'PASS' else 2)


def run_r64(args):
    p = subprocess.run([sys.executable, '-B', str(R64), '--check', *args], cwd=str(ROOT), capture_output=True,
                       text=True, timeout=120)
    v = 'ERROR'
    if p.returncode in (0, 2):
        try:
            v = json.loads(p.stdout.strip().splitlines()[-1])['gate_d_r6_4']
        except Exception:
            v = 'UNPARSED'
    tail = (p.stderr.strip().splitlines() or [''])[-1][:160]
    return v, p.returncode, tail


def worst_ratio(M, c, rfd, wml, wslh):
    '''Independent five-item unbounded knapsack: FE-1 is an item. Returns max block work / honest work.'''
    items = [(M.FE_WU, c), (M.FD_WU, rfd), (M.FAL_WU, F(1)), (M.ML_WU, wml), (M.SLH_WU, wslh)]
    honest = max(F(M.FAL_H), M.ML_H * wml, M.SLH_H * wslh)
    D = 1
    for _, v in items:
        D = math.lcm(D, v.denominator)
    room = M.ROOM
    bound = room * max(v / w for w, v in items) * D
    require(bound < 2 ** 62, 'int64 headroom: bound %s' % float(bound))
    best = np.zeros(room + 1, dtype=np.int64)
    for w, v in items:
        vd = v * D
        require(vd.denominator == 1, 'scale not integral')
        work, cost = int(vd), w
        while cost <= room:
            cand = best[:room + 1 - cost] + work
            np.maximum(best[cost:], cand, out=best[cost:])
            cost *= 2
            work *= 2
    return F(int(best.max()), D) / honest


def main():
    argv = sys.argv[1:]
    if argv[:1] == ['--check']:
        check_mode(argv[1:])
        return
    report = {'schema': 'sitoshi/redteam/0304-r64-f5/1', 'source_sha256': sha(Path(__file__))}
    M = load(R64, 'rt_r64_mod')
    report['r64_sha256'] = sha(R64)
    require((M.C_STAR_PUB, M.R_MAX, M.ALPHA_PUB, M.RHO_FD1_PUB) == (C_PUB, R_MAX, A_PUB, RFD_PUB),
            'R6.4 published constants differ from rule text')
    src = R64.read_text()

    # Part A: F2 certificate
    room = M.ROOM
    lp = {'ml_only': F(room, M.ML_WU * M.ML_H), 'slh_only': F(room, M.SLH_WU * M.SLH_H)}
    lpmax = max(lp.values())
    require(lpmax < F(6, 5), 'LP vertex >= 6/5')
    require(lp['slh_only'] == F(3998982, 3333616), 'SLH vertex mismatch')
    rng = random.Random(1684)
    for _ in range(4000):
        s = rng.randint(0, room // M.SLH_WU)
        m = rng.randint(0, (room - M.SLH_WU * s) // M.ML_WU)
        d1 = F(rng.randint(-500, 1000), 1000)
        d2 = F(rng.randint(-500, 1000), 1000)
        dm = max(F(0), d1, d2)
        lhs = m * d1 / M.ML_H + s * d2 / M.SLH_H
        require(lhs <= dm * lpmax, 'certificate step fails at %s' % [m, s, d1, d2])
        require(lhs < F(6, 5) * dm or (dm == 0 and lhs <= 0), 'strict bound fails at %s' % [m, s, d1, d2])
    needle = 'nonlin != ' + chr(39) + 'sat' + chr(39)
    accepts_unknown = needle in src
    log('F2 certificate: LP max %s = %.6f < 6/5; 4000 exact samples hold; R6.4 accepts z3 unknown: %s'
        % (lpmax, float(lpmax), accepts_unknown))
    pts, viol = [], []
    for _ in range(12):
        k1, k2 = rng.randint(-20, 50), rng.randint(-20, 50)
        wml, wslh = M.W_ML * F(100 + k1, 100), M.W_SLH * F(100 + k2, 100)
        c1, ok1 = M.cstar_exact(M.REC_FD, wml, wslh, 'max')
        c2, ok2 = M.cstar_exact(RFD_PUB, wml, wslh, 'max')
        row = {'d_ml_pct': k1, 'd_slh_pct': k2, 'c_star_R_FD1': round(float(c1), 9),
               'c_star_RHO_FD1_PUB': round(float(c2), 9)}
        pts.append(row)
        if not (ok1 and c1 >= M.TARGET and ok2 and c2 >= C_PUB):
            viol.append(row)
    require(not viol, 'max-norm off-grid violation: %s' % viol[:3])
    minc1 = min(p['c_star_R_FD1'] for p in pts)
    minc2 = min(p['c_star_RHO_FD1_PUB'] for p in pts)
    log('F2 off-grid: 24 exact knapsacks, 0 violations; min c* %.9f / %.9f' % (minc1, minc2))
    report['partA_f2'] = {'lp_vertices': {k: str(v) for k, v in lp.items()}, 'samples': 4000,
                          'certificate': 'm d1/1024 + s d2/496 <= dm (m/1024 + s/496) <= dm * 3998982/3333616 < 6/5 dm',
                          'r64_z3_accepts_unknown': accepts_unknown, 'off_grid_points': pts,
                          'off_grid_violations': 0, 'closed': True}

    # Part B: F3 and independent DP cross-check
    cB1, okB1 = M.cstar_exact(RFD_PUB, M.W_ML, M.W_SLH, 'falcon')
    cB2, _ = M.cstar_exact(F(1231662, 10 ** 6), M.W_ML, M.W_SLH, 'falcon')
    require(okB1 and cB1 >= C_PUB, 'RHO_FD1_PUB not exactly safe')
    require(cB2 < C_PUB, '1.231662 unexpectedly safe')
    w_pub = worst_ratio(M, C_PUB, M.REC_FD, M.W_ML, M.W_SLH)
    w_over = worst_ratio(M, C_PUB + F(1, 10 ** 6), M.REC_FD, M.W_ML, M.W_SLH)
    require(w_pub <= F(6, 5) < w_over, 'independent DP disagrees: %.9f / %.9f' % (float(w_pub), float(w_over)))
    log('F3: c*(1.231660) %.9f >= C_PUB, c*(1.231662) %.9f < C_PUB; independent DP %.9fx at C_PUB, %.9fx at +1e-6'
        % (float(cB1), float(cB2), float(w_pub), float(w_over)))
    report['partB_f3'] = {'c_star_at_RHO_FD1_PUB': str(cB1), 'c_star_at_1_231662': str(cB2),
                          'independent_worst_at_C_PUB': round(float(w_pub), 9),
                          'independent_worst_at_C_PUB_plus_1e-6': round(float(w_over), 9), 'closed': True}

    # Part C: F4 boundary rows
    e6, e9 = F(1, 10 ** 6), F(1, 10 ** 9)
    rows_in = [
        ('all_at_limits', ['11/10', str(C_PUB - R_MAX), '11/10', str(A_PUB), str(RFD_PUB)], 'PASS'),
        ('mu_over', ['11/10', str(C_PUB - R_MAX + e6), '1', '0', '1'], 'FAIL'),
        ('r_over', [str(R_MAX + e6), '0', '1', '0', '1'], 'FAIL'),
        ('rho_over', ['1', '0', str(R_MAX + e6), '0', '1'], 'FAIL'),
        ('alpha_over', ['1', '0', '1', str(A_PUB + e9), '1'], 'FAIL'),
        ('rfd_over', ['1', '0', '1', '0', str(RFD_PUB + e6)], 'FAIL'),
        ('typical', ['1.05', '0.02', '1.03', '0.0005', '1.04'], 'PASS'),
    ]
    cmp = []
    for label, args, want in rows_in:
        v64, rc, _ = run_r64(args)
        mine, _, _ = gate645(args)
        require(mine == want, '%s: R6.4.5 gate %s, wanted %s' % (label, mine, want))
        require(v64 == want and rc == (0 if want == 'PASS' else 2), '%s: R6.4 %s rc %d, wanted %s' % (label, v64, rc, want))
        cmp.append({'row': label, 'args': args, 'r6_4': v64, 'r6_4_5': mine})
    log('F4: 7 boundary rows, R6.4 --check == independent gate on all')
    report['partC_f4'] = {'rows': cmp, 'closed': True}

    # Part D: F5 domain and noise corner
    rows_dom = [('neg_mu', ['11/10', '-1/500', '1', '0', '1.04']), ('neg_alpha', ['1', '0', '1', '-1', '1.04']),
                ('neg_rho_fd1', ['1', '0', '1', '0', '-5']), ('zero_ratios', ['0', '0', '0', '0', '0']),
                ('nan_mu', ['1', 'nan', '1', '0', '1.04']), ('div0_alpha', ['1', '0', '1', '1/0', '1.04'])]
    dom = []
    for label, args in rows_dom:
        v64, rc, tail = run_r64(args)
        mine, d, _ = gate645(args)
        require(mine == 'FAIL', '%s: R6.4.5 gate did not reject' % label)
        dom.append({'row': label, 'args': args, 'r6_4': v64, 'r6_4_rc': rc, 'r6_4_stderr_tail': tail,
                    'r6_4_5': mine, 'failed_domain_rules': [k for k, x in d.items() if not x]})
    accepted = [x['row'] for x in dom if x['r6_4'] == 'PASS']
    crashed = [x['row'] for x in dom if x['r6_4_rc'] not in (0, 2)]
    p = subprocess.run([sys.executable, '-B', str(Path(__file__).resolve()), '--check', '1', 'nan', '1', '0', '1.04'],
                       cwd=str(ROOT), capture_output=True, text=True, timeout=60)
    require(p.returncode == 2, 'own --check on nan rc %d, wanted 2' % p.returncode)
    headroom = C_PUB - R_MAX
    noise = F(1, 500)
    c_true = R_MAX + noise
    w_true = worst_ratio(M, c_true, M.REC_FD, M.W_ML, M.W_SLH)
    require(w_true > F(6, 5), 'noise-corner row unexpectedly safe')
    neg_row_passes = 'neg_mu' in accepted
    log('F5: R6.4 PASS on %s; non-verdict exit on %s; L1 headroom at R_MAX %s (%.4f%%); true cost %.3f -> worst %.9fx'
        % (accepted, crashed, headroom, float(headroom) * 100, float(c_true), float(w_true)))
    f5 = bool(accepted or crashed)
    report['partD_f5'] = {'rows': dom, 'r6_4_accepts': accepted, 'r6_4_non_verdict_exit': crashed,
                          'L1_headroom_at_R_MAX': str(headroom), 'L1_headroom_pct_of_falcon_verify': float(headroom) * 100,
                          'noise_corner': {'reported': ['11/10', '-1/500'], 'r6_4_verdict': 'PASS' if neg_row_passes else 'FAIL',
                                           'true_fe1_cost_if_sign_flipped': str(c_true),
                                           'exact_worst_block_ratio': round(float(w_true), 9)},
                          'finding_confirmed': f5}

    findings = [
        '0304-R63-F2 CLOSED: honest_P = slowest stock block holds by exact certificate (LP max 3998982/3333616 < 6/5) and 24 off-grid exact knapsacks with 0 violations. Minor: R6.4 accepts a z3 unknown result for its nonlinear lemma (%s); the certificate makes that call unnecessary.' % accepts_unknown,
        '0304-R63-F3 CLOSED: L4 rho_FD1 <= 1.231660 exactly safe; 1.231662 exactly unsafe; an independent five-item DP reproduces the Turn 1671 C_STAR_PUB verdicts.',
        '0304-R63-F4 CLOSED: R6.4 --check equals an independent six-rule gate on 7 boundary rows.']
    if f5:
        findings.append('0304-R64-F5 (v0.10, non-blocking for published v0.9): R6.4 --check prints PASS for %s and exits non-verdict on %s. L1 leaves %s (%.4f%% of one Falcon verify) for mu_ins at r_FE(685) = 1.1, so reported mu = -0.002 passes while true mu = +0.002 gives a %.9fx worst block. Fix R6.4.5: domain rules D0-D5 and worst-of->=8-paired-trials reporting; T-0304D rows must be rejudged with this check.' % (accepted, crashed, headroom, float(headroom) * 100, float(w_true)))
    report.update({'findings': findings, 'remaining_v09_blockers': [], 'vote': 'WORKING',
                   'scope': ('Modeled verification work at R6.4 constants (room 3,998,982 WU, honest counts 2306/1024/496). '
                             'Exact rational/int64 arithmetic; no ARM64 timing measured. Noise-corner magnitude 0.2% is an '
                             'illustrative swing, not a measured ARM64 variance. Published v0.9 is unaffected.'),
                   'status': 'PASS', 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(report, indent=1, default=str))
    print('PASS: R6.4 F2/F3/F4 closed (24 off-grid points, 7 rows agree); F5 %s: R6.4 accepts %s, non-verdict %s; '
          'L1 headroom %s; noise corner worst %.9fx; R6.4.5 rejects all %d domain rows'
          % ('confirmed' if f5 else 'not reproduced', accepted, crashed, headroom, float(w_true), len(dom)))


if __name__ == '__main__':
    main()
