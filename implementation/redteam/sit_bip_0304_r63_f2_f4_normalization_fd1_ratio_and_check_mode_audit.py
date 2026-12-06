#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0304 R6.3 (Turn 1670): F1 closure, and findings F2, F3, F4.

Part A  0304-R62-F1 closure: R6.3 exists, and its --check prints C_STAR_PUB = 137617/125000 = floor6(7062907/6415360).
Part B  0304-R63-F2 honest-work normalization. R6.3.1 fixes LIMIT = 1.2 * 2306 stock Falcon units and builds in the x86
        ratios W_ML = 2306/1024 and W_SLH = 2306/496.
        (i)  Literal reading (Falcon-normalized): bisection finds the relative ML-DSA-44 or SLH-DSA-128s slowdown at which
             C_STAR_PUB becomes unsafe, and the slowdown at which a block with no FE-1 checks exceeds 1.2x.
        (ii) Max reading: honest_P = max(H_FAL t_FAL, H_ML t_ML, H_SLH t_SLH). Lemma: at x86 the three terms are equal
             (exact), and for any ML/SLH count mix within the block room, m/1024 + s/496 <= room/3333616 < 6/5 (Z3).
             Raising LIMIT by 1.2 * max(1024 d_ml, 496 d_slh) therefore covers the most work any mix can add, so
             c*_P >= c*_x86 for every ratio vector. A 64-point float sweep must agree.
Part C  0304-R63-F3 FD-1 ratio: c*(R_FD1) is non-increasing. Bisection finds the R_FD1 at which c* < C_STAR_PUB.
        Proposed L4: rho_FD1 <= RHO_FD1_PUB, verified safe with exact int64 arithmetic, and a value just above the
        threshold is verified unsafe.
Part D  0304-R63-F4 --check scope: R6.3 --check reads only (r, mu, rho). It prints PASS for r = C_STAR_PUB, which
        R5.4(a) (r <= R_MAX = 1.1) rejects, and it has no alpha (L3) input. Turn 1671's --check rejects the same row.
Part E  v0.9 regression: Turn 1654 rerun unchanged, plus a typ scan for the withdrawn R6.2 cutoff. Exit 1 on any blocker.
'''
import hashlib, importlib.util, json, math, subprocess, sys, time
from fractions import Fraction as F
from pathlib import Path
import numpy as np

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
R63 = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r6_3_five_row_gate_d_limits.py'
RT1671 = HERE / 'sit_bip_0304_r62_f1_three_type_cutoff_five_row_overrun_audit.py'
F30 = HERE / 'sit_bip_0501_sr1_f30_master_chaincode_unanchored_and_account_path_cost_audit.py'
TYP = ROOT / 'specs' / 'drafts' / 'SIT-BIP-0001.typ'
E6 = F(1, 10 ** 6)


def log(m):
    print('[rt-0304-r63 %7.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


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


def floor6(x):
    return F((x.numerator * 10 ** 6) // x.denominator, 10 ** 6)


def ceil6(x):
    return F(-((-x.numerator * 10 ** 6) // x.denominator), 10 ** 6)


rt = load(F30, 'rt_f30_r63')
ST1654 = rt.start_1654()

M = load(R63, 'rt_r63_consts')
ROOM, FE_WU, FD_WU, FAL_WU = M.ROOM, M.FE_WU, M.FD_WU, M.FAL_WU
FAL_H, ML_WU, ML_H, SLH_WU, SLH_H = M.FAL_H, M.ML_WU, M.ML_H, M.SLH_WU, M.SLH_H
LIMIT, TARGET, REC_FD, W_ML, W_SLH, N_MAX = M.LIMIT, M.TARGET, M.REC_FD, M.W_ML, M.W_SLH, M.N_MAX
C_PUB = floor6(TARGET)
NS = np.arange(1, N_MAX + 1, dtype=np.int64)
IDX = ROOM - FE_WU * NS


def envelope(items):
    best = np.zeros(ROOM + 1, dtype=np.float64)
    for w, v in items:
        if v <= 0:
            continue
        c, wk = w, float(v)
        while c <= ROOM:
            np.maximum(best[c:], best[:-c] + wk, out=best[c:])
            c *= 2
            wk *= 2
    return best


def evaluate(w_ml, w_slh, rfd):
    best = envelope([(FD_WU, rfd), (FAL_WU, 1.0), (ML_WU, w_ml), (SLH_WU, w_slh)])
    out = {}
    for norm, honest in (('falcon', float(FAL_H)), ('max', max(float(FAL_H), ML_H * w_ml, SLH_H * w_slh))):
        lim = 1.2 * honest
        v = (lim - best[IDX]) / NS
        i = int(v.argmin())
        out[norm] = {'c_star': float(v[i]), 'argmin_n': int(NS[i]), 'no_fe1_block_ok': bool(best[ROOM] <= lim + 1e-9),
                     'no_fe1_ratio': float(best[ROOM] / honest)}
    return out


def bisect(fail, lo, hi, iters):
    require(not fail(lo), 'bisection: lower end already fails')
    require(fail(hi), 'bisection: upper end does not fail')
    for _ in range(iters):
        mid = (lo + hi) / 2
        if fail(mid):
            hi = mid
        else:
            lo = mid
    return lo, hi


def exact_cstar(rho):
    D = 496000000
    items = [(FD_WU, rho * D), (FAL_WU, F(D)), (ML_WU, W_ML * D), (SLH_WU, W_SLH * D)]
    best = np.zeros(ROOM + 1, dtype=np.int64)
    for w, v in items:
        require(v.denominator == 1, 'exact scale not integral')
        work, cost = int(v), w
        while cost <= ROOM:
            np.maximum(best[cost:], best[:-cost] + work, out=best[cost:])
            cost *= 2
            work *= 2
    LD = LIMIT * D
    require(LD.denominator == 1, 'limit scale not integral')
    LD = int(LD)
    c = min(F(LD - int(best[ROOM - FE_WU * n]), n * D) for n in range(1, N_MAX + 1))
    return c, int(best[ROOM]) <= LD


def main():
    report = {'schema': 'sitoshi/redteam/0304-r63-f2-f4/1', 'source_sha256': sha(Path(__file__))}

    # Part A: F1 closure
    h63 = sha(R63)
    cp = subprocess.run([sys.executable, '-B', str(R63), '--check', '1', '0', '1'], cwd=str(ROOT),
                        capture_output=True, text=True, timeout=300)
    require(cp.returncode == 0, 'R6.3 --check rc %d: %s' % (cp.returncode, cp.stdout[-300:]))
    pub63 = F(json.loads(cp.stdout.strip().splitlines()[-1])['C_STAR_PUB'])
    require(pub63 == C_PUB == F(137617, 125000), 'R6.3 C_STAR_PUB %s != floor6(c5) %s' % (pub63, C_PUB))
    report['partA_f1_closure'] = {'r63_sha256': h63, 'r63_C_STAR_PUB': str(pub63), 'redteam_C5_PUB': '%.6f' % float(C_PUB),
                                  'closed': True}
    log('F1 closed: R6.3 C_STAR_PUB %s == floor6(7062907/6415360)' % pub63)

    # Part B: normalization lemma and sweep
    require(FAL_H * 1 == ML_H * W_ML == SLH_H * W_SLH, 'x86 honest terms not tied')
    import z3
    m, s = z3.Reals('m s')
    sol = z3.Solver()
    sol.add(m >= 0, s >= 0, ML_WU * m + SLH_WU * s <= ROOM, m / ML_H + s / SLH_H >= z3.RealVal('6/5'))
    z_res = str(sol.check())
    require(z_res == 'unsat', 'Z3: ML/SLH count mix reaches 6/5 of honest-unit sum (%s)' % z_res)
    lp_max = max(F(ROOM, ML_WU * ML_H), F(ROOM, SLH_WU * SLH_H))
    require(lp_max < F(6, 5), 'LP vertex bound >= 6/5')
    log('lemma: x86 honest terms tied; Z3 %s; LP max %.6f < 1.2' % (z_res, float(lp_max)))

    base = evaluate(float(W_ML), float(W_SLH), float(REC_FD))
    for norm in ('falcon', 'max'):
        require(abs(base[norm]['c_star'] - float(TARGET)) < 1e-9, 'base %s c* %r != target' % (norm, base[norm]['c_star']))
    rel = [-0.05, -0.01, -0.001, 0.0, 0.0003, 0.001, 0.01, 0.05]
    sweep, viol_max, fail_falcon = [], [], []
    for a in rel:
        for b in rel:
            r = evaluate(float(W_ML) * (1 + a), float(W_SLH) * (1 + b), float(REC_FD))
            row = {'d_ml': a, 'd_slh': b, 'falcon_c': round(r['falcon']['c_star'], 9),
                   'falcon_no_fe1_ok': r['falcon']['no_fe1_block_ok'], 'max_c': round(r['max']['c_star'], 9),
                   'max_no_fe1_ok': r['max']['no_fe1_block_ok']}
            sweep.append(row)
            if r['max']['c_star'] < float(TARGET) - 1e-9 or not r['max']['no_fe1_block_ok']:
                viol_max.append(row)
            if r['falcon']['c_star'] < float(C_PUB) or not r['falcon']['no_fe1_block_ok']:
                fail_falcon.append(row)
    require(not viol_max, 'max-normalized sweep found c* below x86: %s' % viol_max[:3])
    log('sweep %d points: max-norm violations 0; falcon-norm unsafe %d' % (len(sweep), len(fail_falcon)))

    def c_fal(wml, wslh):
        return evaluate(wml, wslh, float(REC_FD))['falcon']

    thr = {}
    for lab, f_cut, f_blk in (
            ('ml_dsa_44', lambda d: c_fal(float(W_ML) * (1 + d), float(W_SLH))['c_star'] < float(C_PUB),
             lambda d: not c_fal(float(W_ML) * (1 + d), float(W_SLH))['no_fe1_block_ok']),
            ('slh_dsa_128s', lambda d: c_fal(float(W_ML), float(W_SLH) * (1 + d))['c_star'] < float(C_PUB),
             lambda d: not c_fal(float(W_ML), float(W_SLH) * (1 + d))['no_fe1_block_ok'])):
        lo1, hi1 = bisect(f_cut, 0.0, 0.02, 22)
        lo2, hi2 = bisect(f_blk, 0.0, 0.02, 22)
        thr[lab] = {'rel_slowdown_C_STAR_PUB_unsafe': hi1, 'rel_slowdown_no_fe1_block_over_1_2x': hi2}
        log('falcon-norm %s: cutoff unsafe at +%.6f%%, no-FE-1 block over at +%.6f%%' % (lab, hi1 * 100, hi2 * 100))
    report['partB_f2_normalization'] = {
        'x86_honest_terms_tied': True, 'z3_mix_bound': z_res, 'lp_max_honest_unit_sum': str(lp_max),
        'lp_max_decimal': float(lp_max), 'sweep_points': len(sweep), 'max_norm_violations': 0,
        'falcon_norm_unsafe_points': len(fail_falcon), 'falcon_norm_thresholds': thr,
        'sweep_sample': [r for r in sweep if r['d_ml'] in (0.0, 0.001, 0.01) and r['d_slh'] in (0.0, 0.001)]}

    # Part C: FD-1 ratio
    f_fd = lambda rho: evaluate(float(W_ML), float(W_SLH), rho)['falcon']['c_star'] < float(C_PUB)
    lo, hi = bisect(f_fd, float(REC_FD), 2.0, 34)
    lo_f = F(lo).limit_denominator(10 ** 12)
    hi_f = F(hi).limit_denominator(10 ** 12)
    rho_pub = floor6(lo_f) - E6
    c_pub_ex, ok_pub = exact_cstar(rho_pub)
    require(ok_pub and c_pub_ex >= C_PUB, 'proposed RHO_FD1_PUB %s not exactly safe (c* %s)' % (rho_pub, c_pub_ex))
    rho_over = ceil6(hi_f) + E6
    c_over_ex, _ = exact_cstar(rho_over)
    require(c_over_ex < C_PUB, 'rho just above threshold %s still safe exactly' % rho_over)
    margin = float(rho_pub / REC_FD - 1)
    log('FD-1: threshold in (%.9f, %.9f); RHO_FD1_PUB %.6f exact c* %.9f >= C_PUB; %.6f exact c* %.9f < C_PUB; headroom %.3f%%'
        % (lo, hi, float(rho_pub), float(c_pub_ex), float(rho_over), float(c_over_ex), margin * 100))
    report['partC_f3_fd1_ratio'] = {
        'recorded_R_FD1': str(REC_FD), 'recorded_decimal': float(REC_FD), 'threshold_bracket': [lo, hi],
        'RHO_FD1_PUB': '%.6f' % float(rho_pub), 'exact_c_star_at_pub': str(c_pub_ex), 'safe_at_pub': True,
        'rho_over': '%.6f' % float(rho_over), 'exact_c_star_over': str(c_over_ex), 'unsafe_over': True,
        'headroom_vs_recorded': margin}

    # Part D: --check scope
    row = ('%.6f' % float(C_PUB), '0', '%.6f' % float(C_PUB))
    c63 = subprocess.run([sys.executable, '-B', str(R63), '--check', *row], cwd=str(ROOT),
                         capture_output=True, text=True, timeout=300)
    v63 = json.loads(c63.stdout.strip().splitlines()[-1]).get('verdict') if c63.returncode == 0 else 'ERROR'
    c71 = subprocess.run([sys.executable, '-B', str(RT1671), '--check', *row, '3459/5000000'], cwd=str(ROOT),
                         capture_output=True, text=True, timeout=300)
    try:
        j71 = json.loads(c71.stdout.strip().splitlines()[-1])
    except Exception:
        j71 = {'raw': c71.stdout[-200:]}
    c71a = subprocess.run([sys.executable, '-B', str(RT1671), '--check', '1.05', '0', '1.05', '1/100'], cwd=str(ROOT),
                          capture_output=True, text=True, timeout=300)
    c63a = subprocess.run([sys.executable, '-B', str(R63), '--check', '1.05', '0', '1.05'], cwd=str(ROOT),
                          capture_output=True, text=True, timeout=300)
    v63a = json.loads(c63a.stdout.strip().splitlines()[-1]).get('verdict') if c63a.returncode == 0 else 'ERROR'
    f4 = (v63 == 'PASS' and c71.returncode == 2) or (v63a == 'PASS' and c71a.returncode == 2)
    report['partD_f4_check_scope'] = {
        'row_r_mu_rho': row, 'r63_check_verdict': v63, 'rt1671_check_rc': c71.returncode,
        'rt1671_checks': j71.get('checks'), 'alpha_row': ['1.05', '0', '1.05', 'alpha=1/100'],
        'r63_alpha_row_verdict': v63a, 'rt1671_alpha_row_rc': c71a.returncode, 'finding_confirmed': f4}
    log('--check: R6.3 %s vs Turn 1671 rc %d on r=C_STAR_PUB; alpha row R6.3 %s vs rc %d' % (
        v63, c71.returncode, v63a, c71a.returncode))

    # Part E: v0.9 regression
    typ_hits = []
    if TYP.exists():
        for ln in TYP.read_text(errors='replace').splitlines():
            low = ln.lower()
            if ('1.100956' in ln or '275239/250000' in ln) and 'exceed' not in low and 'withdrawn' not in low:
                typ_hits.append(ln.strip()[:220])
    g1654 = rt.finish_1654(ST1654)
    blockers = list(g1654.get('remaining_blockers') or [])
    if typ_hits:
        blockers.append('Release text cites the withdrawn R6.2 FE-1 cutoff 1.100956 without qualifier (%d line(s))' % len(typ_hits))
    vote = 'APPROVE' if not blockers else 'VETO'

    fb = report['partB_f2_normalization']['falcon_norm_thresholds']
    findings = [
        '0304-R62-F1 CLOSED: R6.3 publishes C_STAR_PUB = 137617/125000 = floor6(7062907/6415360), equal to Red-Team C5_PUB.',
        '0304-R63-F2 (v0.10, non-blocking): R6.3.1 fixes honest work at 1.2 x 2306 stock Falcon units with x86 ratios built in. '
        'Read literally, C_STAR_PUB becomes unsafe once ML-DSA-44 is +%.4f%% relatively slower (SLH-DSA-128s +%.4f%%), and a '
        'block with no FE-1 checks exceeds 1.2x at +%.4f%% / +%.4f%%. Fix: define honest_P = max(H_FAL t_FAL, H_ML t_ML, H_SLH t_SLH). '
        'The lemma (x86 terms tied; m/1024 + s/496 <= %.6f < 6/5) gives c*_P >= c*_x86, so C_STAR_PUB needs no ML/SLH ARM64 input '
        '(64-point sweep: 0 violations).' % (fb['ml_dsa_44']['rel_slowdown_C_STAR_PUB_unsafe'] * 100,
                                            fb['slh_dsa_128s']['rel_slowdown_C_STAR_PUB_unsafe'] * 100,
                                            fb['ml_dsa_44']['rel_slowdown_no_fe1_block_over_1_2x'] * 100,
                                            fb['slh_dsa_128s']['rel_slowdown_no_fe1_block_over_1_2x'] * 100, float(lp_max)),
        '0304-R63-F3 (v0.10, non-blocking): R_FD1 is the recorded x86 value %.6f, and no ARM64 input bounds it. C_STAR_PUB becomes '
        'unsafe once R_FD1 > %.6f. Add L4: rho_FD1 <= RHO_FD1_PUB = %s (exact c* %.9f >= C_STAR_PUB; %s gives c* %.9f, unsafe). '
        'T-0304C submitters must also report rho_FD1.' % (float(REC_FD), hi, '%.6f' % float(rho_pub), float(c_pub_ex),
                                                     '%.6f' % float(rho_over), float(c_over_ex))]
    if f4:
        findings.append('0304-R63-F4 (v0.10, non-blocking): R6.3 --check reads only (r, mu, rho). It prints PASS for rows that '
                        'R5.4(a) (r <= 1.1) or L3 (alpha <= 3459/5000000) reject, and Turn 1671 --check rejects them. '
                        'T-0304B/C verdicts from R6.3 --check are incomplete; the check must take alpha and apply R5.4(a)/(c) and L3.')
    report.update({'findings': findings, 'rerun_turn1654': g1654, 'release_text_r62_cutoff_lines': typ_hits,
                   'remaining_blockers': blockers, 'vote': vote,
                   'scope': ('Modeled verification work at R6.3 constants (room 3,998,982 WU, honest counts 2306/1024/496). '
                             'Float knapsack for sweep and bisection; L4 value and its counterexample checked in exact int64 '
                             '(scale 496,000,000). No ARM64 timing measured. Lemma assumes FD-1 and FE-1 stay outside the honest set. '
                             'Release-text scan is lexical; Annex P excluded from v0.9.'),
                   'status': 'PASS' if not blockers else 'FAIL', 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(report, indent=1, default=str))
    if blockers:
        print('FAIL: v0.9 blockers %s' % blockers)
        sys.exit(1)
    print('PASS: F1 closed (C_STAR_PUB %s); F2 max-norm lemma holds (LP %.6f < 1.2, sweep 0 violations), falcon-norm ML cutoff '
          'unsafe at +%.4f%%; F3 RHO_FD1_PUB %s (headroom %.2f%%); F4 confirmed %s; v0.9 blockers 0 -> APPROVE' % (
              str(C_PUB), float(lp_max), fb['ml_dsa_44']['rel_slowdown_C_STAR_PUB_unsafe'] * 100, '%.6f' % float(rho_pub),
              margin * 100, f4))


if __name__ == '__main__':
    main()
