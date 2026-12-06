#!/usr/bin/env python3
'''Red-Team 0304-R62-F1: R6.2's portable FE-1 cutoff admits over-budget five-row blocks; R6.3 never landed.

Architect's Turn 1666 R6.3 was reverted (file not found), yet bounty T-0304B was published against it and the
catalog says the R6.3 ceiling must equal 7062907/6415360. This gate does that work independently.

Part A. Recompute R6.2's three-type cutoff c3 and C_STAR_PUB with R6.2's own functions and frozen inputs.
        Parity: rerun R6.2 unchanged and compare its printed C_STAR_PUB.
Part B. Five-row ceiling c5 by a different decomposition: G5(r) = max work of FD-1 + stock Falcon + ML-DSA-44 +
        SLH-DSA-128s inside r WU (unbounded knapsack by binary splitting), c5 = min_n (1.2H - G5(cap - C_FE n))/n.
        Must match 7062907/6415360 to 1e-9. The same code with two items must reproduce c3.
Part C. Exact block work (Turn 1651 exact oracle: Fractions plus brute force at every near-argmax):
        c5 tight; C_STAR_PUB over 1.2H whenever C_STAR_PUB > c5; corrected C5_PUB = floor6(c5) safe and
        C5_PUB + 1e-6 over budget.
Part D. Counterexample row r_FE(685) = R_MAX, mu = C_STAR_PUB - R_MAX, rho = R_MAX, alpha = ALPHA_PUB. It passes
        R5.4(a)/(c) and all three R6.2 limits, yet its worst block exceeds 1.2H. The corrected limit rejects it.
Part E. x86 R6.1 row re-judged under five rows (recorded, not asserted).
Part F. v0.9 regression: Turn 1654 rerun unchanged plus a release-text scan for the withdrawn R6.2 cutoff.
        Exit 1 on any v0.9 blocker.

--check R685 MU RHO ALPHA : portable five-row gate (d) for ARM64 submitters (T-0304B/T-0304C); no Z3 needed.
'''
import hashlib, importlib.util, json, subprocess, sys, tempfile, time
from fractions import Fraction as F
from pathlib import Path
import numpy as np

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
R62 = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r6_2_portable_gate_d_limits.py'
R63 = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r6_3_five_row_gate_d_limits.py'
T1651 = HERE / 'sit_bip_0001_v09_fd1_joint_polygon_and_stale_fd1_claim_audit.py'
F30 = HERE / 'sit_bip_0501_sr1_f30_master_chaincode_unanchored_and_account_path_cost_audit.py'
TYP = ROOT / 'specs' / 'drafts' / 'SIT-BIP-0001.typ'
C5_RECORDED = F(7062907, 6415360)
ML_WU, ML_H, SLH_WU, SLH_H = 3256, 1024, 6721, 496
E6 = F(1, 10 ** 6)


def log(m):
    print('[rt-0304-r62f1 %7.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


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


def r62_inputs():
    r62 = load(R62, 'rt_r62')
    r61 = r62.load('r61_gate', r62.R61_PATH)
    r6 = r62.load('r6_tba', r61.R6_PATH)
    r5 = r62.load('r5_pcg', r6.R5_PATH)
    r51 = r62.load('r51_mrg', r6.R51_PATH)
    b7 = r5.load_b7()
    p = b7.frozen_constants()
    K, _f, ovh, _n, _w, _rs = b7.block_model(p)
    K = F(K)
    alpha = (max((r5.DEC_NS[L] - r5.DEC_NS[r5.MIN_OP]) / (L - r5.MIN_OP) for L in r5.DEC_NS if L > r5.MIN_OP)
             / r5.STOCK_NS)
    return {'r62': r62, 'B': p['block'], 'H': p['h'], 'ovh': ovh, 'fd1': p['fd1'], 'floor': p['floor'],
            'C_FE': r5.C_FE, 'R_FD1': r5.R_FD1, 'R_MAX': r5.R_MAX, 'K': K,
            'ALPHA_PUB': r62.floor_dec(1 / K, 9), 'alpha': alpha,
            'r685': p['r_fe'] + alpha * (r5.L_TOP - r5.X86_HONEST_OP_MIN),
            'eval_ref': max(r51.T1110_MAX, r6.T1169_EVAL_MAX),
            'mu_fw': max(v['first_write_max'] for v in r61.T1191.values())}


def gate(row, I, limit):
    r, mu, rho, a = row['r_fe_685'], row['mu_ins'], row['rho_ref'], row['alpha']
    ch = {'R5_4a_r_fe_685_le_R_MAX': bool(r <= I['R_MAX']), 'R5_4c_rho_ref_le_R_MAX': bool(rho <= I['R_MAX']),
          'L1_disclosure_plus_insert': bool(r + mu <= limit), 'L2_reference': bool(rho <= limit),
          'L3_slope': bool(a <= I['ALPHA_PUB'])}
    return ('PASS' if all(ch.values()) else 'FAIL'), ch


def check_mode(argv):
    require(len(argv) == 4, 'usage: --check R685 MU RHO ALPHA')
    I = r62_inputs()
    row = dict(zip(('r_fe_685', 'mu_ins', 'rho_ref', 'alpha'), (F(a) for a in argv)))
    c5pub = floor6(C5_RECORDED)
    v, ch = gate(row, I, c5pub)
    print(json.dumps({'gate_d_five_row': v, 'checks': ch, 'C5_PUB': '%.6f' % float(c5pub),
                      'ALPHA_PUB': str(I['ALPHA_PUB']), 'R_MAX': str(I['R_MAX']),
                      'note': 'C5_PUB is floor6(7062907/6415360); full mode verifies it exactly'}, sort_keys=True))
    sys.exit(0 if v == 'PASS' else 2)


def envelope(room, items):
    best = np.zeros(room + 1, dtype=np.float64)
    for w, v in items:
        c, wk = w, v
        while c <= room:
            np.maximum(best[c:], best[:-c] + wk, out=best[c:])
            c *= 2
            wk *= 2
    return best


def main():
    rt = load(F30, 'rt_f30')
    st1654 = rt.start_1654()
    h62 = sha(R62)
    o62, e62 = tempfile.TemporaryFile(), tempfile.TemporaryFile()
    p62 = subprocess.Popen([sys.executable, '-B', str(R62)], cwd=str(ROOT), stdout=o62, stderr=e62)

    # Part A: R6.2 three-type cutoff with R6.2's own functions
    I = r62_inputs()
    B, H, ovh, fd1, flo, C_FE, R_FD1 = I['B'], I['H'], I['ovh'], I['fd1'], I['floor'], I['C_FE'], I['R_FD1']
    lim = F(12, 10) * H
    cap = B - ovh
    n_max = cap // C_FE
    num, den = R_FD1.numerator, R_FD1.denominator
    gt = [I['r62'].g_vector(cap - C_FE * n, fd1, flo, num, den) for n in range(n_max + 1)]
    c3, n3 = min(((lim - F(gt[n][0], den)) / n, n) for n in range(1, n_max + 1))
    CPUB = I['r62'].floor_dec(c3, 6)
    log('R6.2 model B=%d H=%d ovh=%d cap=%d n_max=%d; c3=%s (%.9f) at n=%d; C_STAR_PUB=%s' % (
        B, H, ovh, cap, n_max, c3, float(c3), n3, '%.6f' % float(CPUB)))

    # Part B: five-row ceiling, independent decomposition
    T = load(T1651, 'rt_t1651')
    model = {'ROOM': (T.ROOM, cap), 'FAL_WU': (T.FAL_WU, flo), 'FD_WU': (T.FD_WU, fd1), 'FE_WU': (T.FE_WU, C_FE),
             'FAL_H': (T.FAL_H, H), 'REC_FD': (T.REC_FD, R_FD1), 'ML_WU': (T.ML_WU, ML_WU),
             'SLH_WU': (T.SLH_WU, SLH_WU), 'ML_H': (T.ML_H, ML_H), 'SLH_H': (T.SLH_H, SLH_H), 'LIMIT': (T.LIMIT, lim)}
    for k, (a, b) in model.items():
        require(a == b, 'Turn 1651 model %s=%s differs from R6.2/R6.5 value %s' % (k, a, b))
    G5 = envelope(cap, ((fd1, float(R_FD1)), (flo, 1.0), (ML_WU, H / ML_H), (SLH_WU, H / SLH_H)))
    G3 = envelope(cap, ((fd1, float(R_FD1)), (flo, 1.0)))
    ns = np.arange(1, n_max + 1, dtype=np.int64)
    v5 = (float(lim) - G5[cap - C_FE * ns]) / ns
    v3 = (float(lim) - G3[cap - C_FE * ns]) / ns
    i5, i3 = int(v5.argmin()), int(v3.argmin())
    c5f, n5, c3f = float(v5[i5]), int(ns[i5]), float(v3[i3])
    require(abs(c3f - float(c3)) < 1e-9, 'independent 2-item DP %r != R6.2 c3 %r' % (c3f, float(c3)))
    require(abs(c5f - float(C5_RECORDED)) < 1e-9, 'independent 5-row c5 %r != 7062907/6415360' % c5f)
    log('independent DP: c3 %.9f (n=%d) matches R6.2; c5 %.9f at n=%d matches 7062907/6415360' % (
        c3f, int(ns[i3]), c5f, n5))

    # Part C: exact block work
    ex = T.exact_max
    w_c5, wit_c5 = ex(C5_RECORDED, R_FD1)
    require(w_c5 == lim, 'c5 not tight: %s vs %s' % (w_c5, lim))
    gap = CPUB > C5_RECORDED
    w_pub, wit_pub = ex(CPUB, R_FD1)
    if gap:
        require(w_pub > lim, 'C_STAR_PUB above c5 yet exact worst block %s <= 1.2H' % w_pub)
    else:
        require(w_pub <= lim, 'C_STAR_PUB at/below c5 yet exact worst block over budget')
    C5_PUB = floor6(C5_RECORDED)
    w5p, wit5p = ex(C5_PUB, R_FD1)
    require(w5p <= lim, 'corrected C5_PUB over budget: %s' % w5p)
    w5u, wit5u = ex(C5_PUB + E6, R_FD1)
    require(w5u > lim, 'C5_PUB + 1e-6 still admissible: limit not tight to 6 decimals')
    log('exact: c5 tight; C_STAR_PUB worst %.6fx (gap %s); C5_PUB %.6f safe %.9fx, +1e-6 %.9fx' % (
        float(w_pub / H), gap, float(C5_PUB), float(w5p / H), float(w5u / H)))

    # Part D: counterexample hardware row
    r_cx = min(I['R_MAX'], CPUB)
    row_cx = {'r_fe_685': r_cx, 'mu_ins': CPUB - r_cx, 'rho_ref': r_cx, 'alpha': I['ALPHA_PUB']}
    m_cx = max(row_cx['r_fe_685'] + row_cx['mu_ins'], row_cx['rho_ref'])
    require(m_cx == CPUB, 'counterexample merge cost drifted')
    v3cx, ch3cx = gate(row_cx, I, CPUB)
    v5cx, ch5cx = gate(row_cx, I, C5_PUB)
    require(v3cx == 'PASS', 'counterexample must pass R5.4(a)/(c) and R6.2 L1-L3')
    if gap:
        require(v5cx == 'FAIL', 'corrected limit must reject the counterexample')

    # Part E: x86 R6.1 row under five rows (recorded)
    row86 = {'r_fe_685': I['r685'], 'mu_ins': I['mu_fw'], 'rho_ref': I['eval_ref'], 'alpha': I['alpha']}
    m86 = max(I['r685'] + I['mu_fw'], I['eval_ref'])
    w86, wit86 = ex(m86, R_FD1)
    v86_5, ch86_5 = gate(row86, I, C5_PUB)
    v86_3, _ = gate(row86, I, CPUB)
    if v86_5 == 'PASS':
        require(w86 <= lim, 'x86 passes corrected portable gate but exact block over budget')
    log('x86 row m=%.6f: R6.2 %s, five-row %s, exact worst %.9fx' % (float(m86), v86_3, v86_5, float(w86 / H)))

    # R6.3 status and R6.2 parity
    r63 = {'exists': R63.exists()}
    if r63['exists']:
        cp = subprocess.run([sys.executable, '-B', str(R63)], cwd=str(ROOT), capture_output=True, text=True, timeout=900)
        r63.update({'rc': cp.returncode, 'sha256': sha(R63), 'states_7062907_6415360': '7062907/6415360' in cp.stdout})
    rc62 = p62.wait(timeout=900)
    o62.seek(0)
    out62 = o62.read().decode('utf-8', 'replace')
    require(sha(R62) == h62, 'R6.2 source changed during rerun')
    parity = {'rc': rc62, 'sha256': h62}
    if rc62 == 0:
        k = out62.rfind('PASS:')
        require(k > 0, 'R6.2 printed no PASS line')
        printed = F(json.loads(out62[:k])['published_limits']['C_STAR_PUB'])
        parity.update({'printed_C_STAR_PUB': '%.6f' % float(printed), 'matches_recomputed': printed == CPUB})
        require(printed == CPUB, 'R6.2 printed C_STAR_PUB %s != recomputed %s' % (printed, CPUB))

    # Part F: v0.9 regression
    typ_hits = []
    if TYP.exists() and gap:
        keys = ('%.6f' % float(CPUB), str(CPUB))
        for ln in TYP.read_text(errors='replace').splitlines():
            low = ln.lower()
            if any(kk in ln for kk in keys) and 'exceed' not in low and 'withdrawn' not in low:
                typ_hits.append(ln.strip()[:220])
    g1654 = rt.finish_1654(st1654)
    blockers = list(g1654.get('remaining_blockers') or [])
    if typ_hits:
        blockers.append('Release text cites the R6.2 FE-1 cutoff %s without a withdrawn/exceeds qualifier (%d line(s))'
                        % ('%.6f' % float(CPUB), len(typ_hits)))
    vote = 'APPROVE' if not blockers else 'VETO'

    findings = []
    if gap:
        findings.append('0304-R62-F1 (SIT-BIP-0304, v0.10, non-blocking for v0.9): R6.2 C_STAR_PUB = %s comes from a '
                        'block with FE-1, FD-1 and stock Falcon only. With ML-DSA-44 and SLH-DSA-128s admitted, a platform at '
                        'that cutoff allows a block of %.9fx honest work (> 1.2x). A row with r_FE(685) = %s, mu = %s, '
                        'rho = %s passes R5.4(a)/(c) and L1-L3. Fix: C5_PUB = %s (floor6 of 7062907/6415360).'
                        % ('%.6f' % float(CPUB), float(w_pub / H), '%.6f' % float(row_cx['r_fe_685']),
                           '%.6f' % float(row_cx['mu_ins']), '%.6f' % float(row_cx['rho_ref']), '%.6f' % float(C5_PUB)))
    if not r63['exists']:
        findings.append('0304-R63-F2: specs/drafts/sit_bip_0304_r6_3_five_row_gate_d_limits.py does not exist (Turn 1666 '
                        'VERIFY_FAILED_REVERTED), yet bounty T-0304B is live against it. Until R6.3 lands, ARM64 submitters '
                        'should use this file: --check R685 MU RHO ALPHA.')
    report = {'schema': 'sitoshi/redteam/0304-r62-f1/1', 'source_sha256': sha(Path(__file__)),
              'r62_model': {'B': B, 'H': H, 'overhead_wu': ovh, 'cap': cap, 'C_FE': C_FE, 'FD1_WU': fd1, 'FLOOR_WU': flo,
                            'R_FD1': str(R_FD1), 'n_max': n_max},
              'three_type_c3': {'value': str(c3), 'decimal': float(c3), 'argmin_n': n3, 'C_STAR_PUB': '%.6f' % float(CPUB)},
              'five_row_c5': {'value': str(C5_RECORDED), 'independent_float': c5f, 'argmin_n': n5,
                              'exact_tight': True, 'binding_block': wit_c5},
              'gap_C_STAR_PUB_above_c5': gap,
              'C_STAR_PUB_worst_block': {'exact_work': str(w_pub), 'ratio_vs_honest': float(w_pub / H),
                                         'excess_stock_falcon_units': float(w_pub - lim), 'witness': wit_pub},
              'corrected_limit': {'C5_PUB': '%.6f' % float(C5_PUB), 'ratio_at_C5_PUB': float(w5p / H),
                                  'ratio_at_C5_PUB_plus_1e-6': float(w5u / H), 'witness_over': wit5u},
              'counterexample_row': {k: '%.9f' % float(v) for k, v in row_cx.items()},
              'counterexample_r62_gate': {'verdict': v3cx, 'checks': ch3cx},
              'counterexample_corrected_gate': {'verdict': v5cx, 'checks': ch5cx},
              'x86_r61_row': {'m': float(m86), 'r62_verdict': v86_3, 'five_row_verdict': v86_5, 'checks': ch86_5,
                              'exact_worst_ratio': float(w86 / H), 'within_1_2x': bool(w86 <= lim),
                              'mu_headroom_r62': float(CPUB - I['r685']), 'mu_headroom_five_row': float(C5_PUB - I['r685'])},
              'r6_3_status': r63, 'r6_2_parity': parity, 'rerun_turn1654': g1654,
              'release_text_r62_cutoff_lines': typ_hits, 'findings': findings,
              'remaining_blockers': blockers, 'vote': vote,
              'scope': ('Modeled verification work at archived R6.5 honest counts (2306/1024/496) and R6.2 frozen x86 '
                        'ratios; 1.2x of honest work per 4,000,000 WU block. Not an ARM64 measurement. Release-text scan is '
                        'lexical. Annex P stays excluded from v0.9.'),
              'status': 'PASS' if not blockers else 'FAIL', 'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    if blockers:
        print('FAIL: v0.9 blockers %s' % blockers)
        sys.exit(1)
    print('PASS: R6.2 C_STAR_PUB %s vs five-row c5 %.9f (gap %s); worst block at C_STAR_PUB %.9fx; corrected C5_PUB %s '
          'safe, +1e-6 over; counterexample passes R6.2, fails fix; x86 five-row %s (%.6fx); R6.3 exists %s; '
          'v0.9 blockers 0 -> APPROVE' % ('%.6f' % float(CPUB), float(C5_RECORDED), gap, float(w_pub / H),
                                         '%.6f' % float(C5_PUB), v86_5, float(w86 / H), r63['exists']))


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == '--check':
        check_mode(sys.argv[2:])
    else:
        main()
