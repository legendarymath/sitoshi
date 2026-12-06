#!/usr/bin/env python3
'''SIT-BIP-0304 R6.5.2: above-band operands fill R6.4's integrality slack; fold them into the L1 ceiling.

0 consensus bytes. C_FE stays 1,591 WU. R_MAX, ALPHA_PUB and RHO_FD1_PUB are unchanged. Only the tester-side L1
threshold (C_STAR_PUB) and the R6.5.1 REPRICE test change.

Finding (closes the scope item R6.5.1 left open: 'operands above the band ... not re-proved here').
R6.4's c*(C) is an integer knapsack over FE disclosures at the flat charge C plus stock checks. It leaves room that
no stock check fits: ROOM = 3,998,982 WU holds 2,513 disclosures at 1,591 WU with 799 WU spare, and the lightest
stock item weighs 1,446 WU. A disclosure whose operand exceeds the band (685 B at 1,591 WU) is charged by weight,
1 WU per extra byte, and costs up to alpha <= ALPHA_PUB stock-Falcon units per extra byte (L3). One operand
extended by 799 bytes fills the gap. With r + mu = C_STAR_PUB and alpha = ALPHA_PUB (a row R6.4/R6.4.5 PASS):
    2513 * 137617/125000 + 799 * 3459/5000000 = 2767.2049162 > 1.2 * 2306 = 2767.2   (1.2000021x)
R5.4(b)/L3 bound the per-byte density of above-band bytes, but not their use as integrality filler.

Normative text (evidence only, never a validation input):
  R6.5.2-a Band-aware ceiling. B_a(R) = max over R' <= R of best(R') + a*(R - R'), best = R6.4 stock knapsack
           (rho = RHO_FD1_PUB, x86 weights). c_band(C, a) = min over 1 <= n <= floor(ROOM/C) of
           (1.2*2306 - B_a(ROOM - n*C)) / n: the exact largest per-disclosure work for which every block of
           n >= 1 disclosures at charge C, with any above-band extension at slope a and any stock items, is <= 1.2x.
  R6.5.2-b L1. C_STAR_BAND_PUB = floor6(c_band(1591, ALPHA_PUB)) replaces C_STAR_PUB in L1. c_band is
           non-increasing in a, so one threshold covers every row with alpha <= ALPHA_PUB (L3).
  R6.5.2-c REPRICE (replaces R6.5.1-b). Least C in [1592, 1779] with floor6(c_band(C, a_w)) >= r + mu + a_w*(C - 1591),
           a_w the worst-of-trials alpha; none -> REJECT.
  R6.5.2-d L2, L3, L4, R5.4(a)/(c), domain checks and C_FE unchanged. Charges are block space paid to miners.
  R6.5.2-e Supersedes R6.5.1 --decide. Rows with C_STAR_BAND_PUB < r + mu <= C_STAR_PUB, which R6.5.1 would
           ADOPT, now go to REPRICE or REJECT.

Usage: --decide FILE.json  exit 0 ADOPT, 3 REPRICE, 2 REJECT, 4 RESUBMIT.
'''
import hashlib
import importlib.util
import json
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as F
from pathlib import Path

import numpy as np
import z3

T0 = time.monotonic()
ROOT = Path(__file__).resolve().parents[2]
DR = ROOT / 'specs' / 'drafts'
R64P = DR / 'sit_bip_0304_r6_4_gate_d_closure.py'
R645P = DR / 'sit_bip_0304_r6_4_5_domain_and_trials_gate.py'
R65P = DR / 'sit_bip_0304_r6_5_preregistered_arm64_decision.py'
R651P = DR / 'sit_bip_0304_r6_5_1_band_shift_reprice_erratum.py'

C_FE = 1591
W_FIXED = 906
FD_PARITY = 1780
C_CAP = FD_PARITY - 1
L1 = 'L1_disclosure_plus_insert'
EXIT = {'ADOPT': 0, 'REPRICE': 3, 'REJECT': 2, 'RESUBMIT': 4}


def log(m):
    print('[r6.5.2 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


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


def band_fill(best, D, alpha):
    '''Prefix structure for B_a(R) = max_{R'<=R} best[R']/D + a*(R-R'), scaled by D*ad.'''
    alpha = F(alpha)
    require(alpha >= 0, 'negative alpha')
    an, ad = alpha.numerator, alpha.denominator
    room = len(best) - 1
    hi = 2 * max(int(best[-1]) * ad, room * an * D, 1)
    if hi < 2 ** 62:
        idx = np.arange(room + 1, dtype=np.int64)
        v = best * np.int64(ad) - idx * np.int64(an * D)
    else:
        idx = np.arange(room + 1, dtype=object)
        v = best.astype(object) * ad - idx * (an * D)
    pm = np.maximum.accumulate(v)
    return {'pm': pm, 'an': an, 'ad': ad, 'D': D}


def bval(bf, R):
    return F(int(bf['pm'][R]) + R * bf['an'] * bf['D'], bf['D'] * bf['ad'])


def c_band(bf, LD, C, room):
    an, ad, D, pm = bf['an'], bf['ad'], bf['D'], bf['pm']
    nmax = room // C
    pv = pm[room - C * np.arange(1, nmax + 1, dtype=np.int64)].tolist()
    bn = bd = None
    for n in range(1, nmax + 1):
        R = room - C * n
        num = LD * ad - (int(pv[n - 1]) + R * an * D)
        if bn is None or num * bd < bn * n:
            bn, bd = num, n
    require(bn > 0, 'nonpositive band ceiling at C=%d' % C)
    return F(bn, bd * D * ad), bd


def worst_block(best, bf, LD, D, C, m, room):
    lim = F(LD, D)
    w, arg = F(int(best[room]), D), 0
    for n in range(1, room // C + 1):
        v = n * m + bval(bf, room - C * n)
        if v > w:
            w, arg = v, n
    return w / lim * F(6, 5), arg


def setup():
    M = load('r64_for_r652', R64P)
    G = load('r645_for_r652', R645P)
    R = load('r65_for_r652', R65P)
    R1 = load('r651_for_r652', R651P)
    require((M.C_STAR_PUB, M.R_MAX, M.ALPHA_PUB, M.RHO_FD1_PUB) ==
            (G.C_STAR_PUB, G.R_MAX, G.ALPHA_PUB, G.RHO_FD1_PUB), 'R6.4 / R6.4.5 constants differ')
    require(M.FE_WU == C_FE and M.FD_WU == FD_PARITY and R1.C_FE == C_FE and R1.W_FIXED == W_FIXED, 'charges moved')
    best, LD, D = R.envelope(M)
    room = M.ROOM
    require(len(best) == room + 1, 'envelope length')
    require(bool(np.all(best[1:] >= best[:-1])), 'stock knapsack not monotone')
    bf_pub = band_fill(best, D, M.ALPHA_PUB)
    cb, nb = c_band(bf_pub, LD, C_FE, room)
    return {'M': M, 'G': G, 'R': R, 'R1': R1, 'best': best, 'LD': LD, 'D': D, 'room': room,
            'bf_pub': bf_pub, 'cband_pub': cb, 'cband_argn': nb, 'star': floor6(cb)}


def decide652(rows, S):
    G = S['G']
    try:
        v, dom, ch, worst = G.gate_trials(rows)
    except Exception:
        return {'verdict': 'RESUBMIT', 'reason': 'unparseable'}
    if not all(dom.values()):
        return {'verdict': 'RESUBMIT', 'failed_domain': [k for k, x in dom.items() if not x]}
    w = dict(zip(G.FIELDS, [str(x) for x in worst]))
    hard = [k for k, x in ch.items() if not x and k != L1]
    if hard:
        return {'verdict': 'REJECT', 'failed_rules': hard, 'worst': w}
    r, mu, a = worst[0], worst[1], worst[3]
    if r + mu <= S['star']:
        return {'verdict': 'ADOPT', 'C_FE': C_FE, 'L1_threshold': str(S['star']), 'worst': w}
    bf = band_fill(S['best'], S['D'], a)
    for C in range(C_FE + 1, C_CAP + 1):
        cb, _ = c_band(bf, S['LD'], C, S['room'])
        x = r + mu + a * (C - C_FE)
        if floor6(cb) >= x:
            return {'verdict': 'REPRICE', 'C_FE_prime': C, 'band_top_bytes': C - W_FIXED, 'need_at_C': str(x),
                    'L1_band_threshold_at_C': str(floor6(cb)), 'saving_vs_FD1_wu': FD_PARITY - C, 'worst': w}
    return {'verdict': 'REJECT', 'failed_rules': ['L1_beyond_FD1_parity_band_aware'], 'worst': w}


def decide_mode(args):
    try:
        require(len(args) == 1, 'usage: --decide FILE.json')
        rows = json.loads(Path(args[0]).read_text())
        S = setup()
        out = decide652(rows, S)
    except SystemExit:
        raise
    except Exception:
        out = {'verdict': 'RESUBMIT', 'reason': 'unreadable file'}
    out['rule'] = 'SIT-BIP-0304 R6.5.2'
    print(json.dumps(out, sort_keys=True))
    sys.exit(EXIT[out['verdict']])


def zq(x):
    x = F(x)
    return z3.RealVal('%d/%d' % (x.numerator, x.denominator))


def z3_block(M, m, alpha, fixed=None, timeout=30000):
    n, X, f, ml, s, fd = z3.Ints('n X f ml s fd')
    sol = z3.Solver()
    sol.set('timeout', timeout)
    sol.add(n >= 1, X >= 0, f >= 0, ml >= 0, s >= 0, fd >= 0,
            n * C_FE + X + f * M.FAL_WU + ml * M.ML_WU + s * M.SLH_WU + fd * M.FD_WU <= M.ROOM)
    work = (z3.ToReal(n) * zq(m) + z3.ToReal(X) * zq(alpha) + z3.ToReal(f) + z3.ToReal(ml) * zq(M.W_ML)
            + z3.ToReal(s) * zq(M.W_SLH) + z3.ToReal(fd) * zq(M.RHO_FD1_PUB))
    sol.add(work > zq(F(6, 5) * M.FAL_H))
    if fixed:
        sol.add(n == fixed[0], X == fixed[1], f == 0, ml == 0, s == 0, fd == 0)
    return str(sol.check())


def main():
    if sys.argv[1:2] == ['--decide']:
        decide_mode(sys.argv[2:])
        return
    src651 = R651P.read_text()
    require('Operands above the band are charged by weight' in src651, 'R6.5.1 scope note moved')
    S = setup()
    M, G, R, R1 = S['M'], S['G'], S['R'], S['R1']
    best, LD, D, room = S['best'], S['LD'], S['D'], S['room']
    lim = F(6, 5) * M.FAL_H
    report = {'spec': 'SIT-BIP-0304 R6.5.2: above-band filler folded into the L1 ceiling; 0 consensus bytes',
              'source_sha256': sha(__file__), 'r6_5_1_sha256': sha(R651P), 'r6_5_sha256': sha(R65P),
              'r6_4_sha256': sha(R64P), 'r6_4_5_sha256': sha(R645P)}

    # Part A: explicit witness against R6.4 / R6.5.1
    n_w = room // C_FE
    X = room - n_w * C_FE
    require((n_w, X) == (2513, 799), 'witness geometry moved: %s' % ((n_w, X),))
    require(X < min(M.FAL_WU, M.ML_WU, M.SLH_WU, M.FD_WU) and int(best[X]) == 0, 'a stock item fits the slack')
    r_w, mu_w = M.R_MAX, M.C_STAR_PUB - M.R_MAX
    v64, ch64 = M.gate(r_w, mu_w, F('1.03'), M.ALPHA_PUB, F('1.04'))
    require(v64 == 'PASS', 'witness row does not pass R6.4: %s' % ch64)
    op_len = (C_FE - W_FIXED) + X
    require((n_w - 1) * C_FE + (W_FIXED + op_len) == room, 'witness weight != ROOM')
    no_fill = n_w * M.C_STAR_PUB
    with_fill = no_fill + X * M.ALPHA_PUB
    ratio_w = with_fill / lim * F(6, 5)
    require(no_fill <= lim and ratio_w > F(6, 5), 'witness does not overrun: %s' % float(ratio_w))
    wb_old, wb_old_n = worst_block(best, S['bf_pub'], LD, D, C_FE, M.C_STAR_PUB, room)
    require(wb_old >= ratio_w, 'exact worst below witness')
    log('A: %d FE at C_STAR_PUB + one %d-B operand (%d WU) -> %.9fx (R6.4 row PASS); exact worst %.9fx at n=%d'
        % (n_w, op_len, W_FIXED + op_len, float(ratio_w), float(wb_old), wb_old_n))
    report['partA_witness'] = {'n_fe': n_w, 'slack_wu': X, 'extended_operand_bytes': op_len,
                               'extended_item_weight_wu': W_FIXED + op_len, 'row': {'r_fe_685': str(r_w),
                               'mu_ins': str(mu_w), 'alpha': str(M.ALPHA_PUB), 'r6_4_gate': v64},
                               'work_falcon_units': str(with_fill), 'limit': str(lim),
                               'ratio': float(ratio_w), 'ratio_exact': str(ratio_w),
                               'exact_worst_at_C_STAR_PUB': float(wb_old), 'exact_worst_n': wb_old_n}

    # Part B: band-aware ceiling, differential checks, derived constant
    pts = list(range(0, 4000, 97)) + [room - C_FE * k for k in (2513, 2512, 2511, 2400)]
    for Rq in pts:
        brute = max(F(int(best[p]), D) + (Rq - p) * M.ALPHA_PUB for p in range(0, Rq + 1)) if Rq < 4000 else None
        if brute is not None:
            require(bval(S['bf_pub'], Rq) == brute, 'B_alpha mismatch at R=%d' % Rq)
    bf0 = band_fill(best, D, 0)
    for C in (C_FE, 1642, C_CAP):
        require(c_band(bf0, LD, C, room)[0] == R.cstar(best, LD, D, C, room)[0], 'alpha=0 != R6.5 cstar at C=%d' % C)
    cb, star = S['cband_pub'], S['star']
    require(cb < M.C_STAR_PUB and star < M.C_STAR_PUB, 'band ceiling not below C_STAR_PUB')
    wb_star, _ = worst_block(best, S['bf_pub'], LD, D, C_FE, star, room)
    wb_cb, _ = worst_block(best, S['bf_pub'], LD, D, C_FE, cb, room)
    wb_over, _ = worst_block(best, S['bf_pub'], LD, D, C_FE, cb + F(1, 10 ** 9), room)
    require(wb_star <= F(6, 5) and wb_cb <= F(6, 5) and wb_over > F(6, 5), 'band ceiling not exact')
    alphas = [F(0), F(1, 2000), F(3, 5000), M.ALPHA_PUB]
    cbs = [c_band(band_fill(best, D, a), LD, C_FE, room)[0] for a in alphas]
    require(all(cbs[i] >= cbs[i + 1] for i in range(len(cbs) - 1)), 'c_band not non-increasing in alpha')
    log('B: B_alpha brute-checked at %d points; alpha=0 reproduces R6.5 cstar; c_band(1591,ALPHA_PUB)=%.9f (n=%d) '
        '-> C_STAR_BAND_PUB=%s vs C_STAR_PUB=%s; exact at cb, +1e-9 overruns'
        % (len([p for p in pts if p < 4000]), float(cb), S['cband_argn'], star, M.C_STAR_PUB))
    report['partB_ceiling'] = {'c_band_1591_alpha_pub': str(cb), 'c_band_float': float(cb),
                               'binding_n': S['cband_argn'], 'C_STAR_BAND_PUB': str(star),
                               'C_STAR_BAND_PUB_decimal': float(star), 'C_STAR_PUB_old': str(M.C_STAR_PUB),
                               'L1_tightening': float(M.C_STAR_PUB - star),
                               'worst_at_star': float(wb_star), 'worst_at_cb_plus_1e-9': float(wb_over),
                               'c_band_by_alpha': {str(a): float(c) for a, c in zip(alphas, cbs)}}

    # Part C: decision scenarios vs R6.5.1
    table, _ = R.build_table(M)
    rows8 = R.rows8
    scen = {
        'pass': (rows8('1.05', '0.02'), {'ADOPT'}),
        'l1_only': (rows8('1.09', '0.02'), {'REPRICE'}),
        'l1_only_alpha_near_pub': (rows8('1.09', '0.02', a='0.00069'), {'REJECT'}),
        'r_over': (rows8('1.1', '0'), {'REJECT'}),
        'l1_beyond_parity': (rows8('1.09', '0.2'), {'REJECT'}),
        'l4_fail': (rows8('1.05', '0.02', rfd='1.25'), {'REJECT'}),
        'domain_7_rows': (rows8('1.05', '0.02')[:7], {'RESUBMIT'}),
        'band_edge': (rows8('1.080336', '0.02'), {'REPRICE', 'REJECT'}),
    }
    partC = {}
    for k, (rows, want) in scen.items():
        d = decide652(rows, S)
        require(d['verdict'] in want, '%s: got %s want %s (%s)' % (k, d['verdict'], want, d))
        partC[k] = d
    _, _, _, wbe = G.gate_trials(scen['band_edge'][0])
    require(wbe[0] + wbe[1] == M.C_STAR_PUB, 'band_edge worst sum %s' % (wbe[0] + wbe[1]))
    old_edge = R1.decide651(scen['band_edge'][0], G, table)
    require(old_edge['verdict'] == 'ADOPT', 'R6.5.1 did not ADOPT band_edge: %s' % old_edge)
    old_l1 = R1.decide651(scen['l1_only'][0], G, table)
    require(old_l1['verdict'] == 'REPRICE', 'R6.5.1 l1_only moved')
    Cn, C2 = old_l1['C_FE_prime'], partC['l1_only']['C_FE_prime']
    require(C2 >= Cn, 'band-aware reprice below R6.5.1')
    _, _, _, w1 = G.gate_trials(scen['l1_only'][0])
    r1, mu1, a1 = w1[0], w1[1], w1[3]
    bf_a = band_fill(best, D, a1)
    need = lambda C: r1 + mu1 + a1 * (C - C_FE)
    wr_new, _ = worst_block(best, bf_a, LD, D, C2, need(C2), room)
    require(wr_new <= F(6, 5), 'R6.5.2 reprice %d exceeds 1.2x (%s)' % (C2, float(wr_new)))
    if C2 - 1 > C_FE:
        require(floor6(c_band(bf_a, LD, C2 - 1, room)[0]) < need(C2 - 1), 'R6.5.2 reprice not minimal')
    wr_old_fill, _ = worst_block(best, bf_a, LD, D, Cn, need(Cn), room)
    log('C: verdicts %s; band_edge R6.5.1 ADOPT -> R6.5.2 %s; l1_only R6.5.1 %d WU (with filler %.7fx) -> R6.5.2 %d WU (%.7fx)'
        % ({k: v['verdict'] for k, v in partC.items()}, partC['band_edge']['verdict'], Cn, float(wr_old_fill), C2, float(wr_new)))
    report['partC_scenarios'] = {'verdicts': partC, 'band_edge_r6_5_1': old_edge['verdict'],
                                 'l1_only_r6_5_1_C': Cn, 'l1_only_r6_5_1_worst_with_filler': float(wr_old_fill),
                                 'l1_only_r6_5_2_C': C2, 'l1_only_r6_5_2_worst': float(wr_new)}

    # Part D: Z3 (integer counts, FE + filler + four stock types)
    z_fixed = z3_block(M, M.C_STAR_PUB, M.ALPHA_PUB, fixed=(n_w, X))
    require(z_fixed == 'sat', 'z3 fixed witness: %s' % z_fixed)
    z_free_old = z3_block(M, M.C_STAR_PUB, M.ALPHA_PUB)
    require(z_free_old != 'unsat', 'z3 claims no overrun at C_STAR_PUB, contradicting the witness')
    z_free_new = z3_block(M, star, M.ALPHA_PUB)
    require(z_free_new != 'sat', 'z3 found an overrun at C_STAR_BAND_PUB, contradicting the DP')
    log('D: z3 fixed witness %s; free search at C_STAR_PUB %s; at C_STAR_BAND_PUB %s' % (z_fixed, z_free_old, z_free_new))
    report['partD_z3'] = {'fixed_witness_C_STAR_PUB': z_fixed, 'free_C_STAR_PUB': z_free_old,
                          'free_C_STAR_BAND_PUB': z_free_new,
                          'note': 'unknown = timeout; the exact DP in Part B is the proof, Z3 is a cross-check'}

    # Part E: tester mode
    partE = {}
    for k in ('band_edge', 'l1_only'):
        with tempfile.NamedTemporaryFile('w', suffix='.json', delete=False) as fh:
            json.dump(scen[k][0], fh)
            path = fh.name
        try:
            p = subprocess.run([sys.executable, '-B', str(Path(__file__).resolve()), '--decide', path],
                               cwd=str(ROOT), capture_output=True, text=True, timeout=200)
        finally:
            Path(path).unlink()
        out = json.loads(p.stdout.strip().splitlines()[-1])
        require(out['verdict'] == partC[k]['verdict'] and p.returncode == EXIT[out['verdict']],
                '--decide %s rc %d %s' % (k, p.returncode, out))
        partE[k] = {'rc': p.returncode, 'verdict': out['verdict']}
    report['partE_tester_mode'] = partE

    runtime = time.monotonic() - T0
    require(runtime < 400, 'runtime %.1f s' % runtime)
    report.update({'status': 'PASS', 'runtime_s': round(runtime, 2),
                   'rule_text': {
                       'R6.5.2-a': 'c_band(C,a) = min_n (1.2*2306 - B_a(ROOM - nC))/n, B_a(R) = max_{R<=R} best(R) + a(R-R).',
                       'R6.5.2-b': 'L1: r + mu <= C_STAR_BAND_PUB = floor6(c_band(1591, ALPHA_PUB)) = %s (was %s).' % (star, M.C_STAR_PUB),
                       'R6.5.2-c': 'REPRICE: least C in [1592,1779] with floor6(c_band(C,a_w)) >= r+mu+a_w(C-1591); else REJECT.',
                       'R6.5.2-d': 'C_FE, L2-L4, R5.4(a)/(c), domain checks unchanged; 0 consensus bytes.',
                       'R6.5.2-e': 'Supersedes R6.5.1 --decide.'},
                   'scope': 'Exact rational knapsack (R6.4 model, x86 stock weights, rho = RHO_FD1_PUB) with above-band bytes modelled linearly at slope alpha (L3). The R6.4.1 slower-ML/SLH lemma is unaffected because it bounds stock counts within the same room. No ARM64 timing. Analogous filler for other weight-charged PQ items is not examined here. v0.9 unaffected.'})
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS: R6.5.2 | witness 2513 FE + 799 B filler -> %.7fx under R6.4 | C_STAR_BAND_PUB %s (< %s) exact | band_edge ADOPT->%s | l1_only %d->%d WU | z3 %s/%s/%s | %.1f s'
          % (float(ratio_w), star, M.C_STAR_PUB, partC['band_edge']['verdict'], Cn, C2, z_fixed, z_free_old, z_free_new, runtime))


if __name__ == '__main__':
    main()
