#!/usr/bin/env python3
'''SIT-BIP-0304 R6.5.1: the REPRICE branch must charge for the wider flat band (erratum to R6.5-c).

0 consensus bytes. C_FE stays 1,591 WU unless the corrected R6.5-c triggers before activation. C_STAR_PUB,
R_MAX, ALPHA_PUB and RHO_FD1_PUB are unchanged from R6.4 / R6.4.5.

Defect in R6.5-c. R5 defines the flat-charge band of an FE-1 disclosure as L_TOP = C_FE - 906 bytes
(disclosure weight = 906 + operand bytes, charged max(weight, C_FE)). If C_FE is raised to C, any operand of up
to L(C) = C - 906 bytes is charged the flat C WU. R6.5-c compared c*(C) with r_FE(685) + mu_ins, the work at
the OLD band top. At the new band top the work is r_FE(685) + alpha*(C - 1591) + mu_ins, where alpha is the
platform's per-byte slope (L3, stock-Falcon units per byte).

Normative text (evidence only, never a validation input):
  R6.5.1-a Band shift. At charge C the judged disclosure work is r + mu + alpha*(C - 1591), using the
           column-wise worst (r, mu, alpha) of the R6.4.5 trial set.
  R6.5.1-b Corrected R6.5-c. If a platform fails only L1, C_FE' = least integer C in [1592, 1779] with
           floor6(c*(C)) >= r + mu + alpha*(C - 1591), c*(C) the R6.4 exact knapsack ceiling. If none exists,
           FE-1 is REJECTED (no cheaper than FD-1 parity). Over several platforms take the max C_FE'.
  R6.5.1-c Fixed constants are conservative. RHO_FD1_PUB: c*(C, rho) is non-increasing in rho and the
           stock-only block does not depend on C. ALPHA_PUB = floor9(1/K) and K is upstream of C_FE in R5
           (C_FE = ceil(1.1 K)), so it does not move. L2: references carry no operand, so raising C only adds
           charge, and c*(C) >= c*(1591) >= C_STAR_PUB. R5.4(a): 1591*ALPHA_PUB >= 1.1, so
           r_FE(L(C)) <= C*ALPHA_PUB <= C/K for every C in range.
  R6.5.1-d Scope of alpha. The alpha in a T-0304D row must come from a panel whose operands reach at least
           L(C_FE'); a REPRICE row with a shorter alpha panel is RESUBMIT. Operands above the band are charged
           by weight and stay covered by R5.4(b)/L3, unchanged from R6.4.
  R6.5.1-e Supersedes R6.5 --decide. Charges are block space paid to miners, not a burn.

Usage: --decide FILE.json  (>= 8 rows of 5 strings) exit 0 ADOPT, 3 REPRICE, 2 REJECT, 4 RESUBMIT.
'''
import hashlib
import importlib.util
import json
import math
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
R5P = DR / 'sit_bip_0304_r5_per_check_charge_gate.py'
R64 = DR / 'sit_bip_0304_r6_4_gate_d_closure.py'
R645 = DR / 'sit_bip_0304_r6_4_5_domain_and_trials_gate.py'
R65 = DR / 'sit_bip_0304_r6_5_preregistered_arm64_decision.py'

C_FE = 1591
W_FIXED = 906
FD_PARITY = 1780
C_CAP = FD_PARITY - 1
EXIT = {'ADOPT': 0, 'REPRICE': 3, 'REJECT': 2, 'RESUBMIT': 4}


def log(m):
    print('[r6.5.1 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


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


def envelope_rho(M, rho):
    vals = [rho, F(1), M.W_ML, M.W_SLH]
    limit = F(6, 5) * M.FAL_H
    D = 1
    for v in vals + [limit]:
        D = math.lcm(D, v.denominator)
    LDf = limit * D
    require(LDf.denominator == 1, 'limit not integral')
    LD = int(LDf)
    best = np.zeros(M.ROOM + 1, dtype=np.int64)
    for w, v in zip((M.FD_WU, M.FAL_WU, M.ML_WU, M.SLH_WU), vals):
        vd = v * D
        require(vd.denominator == 1, 'item not integral')
        work, cost = int(vd), w
        while cost <= M.ROOM:
            np.maximum(best[cost:], best[:-cost] + work, out=best[cost:])
            cost *= 2
            work *= 2
    require(int(best[M.ROOM]) <= LD, 'stock-only block exceeds 1.2x at rho=%s' % rho)
    return best, LD, D


def worst_ratio(best, LD, D, C, m, room):
    lim = F(LD, D)
    w = F(int(best[room]), D)
    for n in range(1, room // C + 1):
        v = n * m + F(int(best[room - C * n]), D)
        if v > w:
            w = v
    return w / lim * F(6, 5)


def need(r, mu, a, C):
    return r + mu + a * (C - C_FE)


def decide651(rows, G, table):
    try:
        v, dom, ch, worst = G.gate_trials(rows)
    except Exception:
        return {'verdict': 'RESUBMIT', 'reason': 'unparseable'}
    if not all(dom.values()):
        return {'verdict': 'RESUBMIT', 'failed_domain': [k for k, x in dom.items() if not x]}
    w = dict(zip(G.FIELDS, [str(x) for x in worst]))
    if v == 'PASS':
        return {'verdict': 'ADOPT', 'C_FE': C_FE, 'worst': w}
    hard = [k for k, x in ch.items() if not x and k != 'L1_disclosure_plus_insert']
    if hard:
        return {'verdict': 'REJECT', 'failed_rules': hard, 'worst': w}
    r, mu, a = worst[0], worst[1], worst[3]
    for C in range(C_FE + 1, C_CAP + 1):
        x = need(r, mu, a, C)
        if floor6(table[C]) >= x:
            return {'verdict': 'REPRICE', 'C_FE_prime': C, 'band_top_bytes': C - W_FIXED,
                    'need_at_C': str(x), 'L1_threshold_at_C': str(floor6(table[C])),
                    'saving_vs_FD1_wu': FD_PARITY - C, 'worst': w}
    return {'verdict': 'REJECT', 'failed_rules': ['L1_beyond_FD1_parity_after_band_shift'],
            'need_at_1779': str(need(r, mu, a, C_CAP)), 'worst': w}


def decide_mode(args):
    try:
        require(len(args) == 1, 'usage: --decide FILE.json')
        rows = json.loads(Path(args[0]).read_text())
        M = load('r64_for_r651', R64)
        G = load('r645_for_r651', R645)
        R = load('r65_for_r651', R65)
        table, _ = R.build_table(M)
        out = decide651(rows, G, table)
    except SystemExit:
        raise
    except Exception:
        out = {'verdict': 'RESUBMIT', 'reason': 'unreadable file'}
    out['rule'] = 'SIT-BIP-0304 R6.5.1'
    print(json.dumps(out, sort_keys=True))
    sys.exit(EXIT[out['verdict']])


def main():
    if sys.argv[1:2] == ['--decide']:
        decide_mode(sys.argv[2:])
        return
    src5 = R5P.read_text()
    require('L_TOP = C_FE - 906 = 685' in src5 and 'L_TOP = C_FE - W_FIXED' in src5,
            'R5 band definition moved (L_TOP = C_FE - W_FIXED, W_FIXED = 906)')
    require('ceil_frac(R_MAX * K) == C_FE' in src5, 'R5 no longer derives C_FE from K')
    M = load('r64_for_r651', R64)
    G = load('r645_for_r651', R645)
    R = load('r65_for_r651', R65)
    require((M.C_STAR_PUB, M.R_MAX, M.ALPHA_PUB, M.RHO_FD1_PUB) ==
            (G.C_STAR_PUB, G.R_MAX, G.ALPHA_PUB, G.RHO_FD1_PUB), 'R6.4 / R6.4.5 constants differ')
    require(M.FE_WU == C_FE and M.FD_WU == FD_PARITY and R.C_FE == C_FE, 'charges moved')
    report = {'spec': 'SIT-BIP-0304 R6.5.1: band-shift erratum to R6.5-c; 0 consensus bytes',
              'source_sha256': sha(__file__), 'r6_5_sha256': sha(R65), 'r6_4_sha256': sha(R64),
              'r6_4_5_sha256': sha(R645), 'r5_sha256': sha(R5P)}

    # Part A: c*(C) table (R6.5 code path) and how much relief repricing can give at each slope
    table, argn = R.build_table(M)
    c0 = floor6(table[C_FE])
    require(c0 == M.C_STAR_PUB, 'floor6(c*(1591)) %s != C_STAR_PUB' % c0)
    slope_avg = (table[C_CAP] - table[C_FE]) / (C_CAP - C_FE)
    alpha_useful = max((floor6(table[C]) - M.C_STAR_PUB) / (C - C_FE) for C in range(C_FE + 1, C_CAP + 1))
    relief_pub = max(floor6(table[C]) - M.ALPHA_PUB * (C - C_FE) for C in range(C_FE + 1, C_CAP + 1)) - M.C_STAR_PUB
    grid = {}
    for a in ('0', '0.0002', '0.0004', '0.0005', '0.0006', str(M.ALPHA_PUB)):
        A = F(a)
        row = {}
        for x in ('1.105', '1.11', '1.12'):
            X = F(x)
            Cp = next((C for C in range(C_FE + 1, C_CAP + 1) if floor6(table[C]) >= X + A * (C - C_FE)), None)
            row[x] = Cp
        grid[a] = row
    log('A: c*(1591)=%s, avg slope %.7f/WU vs ALPHA_PUB %.7f; max useful alpha %.7f; relief at ALPHA_PUB %.6f'
        % (c0, float(slope_avg), float(M.ALPHA_PUB), float(alpha_useful), float(relief_pub)))
    report['partA'] = {'c_star_1591': str(c0), 'c_star_1779': str(floor6(table[C_CAP])),
                       'c_star_avg_slope_per_wu': float(slope_avg), 'alpha_pub': float(M.ALPHA_PUB),
                       'max_alpha_with_any_relief': float(alpha_useful),
                       'max_relief_at_alpha_pub': float(relief_pub),
                       'repricing_helps_at_alpha_pub': bool(relief_pub > 0),
                       'corrected_reprice_grid_alpha_x_to_C': grid}

    # Part B: scenarios, old R6.5 vs corrected R6.5.1, exact worst-block check
    best, LD, D = R.envelope(M)
    rows8 = R.rows8
    scen = {
        'pass': (rows8('1.05', '0.02'), 'ADOPT'),
        'l1_only': (rows8('1.09', '0.02'), 'REPRICE'),
        'l1_only_alpha0': (rows8('1.09', '0.02', a='0'), 'REPRICE'),
        'l1_only_alpha_near_pub': (rows8('1.09', '0.02', a='0.00069'), 'REJECT'),
        'r_over': (rows8('1.1', '0'), 'REJECT'),
        'l1_beyond_parity': (rows8('1.09', '0.2'), 'REJECT'),
        'l4_fail': (rows8('1.05', '0.02', rfd='1.25'), 'REJECT'),
        'domain_7_rows': (rows8('1.05', '0.02')[:7], 'RESUBMIT'),
    }
    partB = {}
    for k, (rows, want) in scen.items():
        d = decide651(rows, G, table)
        require(d['verdict'] == want, '%s: got %s want %s (%s)' % (k, d['verdict'], want, d))
        partB[k] = d
    old = R.decide(scen['l1_only'][0], G, table)
    require(old['verdict'] == 'REPRICE' and old['C_FE_prime'] == 1605, 'R6.5 l1_only no longer 1605: %s' % old)
    require(partB['l1_only_alpha0']['C_FE_prime'] == 1605, 'alpha=0 must reproduce R6.5 (1605)')
    _, _, _, worst = G.gate_trials(scen['l1_only'][0])
    r, mu, a = worst[0], worst[1], worst[3]
    Cn = partB['l1_only']['C_FE_prime']
    require(Cn > 1605, 'corrected reprice not above R6.5 value')
    require(floor6(table[Cn - 1]) < need(r, mu, a, Cn - 1), 'corrected reprice not minimal')
    m_new = need(r, mu, a, Cn)
    wr_new = worst_ratio(best, LD, D, Cn, m_new, M.ROOM)
    require(wr_new <= F(6, 5), 'corrected C_FE_prime %d exceeds 1.2x (%s)' % (Cn, float(wr_new)))
    m_old = need(r, mu, a, 1605)
    wr_old = worst_ratio(best, LD, D, 1605, m_old, M.ROOM)
    require(wr_old > F(6, 5), 'R6.5 1605 with band shift unexpectedly <= 1.2x (%s)' % float(wr_old))
    log('B: R6.5 l1_only 1605 WU -> worst block %.6fx with 699 B operands; corrected C_FE_prime=%d (band %d B) '
        '-> %.6fx; alpha~ALPHA_PUB -> REJECT' % (float(wr_old), Cn, Cn - W_FIXED, float(wr_new)))
    report['partB'] = {'scenarios': partB,
                       'r6_5_l1_only': {'C_FE_prime': 1605, 'band_top_bytes': 1605 - W_FIXED,
                                        'work_at_band_top': str(m_old), 'worst_block_ratio': float(wr_old),
                                        'exceeds_1_2': True},
                       'r6_5_1_l1_only': {'C_FE_prime': Cn, 'band_top_bytes': Cn - W_FIXED,
                                          'work_at_band_top': str(m_new), 'worst_block_ratio': float(wr_new),
                                          'extra_wu_vs_r6_5': Cn - 1605, 'saving_vs_FD1_wu': FD_PARITY - Cn}}

    # Part C: fixed constants are conservative
    mono_c = all(table[C] <= table[C + 1] for C in range(C_FE, C_CAP))
    require(mono_c, 'c*(C) not monotone in C')
    rho_chk = {}
    envs = {'1': envelope_rho(M, F(1)), '6/5': envelope_rho(M, F(6, 5))}
    for C in (C_FE, Cn, C_CAP):
        c_lo = R.cstar(*envs['1'], C, M.ROOM)[0]
        c_mid = R.cstar(*envs['6/5'], C, M.ROOM)[0]
        c_pub = table[C]
        require(c_lo >= c_mid >= c_pub, 'c* not non-increasing in rho at C=%d' % C)
        rho_chk[C] = [float(c_lo), float(c_mid), float(c_pub)]
    require(C_FE * M.ALPHA_PUB >= M.R_MAX, '1591*ALPHA_PUB < 1.1')
    rr, aa, cc = z3.Reals('r a C')
    s = z3.Solver()
    s.set('timeout', 20000)
    A = z3.RealVal(str(M.ALPHA_PUB))
    s.add(rr > 0, rr <= z3.RealVal('11/10'), aa >= 0, aa <= A, cc >= C_FE, cc <= C_CAP,
          rr + aa * (cc - C_FE) > cc * A)
    z_univ = str(s.check())
    require(z_univ == 'unsat', 'R5.4(a) carry-over lemma: %s' % z_univ)
    s2 = z3.Solver()
    s2.set('timeout', 20000)
    s2.add(rr > 0, rr <= C_FE * A + z3.RealVal('1/1000000'), aa >= 0, aa <= A, cc >= C_FE, cc <= C_CAP,
           rr + aa * (cc - C_FE) > cc * A)
    z_tight = str(s2.check())
    require(z_tight == 'sat', 'tightness control: %s' % z_tight)
    log('C: c*(C) monotone in C; non-increasing in rho at C=%s; R5.4(a) lemma %s, +1e-6 control %s'
        % (sorted(rho_chk), z_univ, z_tight))
    report['partC'] = {'c_star_monotone_in_C': mono_c, 'c_star_by_rho_1_6over5_pub': rho_chk,
                       '1591_x_ALPHA_PUB': str(C_FE * M.ALPHA_PUB), 'z3_r5_4a_carry_over': z_univ,
                       'z3_tightness_control': z_tight,
                       'L2_note': 'references carry no operand; c*(C) >= c*(1591) >= C_STAR_PUB keeps L2 conservative'}

    # Part D: tester mode
    partD = {}
    for k in ('l1_only', 'l1_only_alpha_near_pub'):
        with tempfile.NamedTemporaryFile('w', suffix='.json', delete=False) as fh:
            json.dump(scen[k][0], fh)
            path = fh.name
        try:
            p = subprocess.run([sys.executable, '-B', str(Path(__file__).resolve()), '--decide', path],
                               cwd=str(ROOT), capture_output=True, text=True, timeout=120)
        finally:
            Path(path).unlink()
        out = json.loads(p.stdout.strip().splitlines()[-1])
        require(p.returncode == EXIT[scen[k][1]] and out['verdict'] == scen[k][1],
                '--decide %s rc %d %s' % (k, p.returncode, out))
        partD[k] = {'rc': p.returncode, 'verdict': out['verdict']}
    report['partD_tester_mode'] = partD

    runtime = time.monotonic() - T0
    require(runtime < 220, 'runtime %.1f s' % runtime)
    report.update({'status': 'PASS', 'runtime_s': round(runtime, 2),
                   'rule_text': {
                       'R6.5.1-a': 'At charge C the flat band reaches C-906 bytes; judged work = r + mu + alpha*(C-1591), worst-of-trials.',
                       'R6.5.1-b': 'REPRICE: least C in [1592,1779] with floor6(c*(C)) >= r + mu + alpha*(C-1591); else REJECT.',
                       'R6.5.1-c': 'RHO_FD1_PUB, ALPHA_PUB, C_STAR_PUB (L2) and R_MAX stay fixed; each is shown conservative here.',
                       'R6.5.1-d': 'alpha must be measured over operands reaching C_FE_prime-906 bytes, else RESUBMIT.',
                       'R6.5.1-e': 'Supersedes R6.5 --decide; ADOPT/REJECT/RESUBMIT outcomes unchanged.'},
                   'scope': 'Exact rational knapsack (R6.4 model, x86 stock weights) plus host-free algebra. No ARM64 timing. Operands above the band are charged by weight and remain under R5.4(b)/L3 as in R6.4; not re-proved here. v0.9 unaffected.'})
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS: R6.5.1 | R6.5 l1_only 1605 -> %.6fx (unsafe) | corrected %d WU -> %.6fx | max useful alpha %.7f vs ALPHA_PUB %.7f | rho/C monotone | z3 %s/%s | %.1f s'
          % (float(wr_old), Cn, float(wr_new), float(alpha_useful), float(M.ALPHA_PUB), z_univ, z_tight, runtime))


if __name__ == '__main__':
    main()
