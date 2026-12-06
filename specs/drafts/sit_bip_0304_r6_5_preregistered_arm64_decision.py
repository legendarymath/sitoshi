#!/usr/bin/env python3
'''SIT-BIP-0304 R6.5: pre-registered decision for the ARM64 gate (d) result.

0 consensus bytes. C_FE stays 1,591 WU unless R6.5-c triggers before activation. C_STAR_PUB, R_MAX, ALPHA_PUB and
RHO_FD1_PUB are unchanged from R6.4 / R6.4.5. This file fixes, before any ARM64 data exists, what each possible
outcome of R6.4.5 --check-trials does to the proposal, so FE-1 reaches a verdict whatever the data shows.

Normative text (evidence only, never a validation input):
  R6.5-a Scope. Every T-0304D platform submission (>= 8 paired trials) is judged by R6.4.5 gate_trials on its
         column-wise worst vector (r, mu, rho, alpha, rho_fd1).
  R6.5-b ADOPT. If every platform passes, C_FE = 1,591 WU.
  R6.5-c REPRICE. If a platform fails only L1 (r + mu <= C_STAR_PUB) while D0-D6, R5.4a, R5.4c, L2, L3, L4 pass, then
         C_FE' = the least integer C in [1592, 1779] with floor6(c*(C)) >= r + mu, where c*(C) is the R6.4 exact
         knapsack ceiling (FD-1 at RHO_FD1_PUB, x86 stock weights, honest work 1.2 x 2306 stock-Falcon units).
         R6.4.1 makes this platform-safe: c*_P >= c*_x86. Over several platforms take the max C_FE'. No other
         threshold moves.
  R6.5-d REJECT. If R5.4a, R5.4c, L2, L3 or L4 fails, or L1 would need C >= 1,780 WU (no cheaper than FD-1), FE-1 is
         not activated and the proposal is REJECTED. Stock Falcon and FD-1 paths are unaffected.
  R6.5-e RESUBMIT. A domain failure (D0-D6) yields no verdict.
  R6.5-f After activation any change is a new soft fork. Charges are block space paid to miners, not a burn.

Usage: --decide FILE.json   (JSON list of >= 8 rows of 5 decimal/fraction strings)
       exit 0 ADOPT, 3 REPRICE, 2 REJECT, 4 RESUBMIT; always prints one JSON line.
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

T0 = time.monotonic()
ROOT = Path(__file__).resolve().parents[2]
R64 = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r6_4_gate_d_closure.py'
R645 = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r6_4_5_domain_and_trials_gate.py'

C_FE = 1591
FD_PARITY = 1780
C_CAP = FD_PARITY - 1
EXIT = {'ADOPT': 0, 'REPRICE': 3, 'REJECT': 2, 'RESUBMIT': 4}


def log(m):
    print('[r6.5 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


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


def envelope(M):
    '''Same knapsack as R6.4 cstar_exact (norm=falcon, rho=RHO_FD1_PUB); independent of the FE charge.'''
    vals = [M.RHO_FD1_PUB, F(1), M.W_ML, M.W_SLH]
    limit = F(6, 5) * M.FAL_H
    D = 1
    for v in vals + [limit]:
        D = math.lcm(D, v.denominator)
    require((limit * D).denominator == 1, 'limit not integral')
    LD = int(limit * D)
    best = np.zeros(M.ROOM + 1, dtype=np.int64)
    for w, v in zip((M.FD_WU, M.FAL_WU, M.ML_WU, M.SLH_WU), vals):
        vd = v * D
        require(vd.denominator == 1, 'item not integral')
        work, cost = int(vd), w
        while cost <= M.ROOM:
            np.maximum(best[cost:], best[:-cost] + work, out=best[cost:])
            cost *= 2
            work *= 2
    require(int(best[M.ROOM]) <= LD, 'stock-only block already exceeds 1.2x')
    return best, LD, D


def cstar(best, LD, D, C, room):
    nmax = room // C
    arr = best[room - C * np.arange(1, nmax + 1, dtype=np.int64)].tolist()
    bn, bd = None, None
    for n in range(1, nmax + 1):
        num = LD - int(arr[n - 1])
        if bn is None or num * bd < bn * n:
            bn, bd = num, n
    require(bn > 0, 'nonpositive ceiling at C=%d' % C)
    return F(bn, bd * D), bd


def build_table(M):
    best, LD, D = envelope(M)
    table, argn = {}, {}
    for C in range(C_FE, C_CAP + 1):
        c, n = cstar(best, LD, D, C, M.ROOM)
        table[C], argn[C] = c, n
    return table, argn


def decide(rows, G, table):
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
    x = worst[0] + worst[1]
    for C in range(C_FE + 1, C_CAP + 1):
        if floor6(table[C]) >= x:
            return {'verdict': 'REPRICE', 'C_FE_prime': C, 'r_plus_mu': str(x),
                    'L1_threshold_at_C': str(floor6(table[C])), 'saving_vs_FD1_wu': FD_PARITY - C, 'worst': w}
    return {'verdict': 'REJECT', 'failed_rules': ['L1_beyond_FD1_parity'], 'r_plus_mu': str(x), 'worst': w}


def decide_mode(args):
    try:
        require(len(args) == 1, 'usage: --decide FILE.json')
        rows = json.loads(Path(args[0]).read_text())
        M = load('r64_for_r65', R64)
        G = load('r645_for_r65', R645)
        table, _ = build_table(M)
        out = decide(rows, G, table)
    except SystemExit:
        raise
    except Exception:
        out = {'verdict': 'RESUBMIT', 'reason': 'unreadable file'}
    out['rule'] = 'SIT-BIP-0304 R6.5'
    print(json.dumps(out, sort_keys=True))
    sys.exit(EXIT[out['verdict']])


def rows8(r, mu, rho='1.03', a='0.0005', rfd='1.04'):
    return [[str(F(r) + F(i - 4, 10000)), str(F(mu) + F(i - 4, 10000)), rho, a, rfd] for i in range(8)]


def main():
    if sys.argv[1:2] == ['--decide']:
        decide_mode(sys.argv[2:])
        return
    report = {'spec': 'SIT-BIP-0304 R6.5: pre-registered ARM64 gate (d) decision; 0 consensus bytes',
              'source_sha256': sha(__file__), 'r6_4_sha256': sha(R64), 'r6_4_5_sha256': sha(R645)}
    M = load('r64_for_r65', R64)
    G = load('r645_for_r65', R645)
    pub = (M.C_STAR_PUB, M.R_MAX, M.ALPHA_PUB, M.RHO_FD1_PUB)
    require(pub == (G.C_STAR_PUB, G.R_MAX, G.ALPHA_PUB, G.RHO_FD1_PUB), 'R6.4 / R6.4.5 constants differ')
    require(M.FE_WU == C_FE and M.FD_WU == FD_PARITY, 'FE/FD charges differ from R6.4')

    # Part A: c*(C) table and differential against R6.4 cstar_exact at three charges
    table, argn = build_table(M)
    fe0, nmax0 = M.FE_WU, M.N_MAX
    diff = {}
    try:
        for C in (C_FE, 1680, C_CAP):
            M.FE_WU, M.N_MAX = C, M.ROOM // C
            ref, fits = M.cstar_exact(M.RHO_FD1_PUB, M.W_ML, M.W_SLH, 'falcon')
            require(fits, 'stock-only block exceeds at C=%d' % C)
            require(ref == table[C], 'c*(%d) mismatch: R6.4 %s vs R6.5 %s' % (C, ref, table[C]))
            diff[C] = str(floor6(ref))
    finally:
        M.FE_WU, M.N_MAX = fe0, nmax0
    mono = all(table[C] <= table[C + 1] for C in range(C_FE, C_CAP))
    require(mono, 'c*(C) not monotone over [1591, 1779]')
    require(table[C_FE] >= M.C_STAR_PUB, 'c*(1591) %s below C_STAR_PUB' % table[C_FE])
    ceiling = floor6(table[C_CAP])
    log('A: c*(C) matches R6.4 cstar_exact at %s; monotone over 189 charges; c*(1591)=%.6f >= C_STAR_PUB; '
        'L1 ceiling at 1779 WU = %s' % (sorted(diff), float(table[C_FE]), ceiling))
    dens = F(6, 5) * M.FAL_H / M.BLOCK
    grid = {}
    for x in ('1.101', '1.105', '1.11', '1.12', '1.15', '1.2'):
        X = F(x)
        Cp = next((C for C in range(C_FE + 1, C_CAP + 1) if floor6(table[C]) >= X), None)
        grid[x] = {'C_FE_prime': Cp, 'uniform_density_C': -((-X) // dens),
                   'saving_vs_FD1_wu': (FD_PARITY - Cp) if Cp else None}
    report['partA_table'] = {'c_star_1591': str(floor6(table[C_FE])), 'c_star_1591_exact_float': float(table[C_FE]),
                             'L1_ceiling_at_1779': str(ceiling), 'differential_vs_r6_4': diff,
                             'monotone_1591_1779': mono, 'argmin_n_at_1591': argn[C_FE],
                             'reprice_grid': grid}

    # Part B: six pre-registered trial sets through R6.4.5 gate_trials
    scen = {
        'pass': (rows8('1.05', '0.02'), 'ADOPT'),
        'l1_only': (rows8('1.09', '0.02'), 'REPRICE'),
        'r_over': (rows8('1.1', '0'), 'REJECT'),
        'l1_beyond_parity': (rows8('1.09', '0.2'), 'REJECT'),
        'l4_fail': (rows8('1.05', '0.02', rfd='1.25'), 'REJECT'),
        'domain_7_rows': (rows8('1.05', '0.02')[:7], 'RESUBMIT'),
    }
    partB = {}
    for k, (rows, want) in scen.items():
        d = decide(rows, G, table)
        require(d['verdict'] == want, '%s: got %s want %s (%s)' % (k, d['verdict'], want, d))
        partB[k] = d
    rp = partB['l1_only']
    Cp = rp['C_FE_prime']
    x = F(rp['r_plus_mu'])
    require(C_FE < Cp < FD_PARITY and floor6(table[Cp - 1]) < x <= floor6(table[Cp]), 'reprice not minimal')
    require('R5_4a_r_fe_685_le_R_MAX' in partB['r_over']['failed_rules'], 'r_over rejected for wrong rule')
    require(partB['l1_beyond_parity']['failed_rules'] == ['L1_beyond_FD1_parity'], 'parity rule not hit')
    require(partB['l4_fail']['failed_rules'] == ['L4_fd1_ratio'], 'L4 rule not hit')
    log('B: 6 sets -> %s; l1_only r+mu=%.4f -> C_FE_prime=%d (saves %d WU vs FD-1)'
        % ({k: v['verdict'] for k, v in partB.items()}, float(x), Cp, FD_PARITY - Cp))
    report['partB_scenarios'] = partB

    # Part C: tester mode exit codes via subprocess
    partC = {}
    for k in ('l1_only', 'domain_7_rows'):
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
        partC[k] = {'rc': p.returncode, 'verdict': out['verdict']}
    log('C: --decide exit codes %s' % partC)
    report['partC_tester_mode'] = partC

    runtime = time.monotonic() - T0
    require(runtime < 200, 'runtime %.1f s' % runtime)
    report.update({'status': 'PASS', 'runtime_s': round(runtime, 2),
                   'rule_text': {
                       'R6.5-b': 'All platforms pass R6.4.5 --check-trials -> ADOPT at C_FE = 1,591 WU.',
                       'R6.5-c': 'Only L1 fails -> C_FE_prime = least C in [1592,1779] with floor6(c*(C)) >= r+mu (R6.4 knapsack, x86 weights, RHO_FD1_PUB); max over platforms; no other threshold moves.',
                       'R6.5-d': 'R5.4a/c, L2, L3 or L4 fails, or L1 needs >= 1,780 WU -> REJECT FE-1.',
                       'R6.5-e': 'Domain failure -> RESUBMIT, no verdict.',
                       'R6.5-f': 'Pre-activation only; charges are block space paid to miners, not a burn.'},
                   'scope': 'Decision procedure and exact rational knapsack only. No ARM64 timing measured here. Holding ALPHA_PUB and RHO_FD1_PUB fixed while C rises is conservative only if their derivations are non-decreasing in C_FE (open for Red-Team). v0.9 unaffected.'})
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS: R6.5 c*(1591)=%s L1 ceiling@1779=%s | differential %d/3 | monotone | l1_only -> C_FE_prime=%d | '
          'scenarios %s | %.1f s' % (floor6(table[C_FE]), ceiling, len(diff), Cp,
                                     ','.join(v['verdict'] for v in partB.values()), runtime))


if __name__ == '__main__':
    main()
