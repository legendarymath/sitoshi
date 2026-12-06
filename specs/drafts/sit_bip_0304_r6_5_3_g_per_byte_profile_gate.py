#!/usr/bin/env python3
'''SIT-BIP-0304 R6.5.3-g: per-byte FE-1 work profiles only; the bracket option is removed (closes Red-Team 0304-R653-F1).

0 consensus bytes. C_FE = 1,591 WU, ALPHA_PUB = 3459/5000000, RHO_FD1_PUB and C_STAR_BAND_PUB = 550467/500000 are
unchanged. Only the evidence format a gate (d) trial must meet changes.

Normative text (evidence only, never a validation input):
  R6.5.3-g Per-byte profile. Each trial profile has exactly one key for every operand length 685..ENC_MAX_OP
           (2,901 keys for ENC_MAX_OP = 3,585), written in canonical decimal with no leading zeros. Anything else
           is RESUBMIT. R6.5.3-b is evaluated on the complete profile, so its gap term never applies, and
           R6.5.3-c (the monotonicity assumption) is deleted. alpha is the exact maximum chord from the band top.
  R6.5.3-h No distance floor. alpha may not be computed from chords restricted to a minimum length D > 1
           (for example the >= 256 B chords reported in Turn 1929). A block of 2,513 disclosures can give 799 of
           them a one-byte extension; a profile that passes with D = 2 then exceeds 1.2x (Part C).
  R6.5.3-a, -b, -d, -e otherwise unchanged. Supersedes R6.5.3 --decide.

Parts:
  A  rule scenarios: gridded or gapped profiles that R6.5.3 ADOPTed now RESUBMIT; per-byte verdicts match R6.5.3.
  B  Red-Team F1 bump: linear profile at the largest slope R6.5.3's bracket admits on a stride-2 grid, plus one
     bump at the largest unmeasured length <= 1,484 B. Bracket alpha == ALPHA_PUB; exact per-byte chord above it.
  C  distance-floor unsoundness: exact ratios for D = 1, 2, 4, 16, 256 and Z3 (D = 1 unsat, D = 2 sat).
  D  x86 conformance: 8 per-byte trials of the measured FE-1 decode increment (each length timed next to 685 B,
     one pinned core) on synthetic rows, decided by R6.5.3-g. The verdict is reported, not assumed.
  E  tester mode.

Usage: --decide FILE.json  exit 0 ADOPT, 3 REPRICE, 2 REJECT, 4 RESUBMIT.
'''
import ctypes as ct
import hashlib
import importlib.util
import json
import os
import platform
import random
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
R653P = DR / 'sit_bip_0304_r6_5_3_full_range_alpha_profile.py'
X86P = DR / 'sit_bip_0304_r6_5_3_x86_decode_profile.py'
RTP = ROOT / 'implementation' / 'redteam' / 'sit_bip_0304_r653_f1_grid_gap_bump_audit.py'

L_TOP0, L_DENSE_HI = 685, 874
C_FE, ROOM, FAL_H = 1591, 3998982, 2306
N_W, X_W = ROOM // C_FE, ROOM % C_FE
L_MAX_W = L_TOP0 + X_W
ALPHA_PUB = F(3459, 5000000)
LIM = F(6, 5) * FAL_H
T1165_STOCK_NS = F('34273.4')
TRIALS, PASSES, DENSE_REPS, FAR_REPS, STOCK_REPS = 8, 3, 256, 32, 400
SEED = 0x6530E
SCHEME = 'Falcon-padded-512'
EXIT = {'ADOPT': 0, 'REPRICE': 3, 'REJECT': 2, 'RESUBMIT': 4}


def log(m):
    print('[r6.5.3-g %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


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


def zq(x):
    x = F(x)
    return z3.RealVal('%d/%d' % (x.numerator, x.denominator))


def setup():
    r653 = load('r653_for_g', R653P)
    S = r653.setup()
    S['r653'] = r653
    require(F(S['M'].ALPHA_PUB) == ALPHA_PUB, 'ALPHA_PUB moved: %s' % S['M'].ALPHA_PUB)
    require((N_W, X_W, L_MAX_W) == (2513, 799, 1484), 'witness geometry moved')
    return S


def canonical_complete(prof, enc):
    return (isinstance(prof, dict) and len(prof) == enc - L_TOP0 + 1
            and set(prof) == {str(L) for L in range(L_TOP0, enc + 1)})


def decide653g(trials, S):
    enc = S['enc']
    if not (isinstance(trials, list) and trials and all(isinstance(t, dict) and set(t) == {'row', 'profile'} for t in trials)):
        return {'verdict': 'RESUBMIT', 'reason': 'each trial must be an object with exactly row and profile'}
    bad = [i for i, t in enumerate(trials) if not canonical_complete(t['profile'], enc)]
    if bad:
        return {'verdict': 'RESUBMIT', 'reason': 'R6.5.3-g: every length %d..%d (%d canonical keys) required; trials %s fail'
                % (L_TOP0, enc, enc - L_TOP0 + 1, bad[:8])}
    return S['r653'].decide653(trials, S)


def ints(prof):
    return {int(k): F(v) for k, v in prof.items()}


def exact_alpha(p, T):
    rT, a = p[T], F(0)
    for L, v in p.items():
        if L > T:
            s = (v - rT) / (L - T)
            if s > a:
                a = s
    return a


def strip(d):
    return {k: v for k, v in d.items() if k != 'worst'}


def part_a(S):
    r653 = S['r653']
    mk = r653.make_trials

    def lin(**kw):
        return mk(S, '1.05', '0.02', '0.0005', **kw)
    sc = {
        'linear_grid64': (lin(), 'RESUBMIT', 'ADOPT'),
        'kink_1484_grid64': (lin(kink=1484, slope2='0.0009'), 'RESUBMIT', 'REJECT'),
        'linear_per_byte': (lin(grid=1), 'ADOPT', 'ADOPT'),
        'kink_1484_per_byte': (lin(kink=1484, slope2='0.0009', grid=1), 'REJECT', 'REJECT'),
        'l1_only_per_byte': (mk(S, '1.09', '0.02', '0.0005', grid=1), 'REPRICE', 'REPRICE'),
        'per_byte_missing_3000': (lin(grid=1, drop=3000), 'RESUBMIT', 'ADOPT'),
        'per_byte_seven_trials': (lin(grid=1)[:7], 'RESUBMIT', 'RESUBMIT'),
    }
    lz = lin(grid=1)
    p0 = lz[0]['profile']
    p0['0700'] = p0.pop('700')
    sc['per_byte_leading_zero_key'] = (lz, 'RESUBMIT', 'ADOPT')
    res, new_by = {}, {}
    for k, (tr, want_new, want_old) in sc.items():
        new = decide653g(tr, S)
        old = r653.decide653(tr, S)
        require(new['verdict'] == want_new, '%s: R6.5.3-g gave %s want %s (%s)' % (k, new['verdict'], want_new, strip(new)))
        require(old['verdict'] == want_old, '%s: R6.5.3 gave %s want %s (%s)' % (k, old['verdict'], want_old, strip(old)))
        res[k] = {'r6_5_3': old['verdict'], 'r6_5_3_g': new['verdict']}
        new_by[k] = (new, old)
    lp = new_by['linear_per_byte'][0]
    require(F(lp['alpha_derived_685']) == F(1, 2000), 'per-byte linear alpha != 0.0005')
    kp = new_by['kink_1484_per_byte'][0]
    require('L3_slope' in kp['failed_rules'], 'kink per-byte not rejected on L3')
    ex = max(exact_alpha(ints(t['profile']), L_TOP0) for t in sc['kink_1484_per_byte'][0])
    require(F(kp['alpha_derived_685']) == ex, 'kink per-byte alpha != exact chord')
    l1n, l1o = new_by['l1_only_per_byte']
    require(l1n['C_FE_prime'] == l1o['C_FE_prime'], 'REPRICE C differs: %s vs %s' % (l1n['C_FE_prime'], l1o['C_FE_prime']))
    res['kink_per_byte_alpha'] = float(ex)
    res['l1_only_C_FE_prime'] = l1n['C_FE_prime']
    return res, sc['linear_grid64'][0]


def part_b(S):
    r653 = S['r653']
    enc, star = S['enc'], S['star']
    pts = sorted(set(range(L_TOP0, L_DENSE_HI + 1)) | set(range(L_DENSE_HI + 2, enc, 2)) | {enc})
    P = set(pts)
    rho = max(F(b - L_TOP0, a - L_TOP0) for a, b in zip(pts, pts[1:]) if b - a > 1)
    s = ALPHA_PUB / rho
    Lstar = max(L for L in range(L_TOP0 + 1, L_MAX_W + 1) if L not in P)
    d = F(1, 100)
    rows = S['R'].rows8('1.05', '0.02', a='0.0005')
    full_tr, grid_tr = [], []
    for row in rows:
        r0 = F(row[0])
        full = {L: r0 + s * (L - L_TOP0) for L in range(L_TOP0, enc + 1)}
        full[Lstar] += d
        full_tr.append({'row': list(row), 'profile': {str(L): str(v) for L, v in full.items()}})
        grid_tr.append({'row': list(row), 'profile': {str(L): str(full[L]) for L in pts}})
    for g, f in zip(grid_tr, full_tr):
        gp = ints(g['profile'])
        require(r653.alpha_from(gp, L_TOP0, sorted(gp)) == ALPHA_PUB, 'bracket alpha on stride-2 grid != ALPHA_PUB')
        require(exact_alpha(ints(f['profile']), L_TOP0) > ALPHA_PUB, 'bump chord not above ALPHA_PUB')
    require((N_W - 1) * C_FE + C_FE + (Lstar - L_TOP0) <= ROOM, 'bump block exceeds ROOM')
    work_star = N_W * star + s * (Lstar - L_TOP0) + d
    ratio_star = work_star / LIM * F(6, 5)
    require(ratio_star > F(6, 5), 'bump at r+mu = STAR does not overrun: %s' % float(ratio_star))
    old_grid = r653.decide653(grid_tr, S)
    new_grid = decide653g(grid_tr, S)
    new_full = decide653g(full_tr, S)
    require(new_grid['verdict'] == 'RESUBMIT', 'gridded bump not RESUBMIT under -g')
    require(new_full['verdict'] == 'REJECT' and F(new_full['alpha_derived_685']) > ALPHA_PUB, 'per-byte bump not rejected: %s' % strip(new_full))
    return {'grid': 'per-byte to 874 then stride 2', 'rho': str(rho), 'slope_over_alpha_pub': float(s / ALPHA_PUB),
            'L_star': Lstar, 'bump_falcon_units': str(d), 'bracket_alpha': str(ALPHA_PUB),
            'per_byte_alpha': new_full['alpha_derived_685_float'],
            'ratio_if_row_at_star': float(ratio_star), 'ratio_if_row_at_star_exact': str(ratio_star),
            'r6_5_3_grid_verdict': old_grid['verdict'], 'r6_5_3_g_grid_verdict': new_grid['verdict'],
            'r6_5_3_g_per_byte_verdict': new_full['verdict'], 'per_byte_failed_rules': new_full.get('failed_rules')}


def part_c(S):
    star = S['star']
    require(N_W * C_FE + X_W == ROOM, 'spread block weight != ROOM')
    budget = LIM - N_W * star
    H0 = budget - X_W * ALPHA_PUB
    require(H0 == F(549, 5000000), 'headroom moved: %s' % H0)
    out = {}
    for D in (1, 2, 4, 16, 256):
        prof = {L_TOP0: F(1)}
        for L in range(L_TOP0 + 1, L_MAX_W + 1):
            prof[L] = 1 + ALPHA_PUB * max(L - L_TOP0, D)
        a_D = max((v - 1) / max(L - L_TOP0, D) for L, v in prof.items() if L > L_TOP0)
        require(a_D == ALPHA_PUB, 'floored alpha != ALPHA_PUB at D=%d' % D)
        a_exact = exact_alpha(prof, L_TOP0)
        work = N_W * star + X_W * (prof[L_TOP0 + 1] - 1)
        ratio = work / LIM * F(6, 5)
        out[str(D)] = {'ratio': float(ratio), 'ratio_exact': str(ratio), 'overrun': bool(work > LIM),
                       'floored_alpha_passes': True, 'exact_chord_alpha': float(a_exact),
                       'r6_5_3_g_catches': bool(a_exact > ALPHA_PUB)}
    require(not out['1']['overrun'], 'D=1 overruns')
    require(all(out[str(D)]['overrun'] and out[str(D)]['r6_5_3_g_catches'] for D in (2, 4, 16, 256)), 'floor table wrong')
    x = z3.Real('x')
    zr = {}
    for D in (1, 2):
        s = z3.Solver()
        s.add(x >= 0, x <= zq(ALPHA_PUB * D), zq(N_W * star) + X_W * x > zq(LIM))
        zr['D%d' % D] = str(s.check())
    require(zr == {'D1': 'unsat', 'D2': 'sat'}, 'z3 floor lemma: %s' % zr)
    return {'block': '%d disclosures, %d of them +1 B, %d WU' % (N_W, X_W, ROOM), 'headroom_exact': str(H0),
            'floors': out, 'z3': zr, 'z3_version': z3.get_version_string()}


def cpu_model():
    try:
        for line in Path('/proc/cpuinfo').read_text().splitlines():
            if line.startswith('model name'):
                return line.split(':', 1)[1].strip()
    except OSError:
        pass
    return platform.processor() or platform.machine()


def part_d(S):
    import numpy as np
    import oqs
    x86 = load('x86_for_653g', X86P)
    fe = x86.load('fe1_for_653g', x86.FE1P)
    enc = S['enc']
    bound, q, n = fe.S1_BOUND, fe.Q, fe.N
    kcap = bound // 128
    lens = list(range(L_TOP0, enc + 1))
    ops, n1s = {}, {}
    for L in lens:
        ops[L], n1s[L], _ = x86.build(fe, L, kcap)
    core = max(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    rows = S['R'].rows8('1.05', '0.02', a='0.0005')
    require(len(rows) == TRIALS, 'rows8 count %d' % len(rows))
    rng = random.Random(SEED)
    per = [{L: [] for L in lens[1:]} for _ in range(TRIALS)]
    with tempfile.TemporaryDirectory() as tmp:
        src, so = Path(tmp) / 'fe1g.c', Path(tmp) / 'fe1g.so'
        src.write_text(x86.C_SRC)
        subprocess.run(['gcc', '-O2', '-std=c99', '-fPIC', '-shared', str(src), '-o', str(so)], check=True)
        lib = ct.CDLL(str(so))
        lib.fe1_decode.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_int, ct.c_int, ct.c_int]
        lib.fe1_decode.restype = ct.c_int
        lib.fe1_run.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_int, ct.c_int, ct.c_int, ct.c_int]
        lib.fe1_run.restype = ct.c_longlong
        for L in sorted({L_TOP0, L_DENSE_HI, enc}):
            _, nb = fe.unpack_signed(ops[L][1:], bound)
            require(nb == n1s[L], 'python decoder disagrees at %d' % L)
        require(all(lib.fe1_decode(ops[L], L, bound, q, n) == n1s[L] for L in lens), 'C decoder disagrees with builder')
        with oqs.Signature(SCHEME) as signer, oqs.Signature(SCHEME) as ver:
            pk = signer.generate_keypair()
            msg = hashlib.sha256(b'SIT-BIP-0304 R6.5.3-g x86 conformance').digest()
            sig = signer.sign(msg)
            require(ver.verify(msg, sig, pk), 'stock verify')
            require(not ver.verify(hashlib.sha256(msg).digest(), sig, pk), 'stock verify accepts wrong digest')
            stock = []
            for _ in range(3):
                t = time.thread_time_ns()
                for _ in range(STOCK_REPS):
                    ver.verify(msg, sig, pk)
                stock.append((time.thread_time_ns() - t) / STOCK_REPS)
        base = ops[L_TOP0]
        run = lib.fe1_run
        for t in range(TRIALS):
            for p in range(PASSES):
                order = lens[1:]
                rng.shuffle(order)
                for L in order:
                    reps = DENSE_REPS if L <= L_DENSE_HI else FAR_REPS
                    op = ops[L]
                    if rng.random() < 0.5:
                        a = time.thread_time_ns()
                        run(base, L_TOP0, bound, q, n, reps)
                        b = time.thread_time_ns()
                        run(op, L, bound, q, n, reps)
                        c = time.thread_time_ns()
                        per[t][L].append(((c - b) - (b - a)) / reps)
                    else:
                        a = time.thread_time_ns()
                        run(op, L, bound, q, n, reps)
                        b = time.thread_time_ns()
                        run(base, L_TOP0, bound, q, n, reps)
                        c = time.thread_time_ns()
                        per[t][L].append(((b - a) - (c - b)) / reps)
            log('trial %d/%d timed (%d passes)' % (t + 1, TRIALS, PASSES))
    stock_med = F(round(statistics.median(stock)))
    anchor = min(stock_med, T1165_STOCK_NS)
    Ls = np.array(lens, dtype=float)
    trials, diag = [], []
    for t in range(TRIALS):
        r0 = F(rows[t][0])
        inc = {L: F(round(statistics.median(per[t][L]) * 10), 10) / anchor for L in lens[1:]}
        prof = {str(L_TOP0): str(r0)}
        prof.update({str(L): str(r0 + inc[L]) for L in lens[1:]})
        trials.append({'row': list(rows[t]), 'profile': prof})
        y = np.array([0.0] + [float(inc[L]) for L in lens[1:]])
        ch = y[1:] / (Ls[1:] - L_TOP0)
        i = int(np.argmax(ch))
        band = max(float(np.max((y[k + 1:] - y[k]) / (Ls[k + 1:] - Ls[k]))) for k in range(L_DENSE_HI - L_TOP0))
        diag.append({'trial': t, 'alpha_685': float(ch[i]), 'argmax_L': lens[1 + i], 'ls_slope': float(np.polyfit(Ls, y, 1)[0]),
                     'one_byte_chord': float(y[1]), 'inc_at_enc': float(y[-1]), 'max_band_top_alpha': band})
    dec = decide653g(trials, S)
    require(dec['verdict'] in ('ADOPT', 'REJECT', 'REPRICE'), 'measured trials not decidable: %s' % strip(dec))
    a_w = F(dec['alpha_derived_685'])
    require(abs(float(a_w) - max(x['alpha_685'] for x in diag)) < 1e-9, 'derived alpha != per-trial maximum')
    return {'host': {'cpu': cpu_model(), 'machine': platform.machine(), 'core': core},
            'trials': TRIALS, 'passes_per_trial': PASSES, 'lengths_per_trial': len(lens),
            'reps': {'dense_685_874': DENSE_REPS, 'above_874': FAR_REPS, 'stock': STOCK_REPS},
            'pairing': 'each length timed adjacent to 685 B in random order; increment = median paired difference',
            'stock_ns': {'same_run_median': float(stock_med), 't1165_native': float(T1165_STOCK_NS), 'anchor_used': float(anchor)},
            'verdict': dec['verdict'], 'failed_rules': dec.get('failed_rules'),
            'alpha_w_685': float(a_w), 'alpha_w_685_exact': str(a_w), 'within_alpha_pub': bool(a_w <= ALPHA_PUB),
            'max_band_top_alpha_all_trials': max(x['max_band_top_alpha'] for x in diag),
            'per_trial': diag,
            'scope': 'Synthetic rows (r 1.05, mu 0.02); only the length-dependent decode increment is measured. Operands '
                     'ignore the norm bound, so increments over-approximate decode work. One x86 host; ARM64 is bounty T-304A.'}


def part_e(S, grid_trials):
    with tempfile.NamedTemporaryFile('w', suffix='.json', delete=False) as fh:
        json.dump(grid_trials, fh)
        path = fh.name
    try:
        p = subprocess.run([sys.executable, '-B', str(Path(__file__).resolve()), '--decide', path],
                           cwd=str(ROOT), capture_output=True, text=True, timeout=300)
    finally:
        Path(path).unlink()
    out = json.loads(p.stdout.strip().splitlines()[-1])
    require(out['verdict'] == 'RESUBMIT' and p.returncode == EXIT['RESUBMIT'], '--decide grid64 rc %d %s' % (p.returncode, out))
    return {'linear_grid64': {'rc': p.returncode, 'verdict': out['verdict']}}


def decide_mode(args):
    try:
        require(len(args) == 1, 'usage: --decide FILE.json')
        trials = json.loads(Path(args[0]).read_text())
        S = setup()
        out = decide653g(trials, S)
    except SystemExit:
        raise
    except Exception:
        out = {'verdict': 'RESUBMIT', 'reason': 'unreadable file'}
    out = strip(out)
    out['rule'] = 'SIT-BIP-0304 R6.5.3-g'
    print(json.dumps(out, sort_keys=True, default=str))
    sys.exit(EXIT[out['verdict']])


def main():
    if sys.argv[1:2] == ['--decide']:
        decide_mode(sys.argv[2:])
        return
    require(RTP.exists(), 'Red-Team R653-F1 audit missing')
    S = setup()
    enc = S['enc']
    report = {'spec': 'SIT-BIP-0304 R6.5.3-g: per-byte FE-1 profiles, bracket removed, no chord floor; 0 consensus bytes',
              'source_sha256': sha(__file__), 'r6_5_3_sha256': sha(R653P), 'x86_profile_sha256': sha(X86P),
              'redteam_r653_f1_sha256': sha(RTP), 'ENC_MAX_OP': enc, 'required_lengths': enc - L_TOP0 + 1,
              'ALPHA_PUB': str(ALPHA_PUB), 'C_STAR_BAND_PUB': str(S['star'])}
    log('setup: ENC_MAX_OP %d, %d lengths per trial' % (enc, enc - L_TOP0 + 1))
    a, grid64 = part_a(S)
    report['partA_scenarios'] = a
    log('A: %s' % {k: v for k, v in a.items() if isinstance(v, dict)})
    b = part_b(S)
    report['partB_redteam_bump'] = b
    log('B: L* %d, bracket alpha = ALPHA_PUB, per-byte alpha %.7f -> %s; R6.5.3 on grid: %s; at STAR %.7fx'
        % (b['L_star'], b['per_byte_alpha'], b['r6_5_3_g_per_byte_verdict'], b['r6_5_3_grid_verdict'], b['ratio_if_row_at_star']))
    c = part_c(S)
    report['partC_distance_floor'] = c
    log('C: floors %s | z3 %s' % ({k: round(v['ratio'], 6) for k, v in c['floors'].items()}, c['z3']))
    d = part_d(S)
    report['partD_x86_conformance'] = d
    log('D: x86 verdict %s alpha_w(685) %.6f (ALPHA_PUB %.6f) band-top max %.6f'
        % (d['verdict'], d['alpha_w_685'], float(ALPHA_PUB), d['max_band_top_alpha_all_trials']))
    report['partE_tester_mode'] = part_e(S, grid64)
    runtime = time.monotonic() - T0
    require(runtime < 220, 'runtime %.1f s' % runtime)
    report.update({'status': 'PASS', 'runtime_s': round(runtime, 2),
                   'redteam_demand_R6_5_3_g': 'met: every byte 685..ENC_MAX_OP across >= 8 trials; bracket removed; gaps RESUBMIT',
                   'scope': 'Exact rational R6.4/R6.5.2 model for A-C. D measures only the FE-1 decode increment on one x86 '
                            'host with synthetic rows; r_fe_685, mu_ins, rho_ref and ARM64 remain unmeasured. FE-1 is not in v1.0.'})
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS: R6.5.3-g | A gridded/gapped -> RESUBMIT, per-byte verdicts unchanged | B F1 bump L*=%d bracket=ALPHA_PUB, '
          'per-byte %s | C floor D=2 %.6fx, D=256 %.6fx, z3 %s/%s | D x86 %s alpha_w %.6f vs %.6f | %.1f s'
          % (b['L_star'], b['r6_5_3_g_per_byte_verdict'], c['floors']['2']['ratio'], c['floors']['256']['ratio'],
             c['z3']['D1'], c['z3']['D2'], d['verdict'], d['alpha_w_685'], float(ALPHA_PUB), runtime))


if __name__ == '__main__':
    main()
