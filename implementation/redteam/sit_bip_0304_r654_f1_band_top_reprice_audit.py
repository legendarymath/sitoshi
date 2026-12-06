#!/usr/bin/env python3
'''Red-Team 0304-R654-F1: does C_FE = 1,591 WU absorb FE-1 band-top content uplift, and are five encodings enough?

Turn 1954 (Architect, R6.5.4) measured its own gate and printed REPRICE: at 685..704 B the bimodal encoding decoded
+123.38 ns slower than the even encoding, against a 7.54 ns per-disclosure margin. R6.5.4-c says C_FE must then rise,
but names no number. This audit supplies the number and stress-tests the encoding set.

  0  Arithmetic from Turn 1954 published uplift alone: smallest C_FE (K_FE = 3) keeping every block <= 1.2x.
  1  Independent re-measurement on one pinned core, 5 passes, new shuffle seed: Architect five encodings
     (byte-identical, built by the F2 values_for) plus a sixth, geometric: run lengths drawn i.i.d. from the
     maximum-entropy distribution on 0..48 with the required mean, then fixed to the exact unary budget, with random
     headers. It is the least predictable unary-exit stream at a given length, an obvious attacker choice.
  2  Dominating line. U = max(worst per-pass window uplift over even at 685..704, point uplift at 685) and
     alpha_dom = max over L of (env(L) - even(685) - U) / (L - 685), so every measured cost satisfies
     cost(L) <= even(685) + U + alpha_dom * (L - 685). A disclosure then costs at most STAR + U + alpha_dom*(L-685) FU.
  3  Exact reprice: smallest integer C such that, over all n, B with C*n + 3*B <= 3,998,982 and
     B <= n*(ENC_MAX_OP - 685), n*(STAR + U) + alpha_dom*B <= 1.2*2,306. Exhaustive in n; integer Z3 must give
     unsat at C* and sat at C* - 1.

The verdict (HOLDS / REPRICE_C_FE_TO_C* / REJECT_K3) is reported, not assumed. FE-1 is not in v1.0, so this
can block FE-1 adoption only.
'''
import ctypes as ct
import hashlib
import importlib.util
import json
import math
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

import numpy as np
import z3

T0 = time.monotonic()
ROOT = Path(__file__).resolve().parents[2]
DR = ROOT / 'specs' / 'drafts'
FE1P = DR / 'sit_bip_0304_falcon_evaluation_committed_key.py'
R653P = DR / 'sit_bip_0304_r6_5_3_full_range_alpha_profile.py'
X86P = DR / 'sit_bip_0304_r6_5_3_x86_decode_profile.py'
R654P = DR / 'sit_bip_0304_r6_5_4_per_byte_surcharge_envelope.py'
RTF2P = ROOT / 'implementation' / 'redteam' / 'sit_bip_0304_r653_f2_content_dependent_decode_audit.py'

L_TOP0, L_DENSE_HI, WIN = 685, 874, 20
C_FE0, ROOM, FAL_H, K_FE = 1591, 3998982, 2306, 3
ALPHA_PUB = F(3459, 5000000)
STAR = F(550467, 500000)
LIM = F(6, 5) * FAL_H
T1165_STOCK_NS = F('34273.4')
T1954_UPLIFT_NS = F('123.38')
T1954_ALPHA_ENV = F('0.000980')
PASSES, DENSE_REPS, FAR_REPS, STOCK_REPS = 5, 128, 32, 400
SEED = 0x654F1
ARCH_FAMS = ['even', 'even_hdr', 'shuffled', 'multinomial', 'bimodal']
FAMS = ARCH_FAMS + ['geometric']
SCHEME = 'Falcon-padded-512'
PROBES = (685, 874, 1484, 3585)
ENC = 3585


def log(m):
    print('[rt-r654-f1 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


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


def cpu_model():
    try:
        for line in Path('/proc/cpuinfo').read_text().splitlines():
            if line.startswith('model name'):
                return line.split(':', 1)[1].strip()
    except OSError:
        pass
    return platform.processor() or platform.machine()


def max_work(C, alpha, star, K=K_FE):
    best = (F(-1), 0, 0)
    for nn in range(ROOM // C + 1):
        B = min((ROOM - nn * C) // K, nn * (ENC - L_TOP0))
        w = nn * star + alpha * B
        if w > best[0]:
            best = (w, nn, B)
    return best


def c_star(alpha, star):
    lo = 1500
    require(max_work(lo, alpha, star)[0] > LIM, 'C=1500 already safe; search floor too high')
    hi = C_FE0
    while max_work(hi, alpha, star)[0] > LIM:
        hi *= 2
        require(hi < ROOM, 'no safe C_FE')
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if max_work(mid, alpha, star)[0] > LIM:
            lo = mid
        else:
            hi = mid
    return hi


def z3_over(C, alpha, star):
    nn, B = z3.Ints('n B')
    s = z3.Solver()
    s.add(nn >= 0, B >= 0, B <= nn * (ENC - L_TOP0), C * nn + K_FE * B <= ROOM,
          zq(star) * z3.ToReal(nn) + zq(alpha) * z3.ToReal(B) > zq(LIM))
    return str(s.check())


def part0():
    U0 = T1954_UPLIFT_NS / T1165_STOCK_NS
    star0 = STAR + U0
    out = {'uplift_fu': float(U0), 'star_plus_uplift': float(star0)}
    for tag, a in (('alpha_env_t1954', T1954_ALPHA_ENV), ('alpha_gate_K3', K_FE * ALPHA_PUB)):
        c = c_star(a, star0)
        w, nn, B = max_work(c, a, star0)
        w0 = max_work(C_FE0, a, star0)[0]
        out[tag] = {'c_star': c, 'ratio_at_c_star': float(w / FAL_H), 'n_B_at_c_star': [nn, B],
                    'ratio_at_1591': float(w0 / FAL_H), 'c_fe_1591_safe': bool(w0 <= LIM)}
    return out


def geometric_values(L, n, kcap):
    u = (L - 1) * 8 - 9 * n
    require(0 < u <= kcap * n, 'unary budget at L=%d' % L)
    g = np.random.default_rng([SEED, 99, L])
    m = u / n
    p = 1.0 / (1.0 + m)
    k = np.minimum(g.geometric(p, size=n) - 1, kcap).astype(np.int64)
    d = u - int(k.sum())
    if d > 0:
        pool = np.repeat(np.arange(n), kcap - k)
        pick = g.choice(pool.size, size=d, replace=False)
        k = k + np.bincount(pool[pick], minlength=n)
    elif d < 0:
        pool = np.repeat(np.arange(n), k)
        pick = g.choice(pool.size, size=-d, replace=False)
        k = k - np.bincount(pool[pick], minlength=n)
    k = [int(x) for x in k]
    require(len(k) == n and sum(k) == u and min(k) >= 0 and max(k) <= kcap, 'geometric runs invalid at %d' % L)
    rng = random.Random(SEED * 7919 + L)
    vals = []
    for ki in k:
        low = 0 if ki == kcap else rng.randrange(128)
        mag = 128 * ki + low
        neg = mag != 0 and rng.random() < 0.5
        vals.append(-mag if neg else mag)
    return vals


def change_rate(vals):
    k = [abs(v) // 128 for v in vals]
    return sum(1 for i in range(1, len(k)) if k[i] != k[i - 1]) / (len(k) - 1)


def main():
    fe = load('fe1_rt654', FE1P)
    r653 = load('r653_rt654', R653P)
    x86 = load('x86_rt654', X86P)
    rt = load('rtf2_rt654', RTF2P)
    a654 = load('r654_rt654', R654P)
    S = r653.setup()
    require(S['enc'] == ENC, 'ENC_MAX_OP moved: %s' % S['enc'])
    require(F(S['M'].ALPHA_PUB) == ALPHA_PUB, 'ALPHA_PUB moved')
    require(S['star'] == STAR, 'C_STAR_BAND_PUB moved')
    require((a654.C_FE, a654.ROOM, a654.K_FE, a654.ALPHA_PUB, a654.STAR) == (C_FE0, ROOM, K_FE, ALPHA_PUB, STAR),
            'R6.5.4 constants moved')
    TH_FU = a654.TH_FU
    require(TH_FU == F(276429, 1256500000), 'margin moved: %s' % TH_FU)
    bound, q, n = fe.S1_BOUND, fe.Q, fe.N
    kcap = bound // 128
    require(kcap == 48 and n == 512, 'FE-1 constants moved')

    p0 = part0()
    log('part 0 (Turn 1954 numbers): C* %d at alpha_env, %d at gate alpha; 1591 safe %s' % (
        p0['alpha_env_t1954']['c_star'], p0['alpha_gate_K3']['c_star'], p0['alpha_env_t1954']['c_fe_1591_safe']))

    lens = list(range(L_TOP0, ENC + 1))
    ops = {f: {} for f in FAMS}
    crate = {}
    for fi, f in enumerate(FAMS):
        for L in lens:
            v = rt.values_for(f, fi, L, n, kcap) if f in ARCH_FAMS else geometric_values(L, n, kcap)
            op = bytes([fe.OP_TAG]) + fe.encode_signed(v)
            require(len(op) == L, 'length %d != %d (%s)' % (len(op), L, f))
            ops[f][L] = op
            if L in PROBES:
                vals, nb = fe.unpack_signed(op[1:], bound)
                require(nb == L - 1 and list(vals) == list(v), 'python decode mismatch %s/%d' % (f, L))
            if L == L_TOP0:
                crate[f] = round(change_rate(v), 4)
    for L in PROBES:
        require(ops['even'][L] == x86.build(fe, L, kcap)[0], 'even encoding differs from Turn 1929 at %d' % L)
    log('built %d operands; run-change rate at 685: %s' % (len(FAMS) * len(lens), crate))

    core = max(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    dec = {f: {L: [] for L in lens} for f in FAMS}
    stock = []
    import oqs
    with tempfile.TemporaryDirectory() as tmp:
        src, so = Path(tmp) / 'fe1rt.c', Path(tmp) / 'fe1rt.so'
        src.write_text(x86.C_SRC)
        subprocess.run(['gcc', '-O2', '-std=c99', '-fPIC', '-shared', str(src), '-o', str(so)], check=True)
        lib = ct.CDLL(str(so))
        lib.fe1_decode.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_int, ct.c_int, ct.c_int]
        lib.fe1_decode.restype = ct.c_int
        lib.fe1_run.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_int, ct.c_int, ct.c_int, ct.c_int]
        lib.fe1_run.restype = ct.c_longlong
        for f in FAMS:
            for L in lens:
                require(lib.fe1_decode(ops[f][L], L, bound, q, n) == L - 1, 'C decode %s/%d' % (f, L))
        pairs = [(f, L) for f in FAMS for L in lens]
        rng = random.Random(SEED)
        with oqs.Signature(SCHEME) as signer, oqs.Signature(SCHEME) as ver:
            pk = signer.generate_keypair()
            msg = hashlib.sha256(b'Red-Team 0304-R654-F1 reprice audit').digest()
            sig = signer.sign(msg)
            require(ver.verify(msg, sig, pk), 'stock verify')
            require(not ver.verify(hashlib.sha256(msg).digest(), sig, pk), 'stock accepts wrong digest')
            for p in range(PASSES):
                t = time.thread_time_ns()
                for _ in range(STOCK_REPS):
                    ver.verify(msg, sig, pk)
                stock.append((time.thread_time_ns() - t) / STOCK_REPS)
                order = pairs[:]
                rng.shuffle(order)
                for f, L in order:
                    reps = DENSE_REPS if L <= L_DENSE_HI else FAR_REPS
                    t = time.thread_time_ns()
                    s = lib.fe1_run(ops[f][L], L, bound, q, n, reps)
                    el = time.thread_time_ns() - t
                    require(s == reps * (L - 1) and el > 0, 'timed decode %s/%d' % (f, L))
                    dec[f][L].append(el / reps)
                log('pass %d/%d stock %.1f ns | dec(685) %s' % (
                    p + 1, PASSES, stock[-1], ' '.join('%s=%.0f' % (f, dec[f][L_TOP0][-1]) for f in FAMS)))

    stock_med = F(round(statistics.median(stock)))
    anchor = min(stock_med, T1165_STOCK_NS)
    med = {f: {L: F(round(statistics.median(dec[f][L]) * 10), 10) for L in lens} for f in FAMS}
    env_all = {L: max(med[f][L] for f in FAMS) for L in lens}
    env_arch = {L: max(med[f][L] for f in ARCH_FAMS) for L in lens}
    winners = {f: 0 for f in FAMS}
    for L in lens:
        winners[max(FAMS, key=lambda g: med[g][L])] += 1

    W = range(L_TOP0, L_TOP0 + WIN)
    ups = {}
    for f in FAMS:
        if f == 'even':
            continue
        ups[f] = [statistics.fmean([dec[f][L][p] - dec['even'][L][p] for L in W]) for p in range(PASSES)]
    worst = max(ups, key=lambda f: statistics.median(ups[f]))
    U_med_ns = statistics.median(ups[worst])
    pos = sum(1 for x in ups[worst] if x > 0)
    U_max_ns = max(max(v) for v in ups.values())
    point_ns = float(env_all[L_TOP0] - med['even'][L_TOP0])
    U_dom_ns = F(str(round(max(U_max_ns, point_ns, 0.0), 3)))
    base = med['even'][L_TOP0] + U_dom_ns
    alpha_dom = max(F(0), max((env_all[L] - base) / (L - L_TOP0) for L in lens[1:]) / anchor)

    def chord(prof):
        b = prof[L_TOP0]
        return max((prof[L] - b) / (L - L_TOP0) for L in lens[1:]) / anchor

    alpha_arch = chord(env_arch)
    alpha_all = chord(env_all)
    U_dom_fu = U_dom_ns / anchor
    star_dom = STAR + U_dom_fu
    g1 = alpha_dom <= K_FE * ALPHA_PUB

    cs = c_star(alpha_dom, star_dom)
    w_c, n_c, B_c = max_work(cs, alpha_dom, star_dom)
    w_old, n_old, B_old = max_work(C_FE0, alpha_dom, star_dom)
    z_cs = z3_over(cs, alpha_dom, star_dom)
    z_cs1 = z3_over(cs - 1, alpha_dom, star_dom)
    z_old = z3_over(C_FE0, alpha_dom, star_dom)
    require(z_cs == 'unsat', 'z3 finds overrun at C*=%d' % cs)
    require(z_cs1 == 'sat', 'z3 finds no overrun at C*-1=%d (C* not minimal)' % (cs - 1))
    require((z_old == 'sat') == (w_old > LIM), 'z3 disagrees with enumeration at 1591')
    U_med_fu = F(str(round(max(U_med_ns, 0.0), 3))) / anchor
    cs_med = c_star(max(alpha_all, F(0)), STAR + U_med_fu)
    log('z3: C* %d %s | C*-1 %s | 1591 %s' % (cs, z_cs, z_cs1, z_old))

    if not g1:
        verdict = 'REJECT_K3'
    elif cs <= C_FE0:
        verdict = 'R6.5.4_HOLDS_AT_1591'
    else:
        verdict = 'REPRICE_C_FE_TO_%d' % cs
    k_min = max(1, math.ceil(alpha_dom / ALPHA_PUB)) if alpha_dom > 0 else 1
    runtime = time.monotonic() - T0
    require(runtime < 280, 'runtime %.1f s' % runtime)
    report = {
        'audit': 'Red-Team 0304-R654-F1: exact C_FE reprice for FE-1 band-top content uplift; six-encoding envelope',
        'source_sha256': sha(__file__), 'r6_5_4_sha256': sha(R654P), 'fe1_sha256': sha(FE1P),
        'x86_profile_sha256': sha(X86P), 'redteam_r653_f2_sha256': sha(RTF2P),
        'host': {'cpu': cpu_model(), 'machine': platform.machine(), 'core': core},
        'part0_turn1954_arithmetic': p0,
        'encodings': FAMS, 'lengths': len(lens), 'passes': PASSES,
        'run_change_rate_at_685': crate,
        'stock_ns': {'same_run_median': float(stock_med), 't1165_native': float(T1165_STOCK_NS), 'anchor_used': float(anchor)},
        'slowest_encoding_count_by_length': winners,
        'band_top_uplift_ns': {f: [round(x, 2) for x in v] for f, v in ups.items()},
        'worst_median_encoding': worst, 'worst_median_uplift_ns': U_med_ns, 'worst_passes_positive': pos,
        'U_dom_ns': float(U_dom_ns), 'U_dom_fu': float(U_dom_fu), 'margin_ns_at_1591': float(TH_FU * anchor),
        'alpha': {'dominating_line': float(alpha_dom), 'architect_style_5_enc': float(alpha_arch),
                  'architect_style_6_enc': float(alpha_all), 'gate_K3': float(K_FE * ALPHA_PUB),
                  'G1_within_K3': bool(g1), 'k_min_integer': k_min},
        'reprice': {'c_star_dominating': cs, 'ratio_at_c_star': float(w_c / FAL_H), 'n_B_at_c_star': [n_c, B_c],
                    'ratio_at_1591': float(w_old / FAL_H), 'n_B_at_1591': [n_old, B_old],
                    'c_star_median_estimate': cs_med,
                    'charge_at_c_star_wu': {str(L): cs + (K_FE - 1) * (L - L_TOP0) for L in PROBES},
                    'z3': {'c_star': z_cs, 'c_star_minus_1': z_cs1, 'c_1591': z_old, 'version': z3.get_version_string()}},
        'verdict': verdict,
        'demand': ('R6.5.5: set C_FE to the dominating-line C* (max over passes, max over six encodings incl. geometric), '
                   'and make the R6.5.4-c REPRICE branch compute C* by this exhaustive rule instead of leaving it open.'),
        'release_blocking': False,
        'scope': ('One x86 host, one pinned core, Turn 1929 C99 decoder (length-dependent FE-1 work only), six attacker-chosen '
                  'encodings; operands ignore the norm bound, over-approximating decode work. ARM64 (T-304A) not covered. '
                  'FE-1 is not in v1.0.'),
        'status': 'PASS', 'runtime_s': round(runtime, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS: 0304-R654-F1 | T1954 arithmetic C* %d (alpha_env) / %d (gate) | measured U_dom %.2f ns (%s med %+.2f, %d/%d pos) '
          'alpha_dom %.6f | C* %d (ratio %.6f), 1591 ratio %.6f | z3 %s/%s/%s | %s | %.1f s' % (
              p0['alpha_env_t1954']['c_star'], p0['alpha_gate_K3']['c_star'], float(U_dom_ns), worst, U_med_ns, pos,
              PASSES, float(alpha_dom), cs, float(w_c / FAL_H), float(w_old / FAL_H), z_cs, z_cs1, z_old, verdict, runtime))


if __name__ == '__main__':
    main()
