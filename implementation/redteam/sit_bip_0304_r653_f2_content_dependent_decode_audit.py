#!/usr/bin/env python3
'''Red-Team 0304-R653-F2: does FE-1 operand-decode work depend on operand content, not just length?

SIT-BIP-0304 R6.5.3 prices FE-1 by operand length: r_FE(685) at the band top plus alpha per byte above it. Turn 1929
(Architect) timed the length-dependent decode at every length 685..3,585 B, but with one encoding: every s1 coefficient
carries the same unary run (k_i = floor(u/n) or +1) and a zero header. That makes the decoder's unary-exit branch
almost perfectly predictable. An attacker controls run lengths and header bits at a fixed length, so the gate must
price the slowest content, not one convenient encoding.

This audit reuses Turn 1929's C99 decoder unchanged (imported from its file) and times five encodings of identical
length at every byte 685..ENC_MAX_OP on one pinned core, in a joint random order each pass:
  even         Turn 1929's encoding (byte-identical; checked);
  even_hdr     same runs, random sign and low 7 bits;
  shuffled     same multiset of runs, random order, zero headers;
  multinomial  u unary bits spread uniformly at random over 512 coefficients under the 48-run cap, random headers;
  bimodal      runs of 0 or 48 at random positions, random headers.
Every operand is checked by the C decoder and, at probe lengths, by the normative Python unpack_signed, which must
return exactly the intended coefficients.

Block test. With 2,513 band-top disclosures and a row at the R6.5.2 limit (r + mu = 550467/500000), the margin to
1.2x is (1.2*2306 - 2513*550467/500000)/2513 = 276429/1256500000 Falcon verifies per disclosure (about 7.5 ns). If an
encoding costs more than that above the even encoding at 685 B, a gate that times r_FE(685) on the even encoding
admits an over-budget block. Z3 checks the linear lemma. alpha is recomputed on the per-length maximum over
encodings. FE-1 is not in v1.0; this can block FE-1 adoption only.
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

import numpy as np
import oqs
import z3

T0 = time.monotonic()
ROOT = Path(__file__).resolve().parents[2]
DR = ROOT / 'specs' / 'drafts'
FE1P = DR / 'sit_bip_0304_falcon_evaluation_committed_key.py'
R653P = DR / 'sit_bip_0304_r6_5_3_full_range_alpha_profile.py'
X86P = DR / 'sit_bip_0304_r6_5_3_x86_decode_profile.py'
L_TOP0, L_DENSE_HI, L_EXT, FAR_GAP, WIN = 685, 874, 1484, 256, 20
T1165_STOCK_NS = F('34273.4')
STAR = F(550467, 500000)
ALPHA_PUB = F(3459, 5000000)
FAL_H, N_W = 2306, 2513
LIM = F(6, 5) * FAL_H
TH_FU = (LIM - N_W * STAR) / N_W
PASSES, DENSE_REPS, FAR_REPS, STOCK_REPS = 5, 128, 32, 400
SEED = 0x653F2
FAMS = ['even', 'even_hdr', 'shuffled', 'multinomial', 'bimodal']
HDR = {'even_hdr', 'multinomial', 'bimodal'}
SCHEME = 'Falcon-padded-512'


def log(m):
    print('[rt-r653-f2 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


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
    return z3.Q(x.numerator, x.denominator)


def cpu_model():
    try:
        for line in Path('/proc/cpuinfo').read_text().splitlines():
            if line.startswith('model name'):
                return line.split(':', 1)[1].strip()
    except OSError:
        pass
    return platform.processor() or platform.machine()


def values_for(fam, fi, L, n, kcap):
    u = (L - 1) * 8 - 9 * n
    require(0 <= u <= kcap * n, 'unary budget at L=%d' % L)
    rng = random.Random(SEED * 1000003 + fi * 10007 + L)
    g = np.random.default_rng([SEED, fi, L])
    if fam in ('even', 'even_hdr', 'shuffled'):
        k = [u // n + (1 if i < u % n else 0) for i in range(n)]
        if fam == 'shuffled':
            rng.shuffle(k)
    elif fam == 'multinomial':
        slots = g.choice(n * kcap, size=u, replace=False)
        k = [int(x) for x in np.bincount(slots // kcap, minlength=n)]
    else:
        m, r = divmod(u, kcap)
        require(m + (1 if r else 0) <= n, 'bimodal does not fit at L=%d' % L)
        pos = [int(x) for x in g.permutation(n)]
        k = [0] * n
        for i in pos[:m]:
            k[i] = kcap
        if r:
            k[pos[m]] = r
    require(len(k) == n and sum(k) == u and min(k) >= 0 and max(k) <= kcap, 'run lengths invalid at %s/%d' % (fam, L))
    vals = []
    for ki in k:
        if fam not in HDR:
            vals.append(128 * ki)
            continue
        low = 0 if ki == kcap else rng.randrange(128)
        mag = 128 * ki + low
        neg = mag != 0 and rng.random() < 0.5
        vals.append(-mag if neg else mag)
    return vals


def main():
    fe = load('fe1_rt653f2', FE1P)
    r653 = load('r653_rt653f2', R653P)
    x86 = load('x86_rt653f2', X86P)
    S = r653.setup()
    enc = S['enc']
    require(F(S['M'].ALPHA_PUB) == ALPHA_PUB, 'ALPHA_PUB moved: %s' % S['M'].ALPHA_PUB)
    require(S['star'] == STAR, 'C_STAR_BAND_PUB moved: %s' % S['star'])
    bound, q, n = fe.S1_BOUND, fe.Q, fe.N
    kcap = bound // 128
    require(kcap == 48 and n == 512 and fe.OP_TAG == 0xd1 and enc == 3585,
            'FE-1 constants moved: kcap %d n %d enc %d' % (kcap, n, enc))
    require(TH_FU == F(276429, 1256500000), 'margin moved: %s' % TH_FU)
    core = max(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    log('setup: ENC_MAX_OP %d, ALPHA_PUB %s, margin %s FU per disclosure, core %d' % (enc, ALPHA_PUB, TH_FU, core))

    lens = list(range(L_TOP0, enc + 1))
    probes = [L_TOP0, L_DENSE_HI, L_EXT, enc]
    ops = {f: {} for f in FAMS}
    pyvals = {}
    for fi, f in enumerate(FAMS):
        for L in lens:
            v = values_for(f, fi, L, n, kcap)
            op = bytes([fe.OP_TAG]) + fe.encode_signed(v)
            require(len(op) == L, 'length %d != %d (%s)' % (len(op), L, f))
            ops[f][L] = op
            if L in probes:
                pyvals[(f, L)] = v
    log('built %d operands (%d encodings x %d lengths)' % (len(FAMS) * len(lens), len(FAMS), len(lens)))
    for L in probes:
        require(ops['even'][L] == x86.build(fe, L, kcap)[0], 'even encoding differs from Turn 1929 at %d' % L)
        for f in FAMS:
            vals, nb = fe.unpack_signed(ops[f][L][1:], bound)
            require(nb == L - 1 and list(vals) == pyvals[(f, L)], 'python decode mismatch %s/%d' % (f, L))

    with tempfile.TemporaryDirectory() as tmp:
        src, so = Path(tmp) / 'fe1dec.c', Path(tmp) / 'fe1dec.so'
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
        log('C decoder accepts all %d operands; Python oracle matches at %s' % (len(FAMS) * len(lens), probes))

        dec = {f: {L: [] for L in lens} for f in FAMS}
        pairs = [(f, L) for f in FAMS for L in lens]
        rng = random.Random(SEED)
        stock_pass = []
        with oqs.Signature(SCHEME) as signer, oqs.Signature(SCHEME) as ver:
            pk = signer.generate_keypair()
            msg = hashlib.sha256(b'Red-Team 0304-R653-F2 content audit').digest()
            sig = signer.sign(msg)
            require(ver.verify(msg, sig, pk), 'stock verify')
            require(not ver.verify(hashlib.sha256(msg).digest(), sig, pk), 'stock accepts wrong digest')
            for p in range(PASSES):
                t = time.thread_time_ns()
                for _ in range(STOCK_REPS):
                    ver.verify(msg, sig, pk)
                stock_pass.append((time.thread_time_ns() - t) / STOCK_REPS)
                order = pairs[:]
                rng.shuffle(order)
                for f, L in order:
                    reps = DENSE_REPS if L <= L_DENSE_HI else FAR_REPS
                    t = time.thread_time_ns()
                    s = lib.fe1_run(ops[f][L], L, bound, q, n, reps)
                    el = time.thread_time_ns() - t
                    require(s == reps * (L - 1) and el > 0, 'timed decode %s/%d' % (f, L))
                    dec[f][L].append(el / reps)
                log('pass %d/%d stock %.1f ns | dec(685) %s | dec(%d) %s' % (
                    p + 1, PASSES, stock_pass[-1], ' '.join('%s=%.0f' % (f, dec[f][L_TOP0][-1]) for f in FAMS),
                    enc, ' '.join('%s=%.0f' % (f, dec[f][enc][-1]) for f in FAMS)))

    stock_meas = F(round(statistics.median(stock_pass)))
    anchor = min(stock_meas, T1165_STOCK_NS)
    A = float(anchor)
    med = {f: {L: statistics.median(dec[f][L]) for L in lens} for f in FAMS}
    Ls = np.array(lens, dtype=float)
    far = Ls >= L_TOP0 + FAR_GAP
    e685 = med['even'][L_TOP0]

    fam_rep = {}
    for f in FAMS:
        y = np.array([med[f][L] for L in lens], dtype=float) / A
        d0 = med[f][L_TOP0]
        prof = {L: 1 + F(round(med[f][L] - d0)) / anchor for L in lens}
        a_raw = float(r653.alpha_from(prof, L_TOP0, lens)) if all(v > 0 for v in prof.values()) else None
        fam_rep[f] = {
            'decode_ns_median': {str(L): round(med[f][L], 1) for L in probes},
            'slope_ns_per_byte': round(float(np.polyfit(Ls, y * A, 1)[0]), 4),
            'alpha_least_squares': float(np.polyfit(Ls, y, 1)[0]),
            'alpha_far_own_baseline': float(np.max((y[far] - y[0]) / (Ls[far] - L_TOP0))),
            'alpha_far_vs_even_685': float(np.max((y[far] - e685 / A) / (Ls[far] - L_TOP0))),
            'alpha_raw_r6_5_3_b': a_raw,
        }

    env = {L: max(med[f][L] for f in FAMS) for L in lens}
    winners = {f: 0 for f in FAMS}
    for L in lens:
        winners[max(FAMS, key=lambda g: med[g][L])] += 1
    ye = np.array([env[L] for L in lens], dtype=float) / A
    alpha_env_far = float(np.max((ye[far] - e685 / A) / (Ls[far] - L_TOP0)))
    alpha_env_ls = float(np.polyfit(Ls, ye, 1)[0])

    def uplift(f, lo, hi):
        W = range(lo, hi + 1)
        per = [statistics.fmean([dec[f][L][p] - dec['even'][L][p] for L in W]) for p in range(PASSES)]
        return {'median_ns': statistics.median(per), 'passes_positive': sum(1 for x in per if x > 0),
                'per_pass_ns': [round(x, 2) for x in per]}

    others = [f for f in FAMS if f != 'even']
    up685 = {f: uplift(f, L_TOP0, L_TOP0 + WIN - 1) for f in others}
    up1484 = {f: uplift(f, L_EXT - WIN + 1, L_EXT) for f in others}
    up_enc = {f: uplift(f, enc - WIN + 1, enc) for f in others}
    worst = max(others, key=lambda f: up685[f]['median_ns'])
    U_ns = up685[worst]['median_ns']
    TH_NS = float(TH_FU * anchor)
    U_FU = F(str(round(U_ns, 3))) / anchor
    consistent = up685[worst]['passes_positive'] >= PASSES - 1
    breaks = U_FU > TH_FU and consistent
    implied_ratio = float(F(6, 5) * N_W * (STAR + max(U_FU, F(0))) / LIM)

    ratio_max, ratio_at = 0.0, None
    for lo in range(L_TOP0, enc + 1, 64):
        W = [L for L in lens if lo <= L < lo + 64]
        be = statistics.median([med['even'][L] for L in W])
        for f in others:
            rr = statistics.median([med[f][L] for L in W]) / be
            if rr > ratio_max:
                ratio_max, ratio_at = rr, [f, W[0], W[-1]]

    r, U = z3.Reals('r U')
    s1 = z3.Solver()
    s1.add(r <= zq(STAR), U >= 0, U <= zq(TH_FU), N_W * (r + U) > zq(LIM))
    z_margin = str(s1.check())
    require(z_margin == 'unsat', 'margin lemma not unsat: %s' % z_margin)
    s2 = z3.Solver()
    s2.add(r == zq(STAR), U == zq(TH_FU + F(1, 10 ** 12)), N_W * (r + U) > zq(LIM))
    z_tight = str(s2.check())
    require(z_tight == 'sat', 'margin not tight: %s' % z_tight)
    s3 = z3.Solver()
    s3.add(r == zq(STAR), U == zq(U_FU), N_W * (r + U) > zq(LIM))
    z_meas = str(s3.check())
    require((z_meas == 'sat') == (U_FU > TH_FU), 'z3 disagrees with exact arithmetic')
    log('z3: margin %s | margin+1e-12 %s | measured %s' % (z_margin, z_tight, z_meas))

    if breaks:
        finding = ('0304-R653-F2 OPEN: FE-1 decode cost depends on operand content. At 685 B the %s encoding costs %.1f ns '
                   'more than Turn 1929 even encoding (%d/%d passes), above the %.2f ns per-disclosure margin. A gate that '
                   'times r_FE(685) on the even encoding admits a block at %.5fx. Demand R6.5.3-h: r_FE(L) at every length '
                   'is the maximum over the five published encodings, or the decoder is made branch-free and shown '
                   'content-independent.' % (worst, U_ns, up685[worst]['passes_positive'], PASSES, TH_NS, implied_ratio))
    elif U_ns > 0 and consistent:
        finding = ('0304-R653-F2 within margin: the %s encoding is slower than the even encoding at 685 B by %.2f ns, '
                   'below the %.2f ns per-disclosure margin. Demand R6.5.3-h stands as a non-blocking hardening: time the '
                   'max over encodings.' % (worst, U_ns, TH_NS))
    else:
        finding = ('0304-R653-F2 not observed on this host: no tested encoding is consistently slower than the even '
                   'encoding at 685 B (worst %s %+.2f ns, %d/%d passes positive; margin %.2f ns).'
                   % (worst, U_ns, up685[worst]['passes_positive'], PASSES, TH_NS))
    alpha_note = ('alpha on the per-length max over encodings: far-chord %.6f, least-squares %.6f vs ALPHA_PUB %.6f -> %s.'
                  % (alpha_env_far, alpha_env_ls, float(ALPHA_PUB),
                     'within' if alpha_env_far <= float(ALPHA_PUB) else 'EXCEEDS (L3 fails; C_FE must be repriced)'))

    runtime = time.monotonic() - T0
    require(runtime < 175, 'runtime %.1f s' % runtime)
    report = {
        'audit': 'Red-Team 0304-R653-F2: content dependence of FE-1 operand decode under R6.5.3',
        'source_sha256': sha(__file__), 'x86_profile_sha256': sha(X86P), 'r6_5_3_sha256': sha(R653P),
        'fe1_sha256': sha(FE1P), 'decoder_c_sha256': hashlib.sha256(x86.C_SRC.encode()).hexdigest(),
        'host': {'cpu': cpu_model(), 'machine': platform.machine(), 'core': core},
        'encodings': FAMS, 'lengths_measured': len(lens), 'passes': PASSES,
        'reps': {'dense_685_874': DENSE_REPS, 'above_874': FAR_REPS, 'stock': STOCK_REPS},
        'stock_ns': {'same_run_median': float(stock_meas), 't1165_native': float(T1165_STOCK_NS), 'anchor_used': A},
        'per_encoding': fam_rep,
        'envelope': {'alpha_far_vs_even_685': alpha_env_far, 'alpha_least_squares': alpha_env_ls,
                     'ALPHA_PUB': float(ALPHA_PUB), 'slowest_encoding_count_by_length': winners,
                     'max_64B_window_ratio_vs_even': ratio_max, 'max_ratio_window': ratio_at},
        'uplift_vs_even_ns': {'band_top_685_704': up685, 'ext_1465_1484': up1484, 'enc_max_window': up_enc},
        'block_test': {'margin_fu_exact': str(TH_FU), 'margin_ns': TH_NS, 'worst_encoding': worst,
                       'worst_uplift_ns': U_ns, 'worst_uplift_fu': float(U_FU), 'consistent': consistent,
                       'breaks_1_2x_if_gate_times_even': breaks, 'implied_ratio_row_at_limit': implied_ratio,
                       'z3': {'margin_lemma': z_margin, 'margin_plus_eps': z_tight, 'measured_uplift_overrun': z_meas,
                              'z3_version': z3.get_version_string()}},
        'findings': [finding, alpha_note],
        'release_blocking': False,
        'status': 'PASS', 'runtime_s': round(runtime, 2),
        'scope': ('One x86 host, one pinned core, Turn 1929 C99 decoder of the length-dependent FE-1 work only, five '
                  'attacker-chosen encodings of equal length. Fixed-size FE-1 work is not content-dependent and is not '
                  're-timed. Other decoder implementations and ARM64 are not covered. FE-1 is not in v1.0.'),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS: 0304-R653-F2 | %d encodings x %d lengths | band-top worst %s %+.2f ns vs margin %.2f ns (%d/%d passes) | '
          'alpha env far %.6f ls %.6f vs ALPHA_PUB %.6f | max 64-B ratio %.3f | z3 %s/%s/%s | %.1f s'
          % (len(FAMS), len(lens), worst, U_ns, TH_NS, up685[worst]['passes_positive'], PASSES, alpha_env_far,
             alpha_env_ls, float(ALPHA_PUB), ratio_max, z_margin, z_tight, z_meas, runtime))


if __name__ == '__main__':
    main()
