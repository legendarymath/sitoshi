#!/usr/bin/env python3
'''SIT-BIP-0304 R6.5.4: FE-1 per-byte surcharge K_FE = 3 and a content-envelope alpha gate (answers 0304-R653-F2).

0 new consensus bytes. C_FE = 1,591 WU and C_STAR_BAND_PUB = 550467/500000 are unchanged.

Normative text:
  R6.5.4-a Charge. An FE-1 operand of L bytes (685 <= L <= ENC_MAX_OP) is charged
           charge(L) = C_FE + (K_FE - 1) * (L - 685) WU, with K_FE = 3.
           Each byte above the band top costs K_FE WU: 1 WU of witness weight plus a 2 WU surcharge.
  R6.5.4-b Envelope. r_env(L) is the maximum, over the five Red-Team F2 encodings (even, even_hdr, shuffled,
           multinomial, bimodal), of the median decode time at length L. alpha_env is the exact maximum chord
           (r_env(L) - r_env(685)) / (L - 685) over every L in 686..ENC_MAX_OP, in Falcon-verify units.
  R6.5.4-c Gate. ADOPT requires alpha_env <= K_FE * ALPHA_PUB = 10377/5000000 and a worst-encoding uplift over
           the even encoding at 685..704 B of at most TH_FU = 276429/1256500000 FU per disclosure. A larger
           uplift gives REPRICE (C_FE must rise); a larger alpha_env gives REJECT.
  The per-byte coverage rule of R6.5.3-g and its no-chord-floor rule R6.5.3-h stay in force. R6.5.4 replaces only
  the alpha <= ALPHA_PUB condition.

Why K_FE = 3: Turn 1937 measured alpha = 0.001386 against ALPHA_PUB = 0.0006918 (about 2.0035x). K_FE = 2 admits
alpha <= 0.0013836, which that measurement already exceeds. K_FE = 3 admits alpha <= 0.0020754.

Parts:
  A  exact block bound: enumerate every band-top count n = 0..2,513 with the most extension bytes the charge
     allows, for K = 1, 2, 3; integer Z3 for the same bound, including the exact admissible alpha*.
  B  content envelope: time the five F2 encodings at all 2,901 lengths on one pinned core. The operands are
     byte-identical to Red-Team's because they come from its values_for. R6.5.4-c is evaluated, and the
     verdict is reported, not assumed.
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

import z3

T0 = time.monotonic()
ROOT = Path(__file__).resolve().parents[2]
DR = ROOT / 'specs' / 'drafts'
FE1P = DR / 'sit_bip_0304_falcon_evaluation_committed_key.py'
R653P = DR / 'sit_bip_0304_r6_5_3_full_range_alpha_profile.py'
X86P = DR / 'sit_bip_0304_r6_5_3_x86_decode_profile.py'
RTF2P = ROOT / 'implementation' / 'redteam' / 'sit_bip_0304_r653_f2_content_dependent_decode_audit.py'

L_TOP0, L_DENSE_HI, WIN = 685, 874, 20
C_FE, ROOM, FAL_H = 1591, 3998982, 2306
N_W, X_W = ROOM // C_FE, ROOM % C_FE
ALPHA_PUB = F(3459, 5000000)
STAR = F(550467, 500000)
LIM = F(6, 5) * FAL_H
TH_FU = (LIM - N_W * STAR) / N_W
K_FE = 3
ALPHA_T1937 = F('0.001386')
T1165_STOCK_NS = F('34273.4')
PASSES, DENSE_REPS, FAR_REPS, STOCK_REPS = 3, 128, 32, 400
SEED = 0x6540
FAMS = ['even', 'even_hdr', 'shuffled', 'multinomial', 'bimodal']
SCHEME = 'Falcon-padded-512'
PROBES = (685, 874, 1484, 3585)


def log(m):
    print('[r6.5.4 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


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


def charge(L, K=K_FE):
    return C_FE + (K - 1) * (L - L_TOP0)


def bmax(n, K, enc):
    return min((ROOM - n * C_FE) // K, n * (enc - L_TOP0))


def max_work(K, alpha, enc, star=STAR):
    best = None
    for n in range(N_W + 1):
        B = bmax(n, K, enc)
        w = n * star + alpha * B
        if best is None or w > best[0]:
            best = (w, n, B)
    return best


def alpha_star(K, enc):
    a = None
    for n in range(1, N_W + 1):
        B = bmax(n, K, enc)
        if B > 0:
            v = (LIM - n * STAR) / B
            if a is None or v < a:
                a = v
    return a


def z3_overrun(K, alpha, enc):
    n, B = z3.Ints('n B')
    s = z3.Solver()
    s.add(n >= 0, n <= N_W, B >= 0, B <= n * (enc - L_TOP0), C_FE * n + K * B <= ROOM,
          zq(STAR) * z3.ToReal(n) + zq(alpha) * z3.ToReal(B) > zq(LIM))
    return str(s.check())


def part_a(enc):
    require((N_W, X_W) == (2513, 799), 'witness geometry moved')
    require(N_W * STAR <= LIM, 'band-top block already above 1.2x')
    require(TH_FU == F(276429, 1256500000), 'margin moved: %s' % TH_FU)
    out = {}
    for K in (1, 2, 3):
        a_s = alpha_star(K, enc)
        a_g = K * ALPHA_PUB
        w_g, n_g, B_g = max_work(K, a_g, enc)
        w_t, n_t, B_t = max_work(K, ALPHA_T1937, enc)
        r = {
            'alpha_gate': str(a_g), 'alpha_gate_float': float(a_g),
            'alpha_star_exact': str(a_s), 'alpha_star_float': float(a_s),
            'gate_within_star': bool(a_g <= a_s),
            'ratio_at_gate': float(F(6, 5) * w_g / LIM), 'worst_at_gate_n_B': [n_g, B_g],
            'ratio_at_t1937_alpha': float(F(6, 5) * w_t / LIM), 'worst_at_t1937_n_B': [n_t, B_t],
            't1937_overruns': bool(w_t > LIM),
            'z3_gate_overrun': z3_overrun(K, a_g, enc),
            'z3_t1937_overrun': z3_overrun(K, ALPHA_T1937, enc),
            'z3_star_overrun': z3_overrun(K, a_s, enc),
            'z3_star_plus_1e-9_overrun': z3_overrun(K, a_s + F(1, 10 ** 9), enc),
        }
        require(r['gate_within_star'] and w_g <= LIM, 'K=%d gate admits an overrun' % K)
        require(r['z3_gate_overrun'] == 'unsat' and r['z3_star_overrun'] == 'unsat'
                and r['z3_star_plus_1e-9_overrun'] == 'sat', 'K=%d z3 %s' % (K, r))
        require((r['z3_t1937_overrun'] == 'sat') == r['t1937_overruns'], 'K=%d z3 disagrees with enumeration' % K)
        out[str(K)] = r
    got = {K: out[str(K)]['t1937_overruns'] for K in (1, 2, 3)}
    require(got == {1: True, 2: True, 3: False}, 'Turn 1937 alpha table: %s' % got)
    out['charges_K3_wu'] = {str(L): charge(L) for L in PROBES}
    out['z3_version'] = z3.get_version_string()
    return out


def cpu_model():
    try:
        for line in Path('/proc/cpuinfo').read_text().splitlines():
            if line.startswith('model name'):
                return line.split(':', 1)[1].strip()
    except OSError:
        pass
    return platform.processor() or platform.machine()


def part_b(S, fe, x86, rt):
    import oqs
    enc = S['enc']
    bound, q, n = fe.S1_BOUND, fe.Q, fe.N
    kcap = bound // 128
    require(kcap == 48 and n == 512 and enc == 3585, 'FE-1 constants moved: kcap %d n %d enc %d' % (kcap, n, enc))
    lens = list(range(L_TOP0, enc + 1))
    ops = {f: {} for f in FAMS}
    for fi, f in enumerate(FAMS):
        for L in lens:
            v = rt.values_for(f, fi, L, n, kcap)
            op = bytes([fe.OP_TAG]) + fe.encode_signed(v)
            require(len(op) == L, 'length %d != %d (%s)' % (len(op), L, f))
            ops[f][L] = op
            if L in PROBES:
                vals, nb = fe.unpack_signed(op[1:], bound)
                require(nb == L - 1 and list(vals) == list(v), 'python decode mismatch %s/%d' % (f, L))
    for L in PROBES:
        require(ops['even'][L] == x86.build(fe, L, kcap)[0], 'even encoding differs from Turn 1929 at %d' % L)
    log('built %d operands; even encoding matches Turn 1929 at %s' % (len(FAMS) * len(lens), list(PROBES)))
    core = max(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    dec = {f: {L: [] for L in lens} for f in FAMS}
    stock = []
    with tempfile.TemporaryDirectory() as tmp:
        src, so = Path(tmp) / 'fe1e.c', Path(tmp) / 'fe1e.so'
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
            msg = hashlib.sha256(b'SIT-BIP-0304 R6.5.4 content envelope').digest()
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
                log('pass %d/%d stock %.1f ns' % (p + 1, PASSES, stock[-1]))

    stock_med = F(round(statistics.median(stock)))
    anchor = min(stock_med, T1165_STOCK_NS)
    med = {f: {L: F(round(statistics.median(dec[f][L]) * 10), 10) for L in lens} for f in FAMS}
    env = {L: max(med[f][L] for f in FAMS) for L in lens}

    def chord(prof):
        base, best, at = prof[L_TOP0], None, None
        for L in lens[1:]:
            s = (prof[L] - base) / (L - L_TOP0)
            if best is None or s > best:
                best, at = s, L
        return best / anchor, at

    a_env, L_env = chord(env)
    fam = {}
    for f in FAMS:
        a, at = chord(med[f])
        fam[f] = {'alpha_685': float(a), 'argmax_L': at,
                  'decode_ns_median': {str(L): float(med[f][L]) for L in PROBES}}
    winners = {f: 0 for f in FAMS}
    for L in lens:
        winners[max(FAMS, key=lambda g: med[g][L])] += 1

    def uplift(f):
        W = range(L_TOP0, L_TOP0 + WIN)
        per = [statistics.fmean([dec[f][L][p] - dec['even'][L][p] for L in W]) for p in range(PASSES)]
        return statistics.median(per), sum(1 for x in per if x > 0), per

    ups = {f: uplift(f) for f in FAMS if f != 'even'}
    worst = max(ups, key=lambda f: ups[f][0])
    U_ns, pos, per = ups[worst]
    U_FU = F(str(round(U_ns, 3))) / anchor
    consistent = pos >= PASSES - 1
    g1 = a_env <= K_FE * ALPHA_PUB
    g2 = not (U_FU > TH_FU and consistent)
    verdict = 'REJECT' if not g1 else ('ADOPT' if g2 else 'REPRICE')
    k_min = max(1, math.ceil(a_env / ALPHA_PUB)) if a_env > 0 else 1
    a_m = max(a_env, F(0))
    star_m = STAR + max(U_FU, F(0))
    blocks = {}
    for K in (1, 2, 3):
        w, nn, BB = max_work(K, a_m, enc, star=star_m)
        blocks[str(K)] = {'ratio': float(F(6, 5) * w / LIM), 'n_B': [nn, BB]}
    return {
        'host': {'cpu': cpu_model(), 'machine': platform.machine(), 'core': core},
        'encodings': FAMS, 'lengths': len(lens), 'passes': PASSES,
        'reps': {'dense_685_874': DENSE_REPS, 'above_874': FAR_REPS, 'stock': STOCK_REPS},
        'stock_ns': {'same_run_median': float(stock_med), 't1165_native': float(T1165_STOCK_NS), 'anchor_used': float(anchor)},
        'alpha_env': float(a_env), 'alpha_env_exact': str(a_env), 'alpha_env_argmax_L': L_env,
        'alpha_gate_K3': float(K_FE * ALPHA_PUB), 'k_min_integer': k_min,
        'per_encoding': fam, 'slowest_encoding_count_by_length': winners,
        'band_top_uplift': {'worst_encoding': worst, 'median_ns': U_ns, 'passes_positive': pos,
                            'per_pass_ns': [round(x, 2) for x in per], 'uplift_fu': float(U_FU),
                            'margin_fu': float(TH_FU), 'margin_ns': float(TH_FU * anchor), 'consistent': consistent},
        'gate': {'G1_alpha_env_within_K3': bool(g1), 'G2_band_top_uplift_within_margin': bool(g2)},
        'verdict': verdict,
        'measured_block_ratio_by_K': blocks,
        'scope': ('One host, one pinned core, Turn 1929 C99 decoder of the length-dependent FE-1 work only; five '
                  'attacker-chosen encodings per length; operands ignore the norm bound, so they over-approximate '
                  'decode work. Fixed-size FE-1 work, ARM64 (T-304A) and mixed FE-1/other-class blocks are not covered.'),
    }


def main():
    for p in (FE1P, R653P, X86P, RTF2P):
        require(p.exists(), 'missing %s' % p)
    fe = load('fe1_for_654', FE1P)
    r653 = load('r653_for_654', R653P)
    x86 = load('x86_for_654', X86P)
    rt = load('rtf2_for_654', RTF2P)
    S = r653.setup()
    enc = S['enc']
    require(F(S['M'].ALPHA_PUB) == ALPHA_PUB, 'ALPHA_PUB moved: %s' % S['M'].ALPHA_PUB)
    require(S['star'] == STAR, 'C_STAR_BAND_PUB moved: %s' % S['star'])
    a = part_a(enc)
    log('A: alpha* K1 %.7f K2 %.7f K3 %.7f | T1937 overrun K1 %s K2 %s K3 %s' % (
        a['1']['alpha_star_float'], a['2']['alpha_star_float'], a['3']['alpha_star_float'],
        a['1']['t1937_overruns'], a['2']['t1937_overruns'], a['3']['t1937_overruns']))
    b = part_b(S, fe, x86, rt)
    log('B: alpha_env %.6f at %d B vs gate %.6f | uplift %s %+.2f ns (margin %.2f ns) -> %s' % (
        b['alpha_env'], b['alpha_env_argmax_L'], b['alpha_gate_K3'], b['band_top_uplift']['worst_encoding'],
        b['band_top_uplift']['median_ns'], b['band_top_uplift']['margin_ns'], b['verdict']))
    runtime = time.monotonic() - T0
    require(runtime < 280, 'runtime %.1f s' % runtime)
    report = {'spec': 'SIT-BIP-0304 R6.5.4: K_FE = 3 per-byte FE-1 charge and five-encoding alpha envelope; 0 consensus bytes',
              'source_sha256': sha(__file__), 'fe1_sha256': sha(FE1P), 'r6_5_3_sha256': sha(R653P),
              'x86_profile_sha256': sha(X86P), 'redteam_r653_f2_sha256': sha(RTF2P),
              'ENC_MAX_OP': enc, 'K_FE': K_FE, 'ALPHA_PUB': str(ALPHA_PUB), 'C_STAR_BAND_PUB': str(STAR),
              'partA_block_bound': a, 'partB_content_envelope': b,
              'status': 'PASS', 'runtime_s': round(runtime, 2)}
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS: R6.5.4 | K_FE=3 gate alpha <= %.7f | A: alpha 0.001386 gives K1 %.7fx K2 %.7fx K3 %.7fx; z3 gate unsat for K=1,2,3 | '
          'B: alpha_env %.6f at %d B (k_min %d); band-top uplift %s %+.2f ns vs %.2f ns -> %s | %.1f s' % (
              float(K_FE * ALPHA_PUB), a['1']['ratio_at_t1937_alpha'], a['2']['ratio_at_t1937_alpha'],
              a['3']['ratio_at_t1937_alpha'], b['alpha_env'], b['alpha_env_argmax_L'], b['k_min_integer'],
              b['band_top_uplift']['worst_encoding'], b['band_top_uplift']['median_ns'],
              b['band_top_uplift']['margin_ns'], b['verdict'], runtime))


if __name__ == '__main__':
    main()
