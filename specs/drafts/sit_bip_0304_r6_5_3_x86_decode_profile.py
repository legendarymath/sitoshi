#!/usr/bin/env python3
'''SIT-BIP-0304 R6.5.3 x86 evidence: measured FE-1 operand-decode work profile, per byte, 685 B to ENC_MAX_OP.

R6.5.3 (Turn 1924) requires gate (d) trials to report r_FE(L) from the 685-byte band top to ENC_MAX_OP and derives
alpha from that profile. Every profile so far was synthetic. This script measures the length-dependent part of FE-1
verification (s1 unary decode with range checks, the padding check and the zero-slot tail scan) in native C99 on
one pinned core at every operand length 685..ENC_MAX_OP, and divides by a stock liboqs Falcon-padded-512 verify.

Conservative construction. Operands are decoded even when s1 would later fail the norm bound (the norm check runs
after decode), and lengths beyond the s1 range limit are filled with tail words. This over-approximates attacker
control, so the measured alpha is an upper bound on the decode component. Fixed-size work (HashToPoint, NTTs,
divisions, commitment hash) does not depend on L and cancels in alpha. The stock divisor is the smaller of the
same-run Python-bound verify and Turn 1165's native 34,273.4 ns, which can only raise alpha.

Reports alpha_raw (R6.5.3-b applied unchanged to per-byte medians; a per-byte profile needs no bracket
assumption), alpha_ls (least-squares slope), alpha_far (chords at least 256 B long) and the 685-B noise band.
0 consensus bytes. No rule text changes. This is not a full gate (d) trial: r_fe_685, mu_ins, rho_ref and ARM64
are not measured here.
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

T0 = time.monotonic()
ROOT = Path(__file__).resolve().parents[2]
DR = ROOT / 'specs' / 'drafts'
FE1P = DR / 'sit_bip_0304_falcon_evaluation_committed_key.py'
R653P = DR / 'sit_bip_0304_r6_5_3_full_range_alpha_profile.py'
L_TOP0, L_DENSE_HI, FAR_GAP = 685, 874, 256
T1165_STOCK_NS = F('34273.4')
T1165_SLOPE = (F('9551.5') - F('3425.1')) / (1730 - 577) / T1165_STOCK_NS
PASSES, DENSE_REPS, FAR_REPS, STOCK_REPS = 7, 256, 32, 400
SEED = 0x6530D
SCHEME = 'Falcon-padded-512'

C_SRC = '''
#include <stdint.h>
#include <stddef.h>
static volatile long long sink;
static int bit(const uint8_t *d, size_t p) { return (d[p >> 3] >> (7 - (p & 7))) & 1; }
int fe1_decode(const uint8_t *op, size_t len, int bound, int q, int n) {
    if (len < 1 || op[0] != 0xd1) return -1;
    const uint8_t *d = op + 1;
    size_t nb = len - 1, nbits = nb * 8, pos = 0;
    long long acc = 0;
    for (int i = 0; i < n; i++) {
        if (pos + 8 > nbits) return -2;
        int byte = 0;
        for (int k = 0; k < 8; k++) byte = (byte << 1) | bit(d, pos + k);
        pos += 8;
        int sign = byte >> 7, mag = byte & 127;
        for (;;) {
            if (pos >= nbits) return -3;
            int b = bit(d, pos);
            pos++;
            if (b) break;
            mag += 128;
            if (mag > bound) return -4;
        }
        if (sign && mag == 0) return -5;
        acc += sign ? -mag : mag;
    }
    size_t n1 = (pos + 7) / 8;
    for (size_t p = pos; p < n1 * 8; p++) if (bit(d, p)) return -6;
    size_t tl = nb - n1;
    for (size_t j = 0; j + 1 < tl; j += 2) {
        unsigned v = ((unsigned)d[n1 + j] << 8) | d[n1 + j + 1];
        if (v >= (unsigned)q) return -7;
        acc += v;
    }
    sink += acc;
    return (int)n1;
}
long long fe1_run(const uint8_t *op, size_t len, int bound, int q, int n, int reps) {
    long long s = 0;
    for (int r = 0; r < reps; r++) {
        const uint8_t * volatile opv = op;
        s += fe1_decode(opv, len, bound, q, n);
    }
    return s;
}
'''


def log(m):
    print('[r6.5.3-x86 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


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


def build(fe, L, kcap):
    n = fe.N
    base = 9 * n
    s1max = 1 + (base + kcap * n + 7) // 8
    u = (L - 1) * 8 - base if L <= s1max else kcap * n
    require(0 <= u <= kcap * n, 'unary budget at L=%d' % L)
    k = [u // n + (1 if i < u % n else 0) for i in range(n)]
    s1 = fe.encode_signed([128 * x for x in k])
    op = bytes([fe.OP_TAG]) + s1
    require(len(op) <= L, 'operand longer than L=%d' % L)
    return op + bytes(L - len(op)), len(s1), s1max


def cpu_model():
    try:
        for line in Path('/proc/cpuinfo').read_text().splitlines():
            if line.startswith('model name'):
                return line.split(':', 1)[1].strip()
    except OSError:
        pass
    return platform.processor() or platform.machine()


def main():
    fe = load('fe1_for_r653x', FE1P)
    r653 = load('r653_for_x86', R653P)
    S = r653.setup()
    enc, apub = S['enc'], F(S['M'].ALPHA_PUB)
    bound, q, n = fe.S1_BOUND, fe.Q, fe.N
    kcap = bound // 128
    require(kcap >= 1 and fe.OP_TAG == 0xd1 and enc > L_DENSE_HI, 'FE-1 operand constants moved')
    core = max(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    log('setup: ENC_MAX_OP %d, ALPHA_PUB %.6f, S1_BOUND %d, core %d' % (enc, float(apub), bound, core))

    lens = list(range(L_TOP0, enc + 1))
    ops, n1s, s1max = {}, {}, None
    for L in lens:
        ops[L], n1s[L], s1max = build(fe, L, kcap)

    with tempfile.TemporaryDirectory() as tmp:
        src, so = Path(tmp) / 'fe1dec.c', Path(tmp) / 'fe1dec.so'
        src.write_text(C_SRC)
        subprocess.run(['gcc', '-O2', '-std=c99', '-fPIC', '-shared', str(src), '-o', str(so)], check=True)
        lib = ct.CDLL(str(so))
        lib.fe1_decode.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_int, ct.c_int, ct.c_int]
        lib.fe1_decode.restype = ct.c_int
        lib.fe1_run.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_int, ct.c_int, ct.c_int, ct.c_int]
        lib.fe1_run.restype = ct.c_longlong

        probes = sorted({L_TOP0, L_DENSE_HI, min(s1max, enc), min(s1max + 1, enc), enc})
        for L in probes:
            _, nb = fe.unpack_signed(ops[L][1:], bound)
            require(nb == n1s[L], 'python n1 mismatch at %d' % L)
            require(lib.fe1_decode(ops[L], L, bound, q, n) == nb, 'C n1 mismatch at %d' % L)
        require(lib.fe1_decode(bytes([0xd0]) + ops[L_TOP0][1:], L_TOP0, bound, q, n) == -1, 'wrong tag accepted')
        require(lib.fe1_decode(ops[L_TOP0], L_TOP0, 127, q, n) == -4, 'range check missing')
        tail_checked = False
        if enc - 1 - n1s[enc] >= 2:
            bad = bytearray(ops[enc])
            bad[1 + n1s[enc]] = 255
            bad[2 + n1s[enc]] = 255
            require(lib.fe1_decode(bytes(bad), enc, bound, q, n) == -7, 'tail range check missing')
            tail_checked = True
        log('decoder agrees with normative Python at %s; s1 range limit %d B' % (probes, s1max))

        stock_pass, dec = [], {L: [] for L in lens}
        rng = random.Random(SEED)
        with oqs.Signature(SCHEME) as signer, oqs.Signature(SCHEME) as ver:
            pk = signer.generate_keypair()
            msg = hashlib.sha256(b'SIT-BIP-0304 R6.5.3 x86 decode profile').digest()
            sig = signer.sign(msg)
            require(ver.verify(msg, sig, pk), 'stock verify')
            require(not ver.verify(hashlib.sha256(msg).digest(), sig, pk), 'stock verify accepts wrong digest')
            for p in range(PASSES):
                t = time.thread_time_ns()
                for _ in range(STOCK_REPS):
                    ver.verify(msg, sig, pk)
                stock_pass.append((time.thread_time_ns() - t) / STOCK_REPS)
                order = lens[:]
                rng.shuffle(order)
                for L in order:
                    reps = DENSE_REPS if L <= L_DENSE_HI else FAR_REPS
                    t = time.thread_time_ns()
                    s = lib.fe1_run(ops[L], L, bound, q, n, reps)
                    el = time.thread_time_ns() - t
                    require(s == reps * n1s[L] and el > 0, 'timed decode at %d' % L)
                    dec[L].append(el / reps)
                log('pass %d/%d stock %.1f ns, dec(685) %.1f ns, dec(%d) %.1f ns'
                    % (p + 1, PASSES, stock_pass[-1], dec[L_TOP0][-1], enc, dec[enc][-1]))

    stock_meas = F(round(statistics.median(stock_pass)))
    anchor = min(stock_meas, T1165_STOCK_NS)
    med = {L: statistics.median(v) for L, v in dec.items()}
    d0 = med[L_TOP0]
    require(med[enc] > d0, 'decode work at ENC_MAX_OP not above 685 B')
    prof = {L: 1 + F(round(med[L] - d0)) / anchor for L in lens}
    require(all(v > 0 for v in prof.values()), 'non-positive profile value')
    alpha_raw = r653.alpha_from(prof, L_TOP0, sorted(prof))

    Ls = np.array(lens, dtype=float)
    y = np.array([med[L] for L in lens], dtype=float) / float(anchor)
    alpha_ls = float(np.polyfit(Ls, y, 1)[0])
    far = Ls >= L_TOP0 + FAR_GAP
    alpha_far = float(np.max((y[far] - y[0]) / (Ls[far] - L_TOP0)))
    alpha_T = []
    for i in range(L_DENSE_HI - L_TOP0):
        alpha_T.append(float(np.max((y[i + 1:] - y[i]) / (Ls[i + 1:] - Ls[i]))))
    alpha_T_max = max(max(alpha_T), 0.0)
    noise685 = (max(dec[L_TOP0]) - min(dec[L_TOP0])) / float(anchor)
    s1_hi = min(s1max, enc)
    m_s1 = (Ls <= s1_hi)
    slope_s1_ns = float(np.polyfit(Ls[m_s1], y[m_s1] * float(anchor), 1)[0])
    slope_tail_ns = None
    if s1max < enc - 8:
        m_t = Ls > s1max
        slope_tail_ns = round(float(np.polyfit(Ls[m_t], y[m_t] * float(anchor), 1)[0]), 4)

    a_raw = float(alpha_raw)
    ap = float(apub)
    verdicts = {'raw_within_alpha_pub': alpha_raw <= apub, 'far_within_alpha_pub': alpha_far <= ap,
                'ls_within_alpha_pub': alpha_ls <= ap, 'band_top_sweep_within_alpha_pub': alpha_T_max <= ap}
    if verdicts['raw_within_alpha_pub']:
        finding = 'Measured x86 decode profile passes R6.5.3-b unchanged: alpha_raw %.6f <= ALPHA_PUB %.6f.' % (a_raw, ap)
    elif verdicts['far_within_alpha_pub']:
        finding = ('R6.5.3-b on per-byte medians exceeds ALPHA_PUB (%.6f) while chords >= %d B stay within it (%.6f): '
                   'short chords near T amplify timing noise. R6.5.3 needs a noise clause before gate (d) can use '
                   'real per-byte data.' % (a_raw, FAR_GAP, alpha_far))
    else:
        finding = ('Measured x86 decode slope exceeds ALPHA_PUB even on chords >= %d B (%.6f > %.6f): '
                   'the L3 slope assumption fails on this host and C_FE must be repriced.' % (FAR_GAP, alpha_far, ap))

    runtime = time.monotonic() - T0
    require(runtime < 175, 'runtime %.1f s' % runtime)
    report = {
        'spec': 'SIT-BIP-0304 R6.5.3 x86 evidence: measured FE-1 decode-work profile 685..ENC_MAX_OP; 0 consensus bytes',
        'source_sha256': sha(__file__), 'r6_5_3_sha256': sha(R653P), 'fe1_sha256': sha(FE1P),
        'host': {'cpu': cpu_model(), 'machine': platform.machine(), 'core': core},
        'ENC_MAX_OP': enc, 'S1_BOUND': bound, 's1_range_limit_bytes': s1max, 'lengths_measured': len(lens),
        'passes': PASSES, 'reps': {'dense_685_874': DENSE_REPS, 'above_874': FAR_REPS, 'stock': STOCK_REPS},
        'decoder_checks': {'probes_vs_python': probes, 'wrong_tag': True, 'range': True, 'tail_range': tail_checked},
        'stock_ns': {'same_run_median': float(stock_meas), 't1165_native': float(T1165_STOCK_NS), 'anchor_used': float(anchor)},
        'decode_ns_median': {str(L): round(med[L], 1) for L in sorted({L_TOP0, L_DENSE_HI, s1_hi, enc})},
        'decode_slope_ns_per_byte': {'s1_region': round(slope_s1_ns, 4), 'tail_region': slope_tail_ns},
        'alpha': {'raw_r6_5_3_b': a_raw, 'raw_exact': str(alpha_raw), 'least_squares': alpha_ls,
                  'far_chords_ge_%d_B' % FAR_GAP: alpha_far, 'max_over_band_tops_685_873': alpha_T_max,
                  'ALPHA_PUB': ap, 't1165_slope': float(T1165_SLOPE)},
        'noise_685_range_stock_units': noise685,
        'verdicts': verdicts, 'finding': finding,
        'status': 'PASS', 'runtime_s': round(runtime, 2),
        'scope': ('One x86 host, one pinned core, native C99 decoder of the length-dependent FE-1 work only. Operands '
                  'ignore the norm bound and use tail words beyond the s1 range, so alpha is an upper bound for decode. '
                  'Not a full gate (d) trial: r_fe_685, mu_ins, rho_ref and ARM64 unmeasured. FE-1 is not in v0.9.'),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS: R6.5.3 x86 decode profile | %d lengths 685..%d | alpha raw %.6f ls %.6f far %.6f vs ALPHA_PUB %.6f '
          '(T1165 %.6f) | stock %.0f ns | %.1f s' % (len(lens), enc, a_raw, alpha_ls, alpha_far, ap,
                                                      float(T1165_SLOPE), float(anchor), runtime))


if __name__ == '__main__':
    main()
