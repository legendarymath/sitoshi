#!/usr/bin/env python3
'''Red-Team 0304-R656-F3: remove FE-1's content-dependent decode cost instead of repricing it.

Turns 1965 and 1970 showed that the Turn 1929 reference decoder (one bit per loop step, exit branch `if (b) break;`)
costs about +4,628 ns on distinct geometric 685 B operands, so C_FE = 1,602 WU fails and the room rule needs 1,982 WU.
That cost belongs to the decoder, not the FE-1 encoding. Every s1 coefficient is an 8-bit header, at most
kcap = 48 zeros and a terminating one: 57 bits. A 64-bit big-endian window shifted by (pos & 7) always holds 57 valid
bits, so one count-leading-zeros reads a whole run. A sentinel at window bit 57 caps the count at 49 (an invalid run).
Range, negative-zero and overrun conditions are OR-ed into one error word checked after all 512 coefficients, so
the coefficient loop has no data-dependent branch and consumes each run in O(1).

One pinned x86 core, one compiled library holding both decoders:
  A. Equivalence: valid pools plus bit-flip, truncation, extension, negative-zero, wrong-tag and random-body mutants.
     The constant-flow decoder must agree with the reference on accept/reject and n1 for every input, and its
     coefficient sum must equal the generator's values for every valid base operand.
  B. Timing: 4 attacker families x 256 distinct operands and geometric x 2,048 at 685 B, each against an even pool of
     equal footprint, both decoders in the same shuffled rounds; distinct geometric 3,585 B for the per-byte slope.
  C. Pricing under R6.5.6's mixed 4M-WU bound (u_mix(C) = C*ALPHA_PUB - STAR, binding since Turn 1964):
     U_bind = max over cells of max(2*median, round max). For the constant-flow decoder U_bind covers both the uplift
     over its own even pool and the absolute cost over the reference even pool that the 1,602 WU price used.
     C_req = ceil((STAR + U_bind)/ALPHA_PUB). Integer Z3 (R6.5.6 z3_exceeds, full mixed 4M blocks) must agree.
0 consensus bytes: encoding and accept set unchanged. FE-1 is not in v1.0.
'''
import ctypes as ct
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
import z3

T0 = time.monotonic()
ROOT = Path(__file__).resolve().parents[2]
F1P = ROOT / 'implementation' / 'redteam' / 'sit_bip_0304_r655_f1_distinct_operand_stream_audit.py'
R655P = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r6_5_5_band_top_content_reprice.py'
R656P = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r6_5_6_mixed_block_freeze.py'

L0, LF = 685, 3585
FAMS = ['geometric', 'multinomial', 'bimodal', 'shuffled12']
P, PBIG, PF = 256, 2048, 128
PASSES = {P: 4, PBIG: 1, PF: 2}
ROUNDS = 21
SEED = 0x656F3
C_NEW = 1602
BLOCK = 4000000
T1970 = {'c_native_room_rule': 1982, 'geo2048_uplift_ns': 4628.23}

BL_SRC = '''
#include <string.h>
static volatile long long sinkb;
static uint8_t fbuf[16384];
static inline uint64_t ld64be(const uint8_t *p) { uint64_t w; memcpy(&w, p, 8); return __builtin_bswap64(w); }
int fe1b_decode_acc(const uint8_t *op, size_t len, int bound, int q, int n, long long *acc_out) {
    if (len < 1 || len > 8192 || op[0] != 0xd1) return -1;
    size_t nb = len - 1;
    uint64_t nbits = (uint64_t)nb * 8, pos = 0;
    memcpy(fbuf, op + 1, nb);
    memset(fbuf + nb, 0, 16);
    unsigned err = 0;
    long long acc = 0;
    for (int i = 0; i < n; i++) {
        uint64_t off = pos >> 3;
        uint64_t safe = off <= nb ? off : nb;
        uint64_t w = ld64be(fbuf + safe) << (pos & 7);
        int header = (int)(w >> 56);
        int z = __builtin_clzll((w << 8) | (1ULL << 14));
        int sign = header >> 7;
        int mag = (header & 127) + 128 * z;
        err |= (unsigned)(z > 48) | (unsigned)(mag > bound) | (unsigned)(sign & (mag == 0));
        long long m = mag;
        acc += (m ^ -(long long)sign) + sign;
        pos += 9 + (uint64_t)z;
    }
    err |= (unsigned)(pos > nbits);
    if (err) return -2;
    size_t n1 = (size_t)((pos + 7) / 8);
    unsigned padbits = (unsigned)(n1 * 8 - pos);
    if (fbuf[n1 - 1] & ((1u << padbits) - 1u)) return -6;
    size_t tl = nb - n1;
    unsigned terr = 0;
    for (size_t j = 0; j + 1 < tl; j += 2) {
        unsigned v = ((unsigned)fbuf[n1 + j] << 8) | fbuf[n1 + j + 1];
        terr |= (unsigned)(v >= (unsigned)q);
        acc += v;
    }
    if (terr) return -7;
    sinkb += acc;
    if (acc_out) *acc_out = acc;
    return (int)n1;
}
long long fe1b_stream(const uint8_t *buf, size_t len, int count, int bound, int q, int n, int passes) {
    long long s = 0;
    for (int p = 0; p < passes; p++) {
        for (int i = 0; i < count; i++) {
            const uint8_t * volatile opv = buf + (size_t)i * len;
            s += fe1b_decode_acc(opv, len, bound, q, n, 0);
        }
    }
    return s;
}
'''


def log(m):
    print('[rt-r656-f3 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


def load_f1():
    if not F1P.exists():
        print('FAIL: missing ' + str(F1P))
        sys.exit(1)
    spec = importlib.util.spec_from_file_location('rt655f1_for_f3', str(F1P))
    mod = importlib.util.module_from_spec(spec)
    sys.modules['rt655f1_for_f3'] = mod
    spec.loader.exec_module(mod)
    return mod


def main():
    f1 = load_f1()
    require = f1.require
    r655 = f1.load('r655_rt656f3', R655P)
    r656 = f1.load('r656_rt656f3', R656P)
    M = r655.M
    require((r655.C_FE_NEW, r655.HEAD) == (C_NEW, 2), 'R6.5.5 constants moved')
    require(r656.C_FE == C_NEW and F(r656.ANCHOR) == F(r655.ANCHOR), 'R6.5.6 constants moved')
    fe = M.load('fe1_rt656f3', M.FE1P)
    x86 = M.load('x86_rt656f3', M.X86P)
    bound, q, n = fe.S1_BOUND, fe.Q, fe.N
    kcap = bound // 128
    require(kcap == 48 and n == 512 and fe.OP_TAG == 0xd1, 'FE-1 constants moved')
    require(8 + kcap + 1 <= 57, 'coefficient does not fit the 57-bit window')
    ANCH = F(r656.ANCHOR)
    u_mix_1602 = r656.u_mix(C_NEW)
    require(abs(float(u_mix_1602 * ANCH) - 251.21) < 0.01, 'u_mix(1602) %.3f ns != Turn 1964 251.21' % float(u_mix_1602 * ANCH))

    # ---- pools
    pools = {}

    def fam_pool(fam, L, cnt, tag):
        out = []
        for i in range(cnt):
            g = np.random.default_rng([SEED, tag, L, cnt, i])
            rng = random.Random(SEED * 1000003 + tag * 100003 + L * 1009 + cnt * 31 + i)
            v = f1.with_headers(f1.gen_k(fam, L, n, kcap, g), kcap, rng)
            op = bytes([fe.OP_TAG]) + fe.encode_signed(v)
            require(len(op) == L, 'length %d != %d (%s)' % (len(op), L, fam))
            out.append((op, v))
        require(len(set(o for o, _ in out)) == cnt, '%s/%d/%d not distinct' % (fam, L, cnt))
        return out

    for ti, fam in enumerate(FAMS):
        pools[(fam, L0, P)] = fam_pool(fam, L0, P, ti)
    pools[('geometric', L0, PBIG)] = fam_pool('geometric', L0, PBIG, 10)
    pools[('geometric', LF, PF)] = fam_pool('geometric', LF, PF, 11)
    ev685 = x86.build(fe, L0, kcap)[0]
    evf = x86.build(fe, LF, kcap)[0]
    require(len(ev685) == L0 and len(evf) == LF, 'even lengths')
    pools[('even', L0, P)] = [(ev685, None)] * P
    pools[('even', L0, PBIG)] = [(ev685, None)] * PBIG
    pools[('even', LF, PF)] = [(evf, None)] * PF
    for key, lst in pools.items():
        if key[0] != 'even':
            for op, v in lst[:2]:
                vals, _ = fe.unpack_signed(op[1:], bound)
                require(list(vals) == list(v), 'python decode %s' % (key,))
    log('built %d distinct attacker operands' % sum(len(v) for k, v in pools.items() if k[0] != 'even'))

    core = max(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    with tempfile.TemporaryDirectory() as tmp:
        src, so = Path(tmp) / 'fe1cf.c', Path(tmp) / 'fe1cf.so'
        src.write_text(x86.C_SRC + f1.STREAM_SRC + BL_SRC)
        subprocess.run(['gcc', '-O2', '-std=c99', '-fPIC', '-shared', str(src), '-o', str(so)], check=True)
        lib = ct.CDLL(str(so))
        lib.fe1_decode.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_int, ct.c_int, ct.c_int]
        lib.fe1_decode.restype = ct.c_int
        lib.fe1b_decode_acc.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_int, ct.c_int, ct.c_int, ct.POINTER(ct.c_longlong)]
        lib.fe1b_decode_acc.restype = ct.c_int
        for fn in (lib.fe1_stream, lib.fe1b_stream):
            fn.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_int, ct.c_int, ct.c_int, ct.c_int, ct.c_int]
            fn.restype = ct.c_longlong
        acc = ct.c_longlong(0)

        def ref(x):
            return lib.fe1_decode(x, len(x), bound, q, n)

        def blk(x):
            acc.value = 0
            r = lib.fe1b_decode_acc(x, len(x), bound, q, n, ct.byref(acc))
            return r, acc.value

        # ---- A. equivalence
        rng = random.Random(SEED ^ 0xE0)
        bases = []
        for key, lst in pools.items():
            seen = set()
            for op, v in lst[:64]:
                if op not in seen:
                    seen.add(op)
                    bases.append((op, v))

        def mutants(op):
            Lb = len(op)
            out = []
            for _ in range(3):
                b = bytearray(op)
                for _ in range(rng.randint(1, 3)):
                    p = rng.randrange(8, Lb * 8)
                    b[p >> 3] ^= 1 << (7 - (p & 7))
                out.append(bytes(b))
            out.append(op[:Lb - rng.randint(1, 8)])
            out.append(op + bytes(rng.randrange(256) for _ in range(rng.randint(1, 4))))
            out.append(op + bytes(2 * rng.randint(1, 4)))
            b = bytearray(op)
            b[1] = 0x80
            b[2] |= 0x80
            out.append(bytes(b))
            out.append(op[:1] + bytes(rng.randrange(256) for _ in range(Lb - 1)))
            out.append(bytes([0xd0]) + op[1:])
            return out

        eq = {'inputs': 0, 'ref_accept': 0, 'ref_reject': 0, 'mismatch': 0, 'sum_checked': 0}
        mism = []
        for op, v in bases:
            for x in [op] + mutants(op):
                r = ref(x)
                b, _ = blk(x)
                eq['inputs'] += 1
                eq['ref_accept' if r >= 0 else 'ref_reject'] += 1
                if (r >= 0) != (b >= 0) or (r >= 0 and r != b):
                    eq['mismatch'] += 1
                    if len(mism) < 5:
                        mism.append({'len': len(x), 'ref': r, 'cf': b})
            if v is not None:
                b, a = blk(op)
                require(b == len(op) - 1 and a == sum(v), 'constant-flow coefficient sum differs from generator')
                eq['sum_checked'] += 1
        require(eq['mismatch'] == 0, 'decoder mismatch: %s' % mism)
        require(eq['ref_accept'] >= 600 and eq['ref_reject'] >= 1500, 'corpus too one-sided %s' % eq)
        log('equivalence: %s' % eq)

        # ---- B. timing
        bufs, expect = {}, {}
        for key, lst in pools.items():
            L, cnt = key[1], key[2]
            buf = b''.join(op for op, _ in lst)
            require(len(buf) == L * cnt, 'buffer %s' % (key,))
            n1s = [ref(op) for op, _ in lst]
            require(min(n1s) > 0, 'invalid operand in pool %s' % (key,))
            bufs[key] = (buf, L, cnt, PASSES[cnt])
            expect[key] = sum(n1s)
        fns = {'ref': lib.fe1_stream, 'cf': lib.fe1b_stream}

        def tpool(dec, key):
            buf, L, cnt, ps = bufs[key]
            t = time.thread_time_ns()
            s = fns[dec](buf, L, cnt, bound, q, n, ps)
            el = time.thread_time_ns() - t
            require(s == ps * expect[key] and el > 0, 'stream %s %s' % (dec, key))
            return el / (ps * cnt)

        cells = [(d, k) for d in fns for k in bufs]
        res = {c: [] for c in cells}
        for c in cells:
            tpool(*c)
        rr = random.Random(SEED)
        g256 = ('geometric', L0, P)
        e256 = ('even', L0, P)
        for r in range(ROUNDS):
            order = cells[:]
            rr.shuffle(order)
            for c in order:
                res[c].append(tpool(*c))
            if r % 5 == 0:
                log('round %d/%d | ref even %.0f geo %.0f | cf even %.0f geo %.0f geo2048 %.0f' % (
                    r + 1, ROUNDS, res[('ref', e256)][-1], res[('ref', g256)][-1], res[('cf', e256)][-1],
                    res[('cf', g256)][-1], res[('cf', ('geometric', L0, PBIG))][-1]))

    # ---- C. pricing
    def d(a, b):
        return [res[a][i] - res[b][i] for i in range(ROUNDS)]

    band = [k for k in pools if k[0] != 'even' and k[1] == L0]

    def ev(k):
        return ('even', L0, k[2])

    ref_up = {k: d(('ref', k), ('ref', ev(k))) for k in band}
    cf_rel = {k: d(('cf', k), ('cf', ev(k))) for k in band}
    cf_abs = {k: d(('cf', k), ('ref', ev(k))) for k in band}

    def nm(k):
        return '%s@%d' % (k[0], k[2])

    def summ(dd):
        return {nm(k): {'median': round(statistics.median(v), 2), 'round_max': round(max(v), 2)} for k, v in dd.items()}

    def bind(dd):
        return max(max(2 * statistics.median(v), max(v)) for v in dd.values())

    ref_bind_ns = max(bind(ref_up), 0.0)
    cf_bind_ns = max(bind(cf_rel), bind(cf_abs), 0.0)

    def fr(x):
        return F(str(round(x, 3))) / ANCH

    U_ref, U_cf = fr(ref_bind_ns), fr(cf_bind_ns)

    def creq(u):
        return r656.ceil_frac((r656.STAR + u) / r656.ALPHA_PUB)

    c_ref = creq(U_ref)
    c_cf_raw = creq(U_cf)
    c_cf = max(c_cf_raw, C_NEW)
    zr = {
        'ref_at_c_req': r656.z3_exceeds(c_ref, U_ref, BLOCK)[0],
        'ref_at_c_req_minus_1': r656.z3_exceeds(c_ref - 1, U_ref, BLOCK)[0],
        'ref_at_1602': r656.z3_exceeds(C_NEW, U_ref, BLOCK)[0],
        'cf_at_1602': r656.z3_exceeds(C_NEW, U_cf, BLOCK)[0],
        'cf_at_c_req': r656.z3_exceeds(c_cf, U_cf, BLOCK)[0],
    }
    require(zr['ref_at_c_req'] == 'unsat' and zr['cf_at_c_req'] == 'unsat', 'z3 overrun at C_req: %s' % zr)
    require(zr['ref_at_1602'] == ('unsat' if U_ref <= u_mix_1602 else 'sat'), 'z3 disagrees with u_mix (ref): %s' % zr)
    require(zr['cf_at_1602'] == ('unsat' if U_cf <= u_mix_1602 else 'sat'), 'z3 disagrees with u_mix (cf): %s' % zr)

    kf, ke = ('geometric', LF, PF), ('even', L0, P)
    alpha = {dec: statistics.median(d((dec, kf), (dec, ke))) / (LF - L0) / float(ANCH) for dec in ('ref', 'cf')}
    alpha['cf_vs_ref_even'] = statistics.median(d(('cf', kf), ('ref', ke))) / (LF - L0) / float(ANCH)
    gate = float(r656.ALPHA_G)
    reproduced = statistics.median(ref_up[g256]) >= 1000.0
    cf_ok = U_cf <= u_mix_1602 and alpha['cf'] <= gate and alpha['cf_vs_ref_even'] <= gate
    if cf_ok:
        verdict = 'CONSTANT_FLOW_DECODER_KEEPS_1602_REFERENCE_DECODER_NEEDS_%d' % c_ref
    else:
        verdict = 'CONSTANT_FLOW_DECODER_NEEDS_%d_REFERENCE_DECODER_NEEDS_%d' % (c_cf, c_ref)
    if not reproduced:
        verdict += '_R655_NOT_REPRODUCED'

    runtime = time.monotonic() - T0
    require(runtime < 220, 'runtime %.1f s' % runtime)
    med = {'%s:%s' % (dec, nm(k)) + ('' if k[1] == L0 else '@%dB' % k[1]): round(statistics.median(res[(dec, k)]), 1)
           for (dec, k) in res}
    report = {
        'audit': 'Red-Team 0304-R656-F3: constant-flow FE-1 decoder vs Turn 1929 reference, priced under R6.5.6 mixed 4M bound',
        'source_sha256': f1.sha(__file__), 'rt_r655_f1_sha256': f1.sha(F1P), 'r6_5_5_sha256': f1.sha(R655P),
        'r6_5_6_sha256': f1.sha(R656P), 'x86_profile_sha256': f1.sha(M.X86P), 'fe1_sha256': f1.sha(M.FE1P),
        'host': {'cpu': f1.cpu_model(), 'machine': platform.machine(), 'core': core},
        'design': {'families': FAMS, 'pools': [P, PBIG, PF], 'rounds': ROUNDS, 'passes': {str(k): v for k, v in PASSES.items()}},
        'equivalence': eq,
        'per_operand_ns_median': med,
        'ref_uplift_ns': summ(ref_up),
        'cf_uplift_vs_own_even_ns': summ(cf_rel),
        'cf_cost_vs_ref_even_ns': summ(cf_abs),
        'bind_ns': {'ref': round(ref_bind_ns, 3), 'cf': round(cf_bind_ns, 3)},
        'u_mix_1602_ns': round(float(u_mix_1602 * ANCH), 3),
        'c_required_mixed': {'ref': c_ref, 'cf': c_cf, 'cf_unfloored': c_cf_raw},
        'turn1970': T1970,
        'alpha_fu_per_byte': {k: round(v, 7) for k, v in alpha.items()}, 'alpha_gate': gate,
        'z3': zr, 'z3_version': z3.get_version_string(),
        'verdict': verdict,
        'demand': ('If cf keeps 1,602 WU: R6.5.7 makes this constant-flow decoder (or any decoder proven equivalent and '
                   'content-independent) the normative reference implementation and the price stays frozen. Otherwise C_FE '
                   'rises to c_required_mixed.ref. Either way v1.1 text citing 1,602 WU as cleared needs an erratum citing '
                   'Turns 1965, 1970 and this audit.'),
        'scope': ('One x86 host, one pinned core, gcc -O2 baseline ISA, length-dependent FE-1 decode work only; operands ignore '
                  'the norm bound. ARM64/Apple/RISC-V covered only by bounty T-304DS. Python-side timing overhead cancels in '
                  'same-loop differences. 0 consensus bytes.'),
        'status': 'PASS', 'runtime_s': round(runtime, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS: 0304-R656-F3 | equiv %d inputs 0 mismatch | ref geo256 %+.1f ns cf geo256 rel %+.1f abs %+.1f ns | bind ref %.1f cf %.1f vs u_mix %.2f ns | C_req ref %d cf %d | alpha cf %.7f | %s | %.1f s' % (
        eq['inputs'], statistics.median(ref_up[g256]), statistics.median(cf_rel[g256]), statistics.median(cf_abs[g256]),
        ref_bind_ns, cf_bind_ns, float(u_mix_1602 * ANCH), c_ref, c_cf, alpha['cf'], verdict, runtime))


if __name__ == '__main__':
    main()
