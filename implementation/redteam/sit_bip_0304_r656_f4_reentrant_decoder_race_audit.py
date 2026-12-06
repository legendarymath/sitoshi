#!/usr/bin/env python3
'''Red-Team 0304-R656-F4: the Turn 1975 constant-flow FE-1 decoder is not reentrant.

Turn 1975 (0304-R656-F3) showed that a clz decoder keeps FE-1 at 1,602 WU on x86 and proposed it as the normative
reference for R6.5.7. Its C source copies every operand into one file-scope buffer (static uint8_t fbuf[16384])
before decoding. Bitcoin Core checks scripts on -par worker threads (CCheckQueue), so two FE-1 checks in one block
can run concurrently. A shared buffer is a C11 data race (undefined behavior) that can make accept/reject and n1
depend on thread timing. That is a consensus-split risk, separate from pricing.

  A. Race: one library with pthreads. Each decoder (Turn 1929 reference, Turn 1975 cf, reentrant fx) runs a mixed
     corpus of valid 685 B and 3,585 B operands plus accepted and rejected mutants, first on 1 thread (control, must
     be exact), then on up to 16 threads with rotated orders. Each result is compared with the same decoder's
     single-thread answer.
  B. Fix (fx): the same algorithm with an 8,208-byte buffer on the stack and a thread-local sink. 0 consensus bytes.
     It must match the reference on accept/reject and n1, and the cf decoder's exact return codes, on a corpus of
     valid operands and mutants, in every build.
  C. Compiler matrix: gcc -O2, gcc -O3 and clang -O2 (when installed). Each build times ref, cf and fx in the same
     shuffled single-core rounds on distinct geometric and multinomial 685 B pools against an even pool of equal
     footprint. U_bind(build) = max(2*median, round max) over the uplift against the decoder's own even pool and the
     absolute cost against that build's reference even pool. The worst build is priced under R6.5.6's mixed
     4M-WU bound with integer Z3.
  D. Probe (informational): how many valid operands with one appended random byte the reference decoder accepts.
     This is decoder level only; a full-check malleability claim would need a separate test.
FE-1 is not in v1.0. ARM64 and other memory models are not covered.
'''
import ctypes as ct
import importlib.util
import json
import os
import platform
import random
import shutil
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
RT = ROOT / 'implementation' / 'redteam'
F1P = RT / 'sit_bip_0304_r655_f1_distinct_operand_stream_audit.py'
F3P = RT / 'sit_bip_0304_r656_f3_constant_flow_decoder_audit.py'
R655P = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r6_5_5_band_top_content_reprice.py'
R656P = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r6_5_6_mixed_block_freeze.py'

L0, LF = 685, 3585
SEED = 0x656F4
C_NEW = 1602
BLOCK = 4000000
ROUNDS = 15
PASSES = 2
RACE_ITERS = 24
DEC = {'ref': 0, 'cf': 1, 'fx': 2}
T1975 = {'cf_bind_ns': 13.3, 'ref_c_req': 1994,
         'verdict': 'CONSTANT_FLOW_DECODER_KEEPS_1602_REFERENCE_DECODER_NEEDS_1994'}

HDR = '''
#include <pthread.h>
#include <stdint.h>
#include <stddef.h>
#include <string.h>
'''

FX_SRC = '''
static __thread volatile long long rt4_sink;
int rt4_fx_decode_acc(const uint8_t *op, size_t len, int bound, int q, int n, long long *acc_out) {
    uint8_t fb[8192 + 16];
    if (len < 1 || len > 8192 || op[0] != 0xd1) return -1;
    size_t nb = len - 1;
    uint64_t nbits = (uint64_t)nb * 8, pos = 0;
    memcpy(fb, op + 1, nb);
    memset(fb + nb, 0, 16);
    unsigned err = 0;
    long long acc = 0;
    for (int i = 0; i < n; i++) {
        uint64_t off = pos >> 3;
        uint64_t safe = off <= nb ? off : nb;
        uint64_t w = ld64be(fb + safe) << (pos & 7);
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
    if (fb[n1 - 1] & ((1u << padbits) - 1u)) return -6;
    size_t tl = nb - n1;
    unsigned terr = 0;
    for (size_t j = 0; j + 1 < tl; j += 2) {
        unsigned v = ((unsigned)fb[n1 + j] << 8) | fb[n1 + j + 1];
        terr |= (unsigned)(v >= (unsigned)q);
        acc += v;
    }
    if (terr) return -7;
    rt4_sink += acc;
    if (acc_out) *acc_out = acc;
    return (int)n1;
}
long long rt4_fx_stream(const uint8_t *buf, size_t len, int count, int bound, int q, int n, int passes) {
    long long s = 0;
    for (int p = 0; p < passes; p++) {
        for (int i = 0; i < count; i++) {
            const uint8_t * volatile opv = buf + (size_t)i * len;
            s += rt4_fx_decode_acc(opv, len, bound, q, n, 0);
        }
    }
    return s;
}
'''

RACE_SRC = '''
typedef int (*rt4_fn)(const uint8_t *, size_t, int, int, int);
static int rt4_ref(const uint8_t *o, size_t l, int b, int q, int n) { return fe1_decode(o, l, b, q, n); }
static int rt4_cf(const uint8_t *o, size_t l, int b, int q, int n) { return fe1b_decode_acc(o, l, b, q, n, 0); }
static int rt4_fx(const uint8_t *o, size_t l, int b, int q, int n) { return rt4_fx_decode_acc(o, l, b, q, n, 0); }
static rt4_fn rt4_pick(int which) { return which == 0 ? rt4_ref : (which == 1 ? rt4_cf : rt4_fx); }
int rt4_single(int which, const uint8_t *o, size_t l, int b, int q, int n) { return rt4_pick(which)(o, l, b, q, n); }
typedef struct {
    rt4_fn f; const uint8_t *buf; const size_t *off; const size_t *len; const int *expect;
    int count, iters, shift, bound, q, n;
    long long mism, calls; int bad_idx, bad_got;
} rt4_job;
static void *rt4_worker(void *a) {
    rt4_job *j = (rt4_job *)a;
    for (int it = 0; it < j->iters; it++) {
        for (int i = 0; i < j->count; i++) {
            int k = (int)(((long long)i + j->shift + 7LL * it) % j->count);
            int r = j->f(j->buf + j->off[k], j->len[k], j->bound, j->q, j->n);
            j->calls++;
            if (r != j->expect[k]) {
                if (j->bad_idx < 0) { j->bad_idx = k; j->bad_got = r; }
                j->mism++;
            }
        }
    }
    return 0;
}
long long rt4_race(int which, int threads, const uint8_t *buf, const size_t *off, const size_t *len,
                   const int *expect, int count, int iters, int bound, int q, int n,
                   long long *calls_out, int *bad_out) {
    pthread_t th[64];
    rt4_job jb[64];
    if (threads < 1 || threads > 64) return -1;
    int started = 0, fail = 0;
    for (int t = 0; t < threads; t++) {
        rt4_job z;
        memset(&z, 0, sizeof z);
        z.f = rt4_pick(which); z.buf = buf; z.off = off; z.len = len; z.expect = expect;
        z.count = count; z.iters = iters; z.shift = (int)(((long long)t * count) / threads);
        z.bound = bound; z.q = q; z.n = n; z.bad_idx = -1;
        jb[t] = z;
        if (pthread_create(&th[t], 0, rt4_worker, &jb[t])) { fail = 1; break; }
        started++;
    }
    long long m = 0, c = 0;
    *bad_out = -1;
    for (int t = 0; t < started; t++) {
        pthread_join(th[t], 0);
        m += jb[t].mism; c += jb[t].calls;
        if (*bad_out < 0 && jb[t].bad_idx >= 0) *bad_out = jb[t].bad_idx;
    }
    *calls_out = c;
    return fail ? -2 : m;
}
'''


def log(m):
    print('[rt-r656-f4 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


def load_mod(name, path):
    if not path.exists():
        print('FAIL: missing ' + str(path))
        sys.exit(1)
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def compile_lib(tmp, tag, cc, src_text):
    src = Path(tmp) / ('fe1r4_%s.c' % tag)
    so = Path(tmp) / ('fe1r4_%s.so' % tag)
    src.write_text(src_text)
    p = subprocess.run(cc + ['-std=gnu99', '-fPIC', '-shared', '-pthread', str(src), '-o', str(so)],
                       capture_output=True, text=True)
    if p.returncode != 0:
        return None, p.stderr[-400:]
    lib = ct.CDLL(str(so))
    I, S, C = ct.c_int, ct.c_size_t, ct.c_char_p
    lib.fe1_decode.argtypes = [C, S, I, I, I]
    lib.fe1_decode.restype = I
    for fn in (lib.fe1b_decode_acc, lib.rt4_fx_decode_acc):
        fn.argtypes = [C, S, I, I, I, ct.POINTER(ct.c_longlong)]
        fn.restype = I
    for fn in (lib.fe1_stream, lib.fe1b_stream, lib.rt4_fx_stream):
        fn.argtypes = [C, S, I, I, I, I, I]
        fn.restype = ct.c_longlong
    lib.rt4_single.argtypes = [I, C, S, I, I, I]
    lib.rt4_single.restype = I
    lib.rt4_race.argtypes = [I, I, C, ct.POINTER(S), ct.POINTER(S), ct.POINTER(I), I, I, I, I, I,
                             ct.POINTER(ct.c_longlong), ct.POINTER(I)]
    lib.rt4_race.restype = ct.c_longlong
    return lib, ''


def main():
    f1 = load_mod('rt655f1_for_f4', F1P)
    f3 = load_mod('rt656f3_for_f4', F3P)
    require = f1.require
    r655 = f1.load('r655_rt656f4', R655P)
    r656 = f1.load('r656_rt656f4', R656P)
    M = r655.M
    require((r655.C_FE_NEW, r655.HEAD) == (C_NEW, 2), 'R6.5.5 constants moved')
    require(r656.C_FE == C_NEW and F(r656.ANCHOR) == F(r655.ANCHOR), 'R6.5.6 constants moved')
    require('static uint8_t fbuf[16384]' in f3.BL_SRC, 'Turn 1975 decoder no longer uses a file-scope buffer')
    fe = M.load('fe1_rt656f4', M.FE1P)
    x86 = M.load('x86_rt656f4', M.X86P)
    bound, q, n = fe.S1_BOUND, fe.Q, fe.N
    kcap = bound // 128
    require(kcap == 48 and n == 512 and fe.OP_TAG == 0xd1, 'FE-1 constants moved')
    ANCH = F(r656.ANCHOR)
    u_mix_1602 = r656.u_mix(C_NEW)
    u_mix_ns = float(u_mix_1602 * ANCH)
    require(abs(u_mix_ns - 251.21) < 0.01, 'u_mix(1602) %.3f ns != Turn 1964 251.21' % u_mix_ns)

    def fam_pool(fam, L, cnt, tag):
        out = []
        for i in range(cnt):
            g = np.random.default_rng([SEED, tag, L, cnt, i])
            rng = random.Random(SEED * 1000003 + tag * 100003 + L * 1009 + cnt * 31 + i)
            v = f1.with_headers(f1.gen_k(fam, L, n, kcap, g), kcap, rng)
            op = bytes([fe.OP_TAG]) + fe.encode_signed(v)
            require(len(op) == L, 'length %d != %d (%s)' % (len(op), L, fam))
            out.append(op)
        require(len(set(out)) == cnt, '%s/%d/%d not distinct' % (fam, L, cnt))
        return out

    geo = fam_pool('geometric', L0, 256, 40)
    mul = fam_pool('multinomial', L0, 256, 41)
    geof = fam_pool('geometric', LF, 128, 42)
    ev685 = x86.build(fe, L0, kcap)[0]
    require(len(ev685) == L0, 'even length')
    log('built %d distinct operands' % (len(geo) + len(mul) + len(geof)))

    rng = random.Random(SEED ^ 0xA5)

    def flip(op, k):
        b = bytearray(op)
        for _ in range(k):
            p = rng.randrange(8, len(op) * 8)
            b[p >> 3] ^= 1 << (7 - (p & 7))
        return bytes(b)

    race_corpus = geo + mul + geof
    for op in geo[:128]:
        race_corpus += [flip(op, 1), op[:-rng.randint(1, 8)], op + bytes(2 * rng.randint(1, 4))]
    eq_corpus = list(race_corpus)
    for op in geo[128:192] + mul[:32] + geof[:16]:
        b = bytearray(op)
        b[1] = 0x80
        b[2] |= 0x80
        eq_corpus += [flip(op, 1), flip(op, 2), flip(op, 3),
                      op[:1] + bytes(rng.randrange(256) for _ in range(len(op) - 1)),
                      bytes([0xd0]) + op[1:], bytes(b)]
    eq_corpus += [bytes([0xd1]) + bytes(rng.randrange(256) for _ in range(8191)), bytes([0xd1]) + bytes(L0 - 1)]
    odd_probe = [op + bytes([rng.randrange(256)]) for op in geo[192:256]]

    with tempfile.TemporaryDirectory() as tmp:
        src_text = HDR + x86.C_SRC + f1.STREAM_SRC + f3.BL_SRC + FX_SRC + RACE_SRC
        builds = [('gcc-O2', ['gcc', '-O2']), ('gcc-O3', ['gcc', '-O3'])]
        if shutil.which('clang'):
            builds.append(('clang-O2', ['clang', '-O2']))
        libs, build_err = {}, {}
        for tag, cc in builds:
            lib, err = compile_lib(tmp, tag, cc, src_text)
            if lib is None:
                require(tag != 'gcc-O2', 'gcc -O2 build failed: ' + err)
                build_err[tag] = err
            else:
                libs[tag] = lib
        base = libs['gcc-O2']
        log('builds %s (failed: %s)' % (list(libs), list(build_err)))

        # ---- B. equivalence (all builds)
        eq = {'inputs_per_build': len(eq_corpus), 'builds': list(libs), 'ref_accept': 0, 'ref_reject': 0,
              'fx_vs_ref_mismatch': 0, 'fx_vs_cf_code_mismatch': 0, 'ref_cross_build_mismatch': 0}
        ref0 = [base.rt4_single(0, x, len(x), bound, q, n) for x in eq_corpus]
        for tag, lib in libs.items():
            for i, x in enumerate(eq_corpus):
                r = lib.rt4_single(0, x, len(x), bound, q, n)
                c = lib.rt4_single(1, x, len(x), bound, q, n)
                f = lib.rt4_single(2, x, len(x), bound, q, n)
                if tag == 'gcc-O2':
                    eq['ref_accept' if r >= 0 else 'ref_reject'] += 1
                if (r >= 0) != (f >= 0) or (r >= 0 and r != f):
                    eq['fx_vs_ref_mismatch'] += 1
                if c != f:
                    eq['fx_vs_cf_code_mismatch'] += 1
                if r != ref0[i]:
                    eq['ref_cross_build_mismatch'] += 1
        require(eq['fx_vs_ref_mismatch'] == 0 and eq['fx_vs_cf_code_mismatch'] == 0 and
                eq['ref_cross_build_mismatch'] == 0, 'equivalence failed: %s' % eq)
        require(eq['ref_accept'] >= 500 and eq['ref_reject'] >= 300, 'corpus too one-sided %s' % eq)
        odd_accept = sum(1 for x in odd_probe if base.rt4_single(0, x, len(x), bound, q, n) >= 0)
        log('equivalence %s | odd-tail probe ref accepts %d/%d' % (eq, odd_accept, len(odd_probe)))

        # ---- A. race (gcc -O2, unpinned)
        ncpu = len(os.sched_getaffinity(0))
        nthr = max(2, min(16, ncpu))
        cnt = len(race_corpus)
        blob = b''.join(race_corpus)
        offs, o = [], 0
        for x in race_corpus:
            offs.append(o)
            o += len(x)
        OffA = (ct.c_size_t * cnt)(*offs)
        LenA = (ct.c_size_t * cnt)(*[len(x) for x in race_corpus])
        race = {}
        tkey = 'threads_%d' % nthr
        for name, w in DEC.items():
            exp = [base.rt4_single(w, x, len(x), bound, q, n) for x in race_corpus]
            ExpA = (ct.c_int * cnt)(*exp)
            row = {'items': cnt, 'accepted_items': sum(1 for e in exp if e >= 0)}
            for th in (1, nthr):
                calls = ct.c_longlong(0)
                bad = ct.c_int(-1)
                t = time.monotonic()
                m = base.rt4_race(w, th, blob, OffA, LenA, ExpA, cnt, RACE_ITERS, bound, q, n,
                                  ct.byref(calls), ct.byref(bad))
                require(m >= 0, 'race harness error %d' % m)
                require(calls.value == th * cnt * RACE_ITERS, 'call count %d' % calls.value)
                cell = {'calls': calls.value, 'mismatches': m, 'wall_s': round(time.monotonic() - t, 3),
                        'first_bad_item': bad.value}
                if bad.value >= 0:
                    cell['first_bad_expected'] = exp[bad.value]
                    cell['first_bad_len'] = len(race_corpus[bad.value])
                row['threads_1' if th == 1 else tkey] = cell
            require(row['threads_1']['mismatches'] == 0, 'single-thread control mismatch for %s' % name)
            race[name] = row
            log('race %s: 1 thread 0 mismatches | %d threads %d mismatches of %d calls' % (
                name, nthr, row[tkey]['mismatches'], row[tkey]['calls']))
        require(race['fx'][tkey]['mismatches'] == 0, 'reentrant decoder mismatched under threads')

        # ---- C. timing (pinned, every build)
        core = max(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {core})
        tpools = {'even': ([ev685] * 256, L0), 'geometric': (geo, L0), 'multinomial': (mul, L0),
                  'geometric@3585': (geof, LF)}
        timing = {}
        for tag, lib in libs.items():
            fns = {'ref': lib.fe1_stream, 'cf': lib.fe1b_stream, 'fx': lib.rt4_fx_stream}
            bufs = {}
            for pk, (ops, L) in tpools.items():
                n1s = [lib.fe1_decode(x, len(x), bound, q, n) for x in ops]
                require(min(n1s) > 0, 'invalid operand in %s' % pk)
                bufs[pk] = (b''.join(ops), L, len(ops), sum(n1s))

            def tp(dec, pk):
                buf, L, c, ex = bufs[pk]
                t = time.thread_time_ns()
                s = fns[dec](buf, L, c, bound, q, n, PASSES)
                el = time.thread_time_ns() - t
                require(s == PASSES * ex and el > 0, 'stream %s %s %s' % (tag, dec, pk))
                return el / (PASSES * c)

            cells = [(d, pk) for d in fns for pk in bufs]
            res = {c: [] for c in cells}
            for c in cells:
                tp(*c)
            rr = random.Random(SEED + len(timing))
            for _ in range(ROUNDS):
                order = cells[:]
                rr.shuffle(order)
                for c in order:
                    res[c].append(tp(*c))
            timing[tag] = res
            log('timed %s | ref even %.0f geo %.0f | cf geo %.0f | fx even %.0f geo %.0f' % (
                tag, statistics.median(res[('ref', 'even')]), statistics.median(res[('ref', 'geometric')]),
                statistics.median(res[('cf', 'geometric')]), statistics.median(res[('fx', 'even')]),
                statistics.median(res[('fx', 'geometric')])))

    # ---- pricing
    def diff(res, a, b):
        return [res[a][i] - res[b][i] for i in range(ROUNDS)]

    def bnd(v):
        return max(2 * statistics.median(v), max(v))

    def fr(x):
        return F(str(round(x, 3))) / ANCH

    def creq(u):
        return r656.ceil_frac((r656.STAR + u) / r656.ALPHA_PUB)

    gate = float(r656.ALPHA_G)
    band = ['geometric', 'multinomial']
    per_build = {}
    for tag, res in timing.items():
        row = {}
        for dec in ('ref', 'cf', 'fx'):
            rel = {pk: diff(res, (dec, pk), (dec, 'even')) for pk in band}
            ab = {pk: diff(res, (dec, pk), ('ref', 'even')) for pk in band}
            b = max(0.0, max(bnd(v) for v in rel.values()))
            if dec != 'ref':
                b = max(b, max(bnd(v) for v in ab.values()))
            alpha = statistics.median(diff(res, (dec, 'geometric@3585'), (dec, 'even'))) / (LF - L0) / float(ANCH)
            c = creq(fr(b))
            row[dec] = {
                'median_ns': {pk: round(statistics.median(res[(dec, pk)]), 1) for pk in tpools},
                'uplift_vs_own_even_median_ns': {pk: round(statistics.median(v), 2) for pk, v in rel.items()},
                'cost_vs_ref_even_median_ns': {pk: round(statistics.median(v), 2) for pk, v in ab.items()},
                'bind_ns': round(b, 3), 'alpha_fu_per_byte': round(alpha, 7),
                'c_req': c if dec == 'ref' else max(c, C_NEW)}
        per_build[tag] = row

    worst_fx = max(per_build, key=lambda t: per_build[t]['fx']['bind_ns'])
    U_fx = fr(per_build[worst_fx]['fx']['bind_ns'])
    c_fx = max(creq(U_fx), C_NEW)
    zr = {'fx_worst_at_1602': r656.z3_exceeds(C_NEW, U_fx, BLOCK)[0],
          'fx_worst_at_c_req': r656.z3_exceeds(c_fx, U_fx, BLOCK)[0]}
    require(zr['fx_worst_at_c_req'] == 'unsat', 'z3 overrun at C_req: %s' % zr)
    require(zr['fx_worst_at_1602'] == ('unsat' if U_fx <= u_mix_1602 else 'sat'), 'z3 disagrees with u_mix: %s' % zr)
    fx_ok = U_fx <= u_mix_1602 and all(per_build[t]['fx']['alpha_fu_per_byte'] <= gate for t in per_build)

    m_cf = race['cf'][tkey]['mismatches']
    m_ref = race['ref'][tkey]['mismatches']
    parts = ['T1975_CF_DECODER_RACE_%d_MISMATCHES' % m_cf if m_cf else
             'T1975_CF_RACE_NOT_OBSERVED_STATIC_BUFFER_STILL_A_DATA_RACE']
    if m_ref:
        parts.append('REFERENCE_DECODER_RACE_%d' % m_ref)
    parts.append('REENTRANT_FX_KEEPS_1602_ON_%d_BUILDS' % len(per_build) if fx_ok else
                 'REENTRANT_FX_NEEDS_%d_ON_%s' % (c_fx, worst_fx.upper().replace('-', '_')))
    verdict = '__'.join(parts)

    runtime = time.monotonic() - T0
    require(runtime < 220, 'runtime %.1f s' % runtime)
    report = {
        'audit': 'Red-Team 0304-R656-F4: reentrancy of the Turn 1975 FE-1 decoder and a stack-buffer fix priced on 3 builds',
        'source_sha256': f1.sha(__file__), 'rt_r656_f3_sha256': f1.sha(F3P), 'rt_r655_f1_sha256': f1.sha(F1P),
        'r6_5_5_sha256': f1.sha(R655P), 'r6_5_6_sha256': f1.sha(R656P), 'x86_profile_sha256': f1.sha(M.X86P),
        'fe1_sha256': f1.sha(M.FE1P),
        'host': {'cpu': f1.cpu_model(), 'machine': platform.machine(), 'affinity_cpus': ncpu, 'timing_core': core},
        'builds': list(per_build), 'build_failures': build_err,
        'race': {'threads': nthr, 'iters': RACE_ITERS, 'by_decoder': race},
        'equivalence': eq,
        'odd_tail_probe': {'ref_accepts': odd_accept, 'probes': len(odd_probe),
                           'scope': 'decoder level only; full FE-1 check not run'},
        'per_build': per_build,
        'fx_worst_build': worst_fx, 'fx_worst_bind_ns': per_build[worst_fx]['fx']['bind_ns'],
        'u_mix_1602_ns': round(u_mix_ns, 3), 'c_required_fx': c_fx, 'alpha_gate': gate,
        'turn1975': T1975, 'z3': zr, 'z3_version': z3.get_version_string(),
        'verdict': verdict,
        'demand': ('R6.5.7 must not adopt the Turn 1975 source text as normative: any FE-1 decoder in consensus code must be '
                   'reentrant (no file-scope mutable state) and must pass this multi-thread gate. The stack-buffer fx '
                   'decoder is the candidate; it keeps 1,602 WU only if every listed build stays within u_mix(1602).'),
        'scope': ('One x86 host. Race test on x86-TSO with pthreads; weaker memory models (ARM64) are not covered. Timing '
                  'on one pinned core, length-dependent FE-1 decode only; operands ignore the norm bound. 0 consensus bytes.'),
        'status': 'PASS', 'runtime_s': round(runtime, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS: 0304-R656-F4 | race %d thr: ref %d cf %d fx %d mismatches | equiv %d x %d builds 0 mismatch | fx worst %s bind %.1f ns vs u_mix %.2f | C_req fx %d | odd-tail %d/%d | %s | %.1f s' % (
        nthr, m_ref, m_cf, race['fx'][tkey]['mismatches'], len(eq_corpus), len(per_build), worst_fx,
        per_build[worst_fx]['fx']['bind_ns'], u_mix_ns, c_fx, odd_accept, len(odd_probe), verdict, runtime))


if __name__ == '__main__':
    main()
