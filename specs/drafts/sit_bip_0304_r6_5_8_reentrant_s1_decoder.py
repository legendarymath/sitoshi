#!/usr/bin/env python3
'''SIT-BIP-0304 R6.5.8: FE-1's s1 decoder must be reentrant. C_FE stays 1,602 WU only if the reentrant kernel passes.

0 consensus bytes. The FE-1 accept set, C_FE = 1,602 WU and K_FE = 3 are unchanged unless the pre-registered price
gate below fails.

Background. R6.5.7 pinned the Turn 1975 decoder source as the reference. Red-Team T1981 (0304-R656-F4) showed that
the source copies every operand into a file-scope buffer (static uint8_t fbuf[16384]) and also updates a file-scope
sink. Bitcoin Core validates scripts on several CCheckQueue threads, so this is a C data race. T1981 measured
338,219 wrong results in 393,216 calls on 16 threads. A version with the buffer on each thread's stack had 0.

Normative text (replaces R6.5.7-a's source pin; R6.5.7-b..f otherwise stand):
  R6.5.8-a Reentrancy. Code that evaluates FE-1.2 V2 (and any other FE-1 validation step) MUST NOT read or write
           mutable objects of static or thread storage duration. All scratch lives in automatic storage of the
           calling thread or in caller-owned buffers. Compiled conformance: the object file defines no object
           symbol in .data, .bss, .tdata, .tbss or COMMON at -O0 or -O2.
  R6.5.8-b Reference kernel. fe1r_decode_acc in this file (sha256 in the report): the T1975 algorithm (64-bit window,
           clz run count, sentinel at bit 14 of w<<8, errors OR-ed and tested once) with an 8,208-byte automatic
           buffer and no sink. Its return codes and accumulator equal T1975's and T1981's on every tested input.
  R6.5.8-c Scratch bound. 8,208 B of stack per concurrent FE-1 check, far below the 512 KiB macOS default for
           secondary threads, the smallest default among Core's tier-1 platforms.
  R6.5.8-d Scope unchanged. As in R6.5.7-c, the kernel covers V2 and range checks on complete tail entries only.
           V1, V3, V4 (exact tail consumption) and V5 still run, so a kernel accept is not an FE-1 accept.
  R6.5.8-e Price. U = T1981 worst-build fx binding uplift + max(0, 2 x median paired (fe1r - fx) ns) from this file's
           same-run panel. C_FE = 1,602 WU iff U <= U_mix(1,602) = 251.21 ns and integer Z3 over full mixed 4M-WU
           blocks is unsat. Otherwise (pre-registered) C_FE = ceil((STAR + U) / ALPHA_PUB).
  R6.5.8-f Memory model. R6.5.8-a removes all shared state, so the kernel's correctness does not depend on the
           memory model. The x86-TSO race test is a regression check. The symbol lint is the structural guarantee.
'''
import ctypes as ct
import hashlib
import importlib.util
import json
import os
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
RT = ROOT / 'implementation' / 'redteam'
FE1P = DR / 'sit_bip_0304_falcon_evaluation_committed_key.py'
R656P = DR / 'sit_bip_0304_r6_5_6_mixed_block_freeze.py'
R657P = DR / 'sit_bip_0304_r6_5_7_constant_flow_s1_stage.py'
F3P = RT / 'sit_bip_0304_r656_f3_constant_flow_decoder_audit.py'
F4P = RT / 'sit_bip_0304_r656_f4_reentrant_decoder_race_audit.py'
BLOCK = 4000000
C_FE, K_FE = 1602, 3
U_MIX_NS = 251.21
SEED = 0x6558
ROUNDS = 21
PASSES = 4
RACE_ITERS = 24
WRITABLE = ('.data', '.bss', '.tdata', '.tbss', '*COM*')

HDR = '''
#include <pthread.h>
#include <stdint.h>
#include <stddef.h>
#include <string.h>
'''

MY_SRC = '''
static inline uint64_t r658_ld64be(const uint8_t *p) { uint64_t w; memcpy(&w, p, 8); return __builtin_bswap64(w); }
int fe1r_decode_acc(const uint8_t *op, size_t len, int bound, int q, int n, long long *acc_out) {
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
        uint64_t w = r658_ld64be(fb + safe) << (pos & 7);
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
    if (acc_out) *acc_out = acc;
    return (int)n1;
}
'''

HARNESS_SRC = '''
typedef int (*r658_fn)(const uint8_t *, size_t, int, int, int, long long *);
typedef struct {
    r658_fn f; const uint8_t *buf; const size_t *off; const size_t *len; const int *expect; const long long *expacc;
    int count, iters, shift, bound, q, n; long long mism, calls;
} r658_job;
static void *r658_worker(void *a) {
    r658_job *j = (r658_job *)a;
    for (int it = 0; it < j->iters; it++) {
        for (int i = 0; i < j->count; i++) {
            int k = (int)(((long long)i + j->shift + 7LL * it) % j->count);
            long long acc = 0;
            int r = j->f(j->buf + j->off[k], j->len[k], j->bound, j->q, j->n, &acc);
            j->calls++;
            if (r != j->expect[k] || (r >= 0 && acc != j->expacc[k])) j->mism++;
        }
    }
    return 0;
}
long long r658_race(int which, int threads, const uint8_t *buf, const size_t *off, const size_t *len,
                    const int *expect, const long long *expacc, int count, int iters, int bound, int q, int n,
                    long long *calls_out) {
    pthread_t th[64];
    r658_job jb[64];
    if (threads < 1 || threads > 64) return -1;
    r658_fn f = which == 0 ? fe1r_decode_acc : (which == 1 ? fe1b_decode_acc : rt4_fx_decode_acc);
    int started = 0, fail = 0;
    for (int t = 0; t < threads; t++) {
        memset(&jb[t], 0, sizeof jb[t]);
        jb[t].f = f; jb[t].buf = buf; jb[t].off = off; jb[t].len = len; jb[t].expect = expect; jb[t].expacc = expacc;
        jb[t].count = count; jb[t].iters = iters; jb[t].shift = (int)(((long long)t * count) / threads);
        jb[t].bound = bound; jb[t].q = q; jb[t].n = n;
        if (pthread_create(&th[t], 0, r658_worker, &jb[t])) { fail = 1; break; }
        started++;
    }
    long long m = 0, c = 0;
    for (int t = 0; t < started; t++) { pthread_join(th[t], 0); m += jb[t].mism; c += jb[t].calls; }
    *calls_out = c;
    return fail ? -2 : m;
}
long long r658_stream_mine(const uint8_t *buf, const size_t *off, const size_t *len, int count, int bound, int q, int n,
                           int passes) {
    long long s = 0;
    for (int p = 0; p < passes; p++)
        for (int i = 0; i < count; i++) {
            const uint8_t * volatile opv = buf + off[i];
            s += fe1r_decode_acc(opv, len[i], bound, q, n, 0);
        }
    return s;
}
long long r658_stream_fx(const uint8_t *buf, const size_t *off, const size_t *len, int count, int bound, int q, int n,
                         int passes) {
    long long s = 0;
    for (int p = 0; p < passes; p++)
        for (int i = 0; i < count; i++) {
            const uint8_t * volatile opv = buf + off[i];
            s += rt4_fx_decode_acc(opv, len[i], bound, q, n, 0);
        }
    return s;
}
'''


def log(m):
    print('[r6.5.8 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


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


def lint(tmp, tag, text, opt):
    src = Path(tmp) / ('lint_%s_%s.c' % (tag, opt))
    obj = Path(tmp) / ('lint_%s_%s.o' % (tag, opt))
    src.write_text(text)
    p = subprocess.run(['gcc', '-' + opt, '-std=gnu99', '-fPIC', '-c', str(src), '-o', str(obj)],
                       capture_output=True, text=True)
    require(p.returncode == 0, 'lint compile %s %s failed: %s' % (tag, opt, p.stderr[-400:]))
    d = subprocess.run(['objdump', '-t', str(obj)], capture_output=True, text=True)
    require(d.returncode == 0, 'objdump failed: ' + d.stderr[-300:])
    bad = []
    for line in d.stdout.splitlines():
        toks = line.split()
        if 'O' not in toks:
            continue
        i = toks.index('O')
        if i + 1 >= len(toks):
            continue
        sec = toks[i + 1]
        if any(sec == w or sec.startswith(w + '.') for w in WRITABLE):
            bad.append({'symbol': toks[-1], 'section': sec})
    return bad


def gen_vec(rng, n, bound, kind):
    if kind == 'small':
        return [rng.randint(-200, 200) for _ in range(n)]
    if kind == 'max':
        return [rng.choice((-bound, bound)) for _ in range(n)]
    if kind == 'zeros':
        return [0] * n
    return [rng.choice((-1, 1)) * min(bound, int(rng.expovariate(1 / 900.0))) for _ in range(n)]


def main():
    rng = random.Random(SEED)
    fe = load('fe1_r658', FE1P)
    r656 = load('r656_r658', R656P)
    r657 = load('r657_r658', R657P)
    f3 = load('rt656f3_r658', F3P)
    f4 = load('rt656f4_r658', F4P)
    require((fe.N, fe.Q, fe.S1_BOUND, fe.OP_TAG) == (512, 12289, 6144, 0xd1), 'FE-1 constants moved')
    require(r656.C_FE == C_FE and r656.K_FE == K_FE and r657.C_FE == C_FE, 'R6.5.6/R6.5.7 constants moved')
    require('static uint8_t fbuf[16384]' in f3.BL_SRC, 'T1975 source changed; re-derive the negative control')
    require('uint8_t fb[8192 + 16];' in f4.FX_SRC, 'T1981 fx source changed')
    n, q, bound = fe.N, fe.Q, fe.S1_BOUND
    kcap = bound // 128
    anch = F(r656.ANCHOR)
    u1602 = r656.u_mix(C_FE)
    u_ns = float(u1602 * anch)
    require(abs(u_ns - U_MIX_NS) < 0.01, 'U_mix(1602) %.3f ns moved' % u_ns)

    cases = r657.window_lemma(kcap, rng)
    log('window lemma: %d cases' % cases)

    orig_aff = os.sched_getaffinity(0)
    with tempfile.TemporaryDirectory() as tmp:
        # ---- R6.5.8-a structural lint: new kernel must be clean, T1975 kernel must be flagged
        lint_res = {}
        for opt in ('O0', 'O2'):
            lint_res['fe1r_' + opt] = lint(tmp, 'fe1r', HDR + MY_SRC, opt)
            lint_res['t1975_' + opt] = lint(tmp, 't1975', HDR + f3.BL_SRC, opt)
        for opt in ('O0', 'O2'):
            require(lint_res['fe1r_' + opt] == [], 'reference kernel holds static state at %s: %s' % (opt, lint_res))
            require(any(b['symbol'] == 'fbuf' for b in lint_res['t1975_' + opt]),
                    'lint missed T1975 fbuf at %s: %s' % (opt, lint_res))
        log('lint: fe1r clean at O0/O2 | T1975 flagged %s' % sorted({b['symbol'] for b in lint_res['t1975_O2']}))

        # ---- build the comparison library
        src, so = Path(tmp) / 'r658.c', Path(tmp) / 'r658.so'
        src.write_text(HDR + f3.BL_SRC + f4.FX_SRC + MY_SRC + HARNESS_SRC)
        p = subprocess.run(['gcc', '-O2', '-std=gnu99', '-fPIC', '-shared', '-pthread', str(src), '-o', str(so)],
                           capture_output=True, text=True)
        require(p.returncode == 0, 'library build failed: ' + p.stderr[-600:])
        lib = ct.CDLL(str(so))
        I, S, C, LL = ct.c_int, ct.c_size_t, ct.c_char_p, ct.c_longlong
        for fn in (lib.fe1r_decode_acc, lib.fe1b_decode_acc, lib.rt4_fx_decode_acc):
            fn.argtypes = [C, S, I, I, I, ct.POINTER(LL)]
            fn.restype = I
        lib.r658_race.argtypes = [I, I, C, ct.POINTER(S), ct.POINTER(S), ct.POINTER(I), ct.POINTER(LL), I, I, I, I, I,
                                  ct.POINTER(LL)]
        lib.r658_race.restype = LL
        for fn in (lib.r658_stream_mine, lib.r658_stream_fx):
            fn.argtypes = [C, ct.POINTER(S), ct.POINTER(S), I, I, I, I, I]
            fn.restype = LL

        xs = {'fx_code': 0, 'cf_code': 0, 'fx_acc': 0, 'cf_acc': 0, 'calls': 0}

        def call(fn, x):
            a = LL(0)
            r = fn(x, len(x), bound, q, n, ct.byref(a))
            return r, a.value

        def kdec(x):
            r, a = call(lib.fe1r_decode_acc, x)
            rf, af = call(lib.rt4_fx_decode_acc, x)
            rc, ac = call(lib.fe1b_decode_acc, x)
            xs['calls'] += 1
            xs['fx_code'] += int(r != rf)
            xs['cf_code'] += int(r != rc)
            xs['fx_acc'] += int(r >= 0 and a != af)
            xs['cf_acc'] += int(r >= 0 and a != ac)
            return r, a

        stats, mism = r657.conformance(fe, kdec, rng)
        require(stats['mismatch'] == 0, 'fe1r differs from unpack_signed: %s' % mism)
        require(stats['oracle_accept'] >= 300 and stats['oracle_reject'] >= 600, 'corpus too one-sided %s' % stats)
        require(xs['fx_code'] == 0 and xs['cf_code'] == 0 and xs['fx_acc'] == 0 and xs['cf_acc'] == 0,
                'fe1r differs from T1975/T1981 kernels: %s' % xs)
        scope = r657.kernel_vs_validator(fe, lambda x: call(lib.fe1r_decode_acc, x), rng)
        log('conformance %s | cross-kernel %s' % (stats, xs))

        # ---- race gate
        corpus = []
        for kind in ('small', 'max', 'zeros', 'geo', 'geo'):
            for k in (0, 1, 4):
                for _ in range(12):
                    v = gen_vec(rng, n, bound, kind)
                    t = b''.join(rng.randrange(q).to_bytes(2, 'big') for _ in range(k))
                    op = bytes([fe.OP_TAG]) + fe.encode_signed(v) + t
                    b = bytearray(op)
                    pbit = rng.randrange(8, len(op) * 8)
                    b[pbit >> 3] ^= 1 << (7 - (pbit & 7))
                    corpus += [op, bytes(b), op[:-rng.randint(1, 8)], op + bytes(2), op + bytes([rng.randrange(256)])]
        exp, expacc = [], []
        for x in corpus:
            r, a = call(lib.fe1r_decode_acc, x)
            o = r657.oracle(fe, x)
            require((r >= 0) == (o is not None) and (o is None or (r, a) == o), 'race corpus oracle mismatch')
            exp.append(r)
            expacc.append(a if r >= 0 else 0)
        cnt = len(corpus)
        blob = b''.join(corpus)
        offs, o = [], 0
        for x in corpus:
            offs.append(o)
            o += len(x)
        OffA = (S * cnt)(*offs)
        LenA = (S * cnt)(*[len(x) for x in corpus])
        ExpA = (I * cnt)(*exp)
        AccA = (LL * cnt)(*expacc)
        nthr = max(2, min(16, len(orig_aff)))
        race = {}
        for name, w in (('fe1r', 0), ('t1975_cf', 1), ('t1981_fx', 2)):
            row = {}
            for th in (1, nthr):
                calls = LL(0)
                m = lib.r658_race(w, th, blob, OffA, LenA, ExpA, AccA, cnt, RACE_ITERS, bound, q, n, ct.byref(calls))
                require(m >= 0, 'race harness error %d' % m)
                require(calls.value == th * cnt * RACE_ITERS, 'call count %d' % calls.value)
                row['threads_%d' % th] = {'calls': calls.value, 'mismatches': m}
            require(row['threads_1']['mismatches'] == 0, 'single-thread control mismatch for %s' % name)
            race[name] = row
        tkey = 'threads_%d' % nthr
        require(race['fe1r'][tkey]['mismatches'] == 0, 'reference kernel mismatched under threads: %s' % race)
        require(race['t1981_fx'][tkey]['mismatches'] == 0, 'T1981 fx mismatched under threads: %s' % race)
        log('race %d items x %d threads: fe1r %d | T1975 cf %d | T1981 fx %d mismatches' % (
            cnt, nthr, race['fe1r'][tkey]['mismatches'], race['t1975_cf'][tkey]['mismatches'],
            race['t1981_fx'][tkey]['mismatches']))

        # ---- T1981 rerun (multi-core affinity still intact)
        p = subprocess.run([sys.executable, str(F4P)], cwd=str(ROOT), capture_output=True, text=True, timeout=240)
        require(p.returncode == 0, 'T1981 rerun failed: ' + p.stdout[-600:] + p.stderr[-600:])
        out = p.stdout
        i = out.rfind('PASS: 0304-R656-F4')
        j = out.find('{')
        require(0 <= j < i, 'T1981 report not found')
        rep = json.loads(out[j:i])
        rt_line = out[i:].strip()
        log('T1981 rerun: ' + rt_line[:220])
        rtk = 'threads_%d' % rep['race']['threads']
        require(rep['race']['by_decoder']['fx'][rtk]['mismatches'] == 0, 'T1981 fx raced in rerun')
        require(rep['equivalence']['fx_vs_ref_mismatch'] == 0, 'T1981 equivalence mismatch')
        require(abs(float(rep['u_mix_1602_ns']) - U_MIX_NS) < 0.01, 'T1981 u_mix differs')

        # ---- same-run timing: fe1r vs T1981 fx on distinct valid geometric operands (one pinned core)
        tpool = []
        while len(tpool) < 256:
            op = bytes([fe.OP_TAG]) + fe.encode_signed(gen_vec(rng, n, bound, 'geo'))
            if op not in tpool:
                tpool.append(op)
        n1s = [call(lib.fe1r_decode_acc, x)[0] for x in tpool]
        require(min(n1s) > 0, 'timing operand rejected')
        tb = b''.join(tpool)
        toffs, o = [], 0
        for x in tpool:
            toffs.append(o)
            o += len(x)
        TOff = (S * 256)(*toffs)
        TLen = (S * 256)(*[len(x) for x in tpool])
        core = max(orig_aff)
        os.sched_setaffinity(0, {core})
        try:
            def tp(fn):
                t = time.thread_time_ns()
                s = fn(tb, TOff, TLen, 256, bound, q, n, PASSES)
                el = time.thread_time_ns() - t
                require(s == PASSES * sum(n1s) and el > 0, 'timing stream sum mismatch')
                return el / (PASSES * 256)
            tp(lib.r658_stream_mine)
            tp(lib.r658_stream_fx)
            tm, tf = [], []
            for r in range(ROUNDS):
                if r % 2 == 0:
                    tm.append(tp(lib.r658_stream_mine))
                    tf.append(tp(lib.r658_stream_fx))
                else:
                    tf.append(tp(lib.r658_stream_fx))
                    tm.append(tp(lib.r658_stream_mine))
        finally:
            os.sched_setaffinity(0, orig_aff)
        diff = [a - b for a, b in zip(tm, tf)]
        excess = max(0.0, 2 * statistics.median(diff))
        log('timing: fe1r %.1f ns | fx %.1f ns | median paired diff %.2f ns | excess %.2f ns' % (
            statistics.median(tm), statistics.median(tf), statistics.median(diff), excess))

    # ---- pricing
    fx_bind = float(rep['fx_worst_bind_ns'])
    U_ns = fx_bind + excess
    U = F(str(round(U_ns, 3))) / anch
    c_req = max(r656.ceil_frac((r656.STAR + U) / r656.ALPHA_PUB), C_FE)
    zr = {'fe1r_at_1602': r656.z3_exceeds(C_FE, U, BLOCK)[0], 'fe1r_at_c_req': r656.z3_exceeds(c_req, U, BLOCK)[0]}
    require(zr['fe1r_at_c_req'] == 'unsat', 'z3 overrun at C_req %s' % zr)
    require(zr['fe1r_at_1602'] == ('unsat' if U <= u1602 else 'sat'), 'z3 disagrees with u_mix %s' % zr)
    keep = (U <= u1602 and zr['fe1r_at_1602'] == 'unsat' and 'REENTRANT_FX_KEEPS_1602' in str(rep['verdict']))
    c_final = C_FE if keep else c_req
    verdict = 'KEEP_1602_WITH_REENTRANT_DECODER' if keep else 'FALLBACK_REPRICE_%d' % c_final
    runtime = time.monotonic() - T0
    require(runtime < 290, 'runtime %.1f s' % runtime)
    report = {
        'rule': 'SIT-BIP-0304 R6.5.8 reentrant s1 decode obligation; 0 consensus bytes',
        'source_sha256': sha(__file__), 'fe1_sha256': sha(FE1P), 'r6_5_6_sha256': sha(R656P),
        'r6_5_7_sha256': sha(R657P), 't1975_sha256': sha(F3P), 't1981_sha256': sha(F4P),
        'reference_kernel_sha256': hashlib.sha256(MY_SRC.encode()).hexdigest(),
        'window_lemma_cases': cases,
        'static_state_lint': lint_res,
        'conformance_vs_unpack_signed': stats,
        'cross_kernel_vs_t1975_t1981': xs,
        'kernel_scope_vs_fe1_verify': scope,
        'race': {'items': cnt, 'iters': RACE_ITERS, 'threads': nthr, 'by_kernel': race},
        'timing_vs_fx_ns': {'fe1r_median': round(statistics.median(tm), 2), 'fx_median': round(statistics.median(tf), 2),
                            'paired_diff_median': round(statistics.median(diff), 3), 'excess_added': round(excess, 3),
                            'rounds': ROUNDS, 'core': core},
        't1981_rerun': {'verdict': rep['verdict'], 'fx_worst_build': rep['fx_worst_build'],
                        'fx_worst_bind_ns': fx_bind, 'builds': rep.get('builds'), 'race': rep['race'],
                        'c_required_fx': rep['c_required_fx'], 'host': rep.get('host')},
        'u_bind_ns': round(U_ns, 3), 'u_mix_1602_ns': round(u_ns, 3),
        'headroom_x': round(u_ns / U_ns, 2) if U_ns > 0 else None,
        'z3': zr, 'z3_version': z3.get_version_string(),
        'c_fe_wu': c_final, 'k_fe': K_FE, 'scratch_stack_bytes': 8208,
        'verdict': verdict,
        'scope': ('x86 host; race regression on x86-TSO. Correctness does not depend on the memory model because the '
                  'kernel has no shared state (lint). V4 exact tail consumption and V5 remain normative. Non-x86 '
                  'decode uplift remains with bounty T-304DS.'),
        'status': 'PASS', 'runtime_s': round(runtime, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS: R6.5.8 | lint fe1r clean, T1975 flagged | conformance %d inputs 0 mismatch | race %d thr fe1r 0 cf %d fx 0 | '
          'fx bind %.1f + excess %.1f = %.1f ns vs U_mix %.2f | C_FE %d | %s | %.1f s' % (
              stats['inputs'], nthr, race['t1975_cf'][tkey]['mismatches'], fx_bind, excess, U_ns, u_ns, c_final,
              verdict, runtime))


if __name__ == '__main__':
    main()
