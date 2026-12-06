#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-E1: SMT-loaded enablement price for the 10 Q5 small-signature candidates.

The frozen v1.2 charges for ML-DSA-44 (3,907 WU) and SLH-DSA-128s (28,105 WU) carry the
R6.5.M2/A3 sibling-load factor k. Q5 (T2277) priced MAYO, OV and QRUOV on an idle pinned core,
so its charges omit k. E1 measures k for each candidate before any can be enabled.
T2285 E1 never ran (file not written, then a 240 s timeout); this rewrite keeps the same rule,
reuses the frozen Q5 tau values instead of re-grinding, and uses small corpora so the run is short.

Rule text:
  E1.1 Every ratio comes from compiled C (OQS_SIG_verify) on one core of an SMT pair, paired
       against Falcon-padded-512 under the same sibling state, order alternated. Four states:
       S0 idle; S1 sibling verifies Falcon; S2 sibling verifies the same algorithm under distinct
       keys (homogeneous block); S3 sibling streams a 64 MiB buffer. r_s = max paired ratio in s.
  E1.2 k = max(1, max_s r_s / r_S0); C_cpu = ceil(1471 * tau_Q5 * r_S0 * (1 + 1.05*(k - 1))).
  E1.3 Monotone: C_ref = max(Q5 C_ref, sig witness, C_cpu); C_first = max(sig+pk witness, C_ref).
       E1 never lowers a Q5 price.
  E1.4 Frozen ML-DSA-44 and SLH-DSA charges must cover 1471 * r_s in every state.
  E1.5 Z3 per state: no block of FA/ML/SLH plus every candidate within 4,000,000 charged WU does
       more than all-Falcon work at that state ratios; a charge one WU under the binding work breaks.
  E1.6 Enables nothing; 0 consensus bytes; v1.2 frozen; Q series stays closed.
Exit 0 iff every check holds. With no SMT sibling the verdict is SIT0002_E1_NO_SMT and the
enablement prerequisite stays open.
'''
import ctypes as ct, json, math, os, platform, subprocess, sys, tempfile, time, warnings
warnings.filterwarnings('ignore')
from fractions import Fraction as Fr
from pathlib import Path
import oqs
from z3 import Real, Solver, Sum, RealVal, get_version_string

BLOCK_WU = 4_000_000
FA_W, ML_W, SLH_W = 1471, 3907, 28105
FA_ALG, ML_ALG = 'Falcon-padded-512', 'ML-DSA-44'
CANDS = ['MAYO-1', 'MAYO-2', 'MAYO-3', 'OV-Is', 'OV-Ip', 'OV-Is-pkc', 'OV-Ip-pkc',
         'OV-Is-pkc-skc', 'OV-Ip-pkc-skc', 'QRUOV-1q127L3-aes']
TAU_Q5 = {'MAYO-1': '1.0015', 'MAYO-2': '1.0019', 'MAYO-3': '1.0014', 'OV-Is': '1.1021',
          'OV-Ip': '1.0255', 'OV-Is-pkc': '1.0337', 'OV-Ip-pkc': '1.0085',
          'OV-Is-pkc-skc': '1.0175', 'OV-Ip-pkc-skc': '1.0076', 'QRUOV-1q127L3-aes': '1.0022'}
Q5_REF = {'OV-Is': 547, 'OV-Ip': 646, 'MAYO-2': 767, 'MAYO-1': 1597, 'OV-Ip-pkc': 1827,
          'OV-Ip-pkc-skc': 1828, 'OV-Is-pkc-skc': 2025, 'OV-Is-pkc': 2049,
          'QRUOV-1q127L3-aes': 2625, 'MAYO-3': 3484}
Q5_FIRST = {'MAYO-1': 1926, 'MAYO-2': 3171, 'MAYO-3': 3673}
FALCON_BLOCK_MULT = Fr(1179201, 1000000)
CAP = Fr(6, 5)
LOAD_COEF = Fr(105, 100)
STATES = ['S0_idle', 'S1_sib_falcon', 'S2_sib_same_alg', 'S3_sib_stream_64MiB']
N_KEYS, PER, ROUNDS = 8, 2, 5
TARGET_NS = 3_000_000
T0 = time.time()
checks, fails = [], []

NATIVE = r'''
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct {
    OQS_SIG *s;
    size_t nk, per, n, pkl, sgl;
    uint8_t *pk, *sig, *msg;
    size_t *slen;
} corpus;

static void fill(uint8_t *p, size_t len, uint64_t x) {
    for (size_t i = 0; i < len; i++) {
        x = x * 6364136223846793005ULL + 1442695040888963407ULL;
        p[i] = (uint8_t)(x >> 56);
    }
}

static int64_t ns_of(struct timespec a, struct timespec b) {
    return (int64_t)(b.tv_sec - a.tv_sec) * 1000000000LL + (int64_t)(b.tv_nsec - a.tv_nsec);
}

void corpus_free(void *v) {
    corpus *c = (corpus *)v;
    if (!c) return;
    if (c->s) OQS_SIG_free(c->s);
    free(c->pk); free(c->sig); free(c->msg); free(c->slen); free(c);
}

void *corpus_new(const char *alg, size_t nk, size_t per, unsigned seed) {
    corpus *c = (corpus *)calloc(1, sizeof *c);
    if (!c) return NULL;
    c->s = OQS_SIG_new(alg);
    if (!c->s) { free(c); return NULL; }
    c->nk = nk; c->per = per; c->n = nk * per;
    c->pkl = c->s->length_public_key;
    c->sgl = c->s->length_signature;
    size_t skl = c->s->length_secret_key;
    c->pk = (uint8_t *)malloc(nk * c->pkl);
    c->sig = (uint8_t *)malloc(c->n * c->sgl);
    c->msg = (uint8_t *)malloc(c->n * 32);
    c->slen = (size_t *)malloc(c->n * sizeof(size_t));
    uint8_t *sk = (uint8_t *)malloc(skl);
    if (!c->pk || !c->sig || !c->msg || !c->slen || !sk) { free(sk); corpus_free(c); return NULL; }
    for (size_t k = 0; k < nk; k++) {
        if (OQS_SIG_keypair(c->s, c->pk + k * c->pkl, sk) != OQS_SUCCESS) {
            OQS_MEM_secure_free(sk, skl); corpus_free(c); return NULL;
        }
        for (size_t j = 0; j < per; j++) {
            size_t i = k * per + j;
            fill(c->msg + 32 * i, 32, ((uint64_t)seed << 32) ^ (uint64_t)i);
            if (OQS_SIG_sign(c->s, c->sig + i * c->sgl, &c->slen[i], c->msg + 32 * i, 32, sk) != OQS_SUCCESS) {
                OQS_MEM_secure_free(sk, skl); corpus_free(c); return NULL;
            }
        }
    }
    OQS_MEM_secure_free(sk, skl);
    return c;
}

static int ver(corpus *c, size_t i, const uint8_t *m, size_t k) {
    return OQS_SIG_verify(c->s, m, 32, c->sig + i * c->sgl, c->slen[i], c->pk + k * c->pkl) == OQS_SUCCESS;
}

int controls(void *v) {
    corpus *c = (corpus *)v;
    int valid = 1, wm = 1, wk = 1, fixed = 1;
    uint8_t m[32];
    for (size_t i = 0; i < c->n; i++) {
        size_t k = i / c->per;
        if (c->slen[i] != c->sgl) fixed = 0;
        if (!ver(c, i, c->msg + 32 * i, k)) valid = 0;
        memcpy(m, c->msg + 32 * i, 32);
        m[31] ^= 0x80;
        if (ver(c, i, m, k)) wm = 0;
        if (c->nk > 1 && ver(c, i, c->msg + 32 * i, (k + 1) % c->nk)) wk = 0;
    }
    return valid | (wm << 1) | (wk << 2) | (fixed << 3);
}

int measure(void *v, size_t reps, int64_t *out) {
    corpus *c = (corpus *)v;
    struct timespec w0, w1;
    clock_gettime(CLOCK_MONOTONIC, &w0);
    for (size_t r = 0; r < reps; r++)
        for (size_t i = 0; i < c->n; i++)
            if (!ver(c, i, c->msg + 32 * i, i / c->per)) return -1;
    clock_gettime(CLOCK_MONOTONIC, &w1);
    out[0] = ns_of(w0, w1);
    return 0;
}

typedef struct {
    pthread_t th;
    volatile int stop;
    int mode, cpu, pinned;
    corpus *c;
    uint8_t *buf;
    size_t bl;
    uint64_t iters, acc;
} load_t;

static void *load_main(void *p) {
    load_t *L = (load_t *)p;
    cpu_set_t cs;
    CPU_ZERO(&cs);
    CPU_SET(L->cpu, &cs);
    L->pinned = pthread_setaffinity_np(pthread_self(), sizeof cs, &cs) == 0;
    uint64_t it = 0, acc = 0;
    while (!L->stop) {
        if (L->mode == 3 && L->buf) {
            for (size_t i = 0; i < L->bl; i += 64) {
                acc += L->buf[i];
                L->buf[i] = (uint8_t)(acc + i);
            }
        } else if (L->c) {
            for (size_t i = 0; i < L->c->n && !L->stop; i++)
                acc += (uint64_t)ver(L->c, i, L->c->msg + 32 * i, i / L->c->per);
        }
        it++;
    }
    L->iters = it;
    L->acc = acc;
    return NULL;
}

void *load_start(int mode, int cpu, void *c) {
    load_t *L = (load_t *)calloc(1, sizeof *L);
    if (!L) return NULL;
    L->mode = mode; L->cpu = cpu; L->c = (corpus *)c;
    if (mode == 3) {
        L->bl = (size_t)64 << 20;
        L->buf = (uint8_t *)malloc(L->bl);
        if (!L->buf) { free(L); return NULL; }
        memset(L->buf, 1, L->bl);
    }
    if (pthread_create(&L->th, NULL, load_main, L) != 0) { free(L->buf); free(L); return NULL; }
    struct timespec ts = {0, 2000000};
    nanosleep(&ts, NULL);
    return L;
}

long long load_stop(void *p, int *pinned) {
    load_t *L = (load_t *)p;
    L->stop = 1;
    pthread_join(L->th, NULL);
    long long it = (long long)L->iters;
    *pinned = L->pinned;
    free(L->buf);
    free(L);
    return it;
}
'''


def check(name, cond):
    checks.append(name)
    if not cond:
        fails.append(name)
    return bool(cond)


def bail(msg):
    print(json.dumps({'failures': fails, 'checks_total': len(checks)}))
    print('FAIL: SIT-BIP-0002 R6.5-E1 | ' + msg + ' | ' + ' ; '.join(fails[:12]))
    sys.exit(1)


def cs(n):
    return 1 if n < 253 else (3 if n <= 0xFFFF else 5)


def ceil_fr(x):
    x = Fr(x)
    return -((-x.numerator) // x.denominator)


def f(x, d=4):
    return round(float(x), d)


def rv(x):
    x = Fr(x)
    return RealVal('%d/%d' % (x.numerator, x.denominator))


def details(a):
    with oqs.Signature(a) as s:
        d = s.details
    return int(d['length_signature']), int(d['length_public_key'])


def slh_alg(en):
    for c in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple'):
        if c in en:
            return c
    return None


def parse_list(s):
    out = []
    for part in s.strip().split(','):
        part = part.strip()
        if not part:
            continue
        if '-' in part:
            a, b = part.split('-')
            out.extend(range(int(a), int(b) + 1))
        else:
            out.append(int(part))
    return out


def pick_pair():
    try:
        allowed = sorted(os.sched_getaffinity(0))
    except Exception:
        return None, None, False
    if not allowed:
        return None, None, False
    mid = len(allowed) // 2
    aset = set(allowed)
    for c in allowed[mid:] + allowed[:mid]:
        try:
            sibs = parse_list(Path('/sys/devices/system/cpu/cpu%d/topology/thread_siblings_list' % c).read_text())
        except Exception:
            continue
        for x in sibs:
            if x != c and x in aset:
                return c, x, True
    if len(allowed) >= 2:
        c = allowed[mid]
        x = allowed[mid - 1] if mid > 0 else allowed[mid + 1]
        return c, x, False
    return allowed[0], None, False


def build(tmp):
    src, so = Path(tmp) / 'e1.c', Path(tmp) / 'e1.so'
    src.write_text(NATIVE, encoding='utf-8')
    cmd = ['cc', '-std=gnu11', '-O2', '-fPIC', '-shared', str(src), '-I/usr/local/include',
           '-L/usr/local/lib', '-L/usr/local/lib64', '-Wl,-rpath,/usr/local/lib',
           '-Wl,-rpath,/usr/local/lib64', '-loqs', '-lcrypto', '-pthread', '-o', str(so)]
    subprocess.run(cmd, check=True, timeout=120)
    lib = ct.CDLL(str(so))
    P, S, I64 = ct.c_void_p, ct.c_size_t, ct.POINTER(ct.c_int64)
    lib.corpus_new.argtypes, lib.corpus_new.restype = [ct.c_char_p, S, S, ct.c_uint], P
    lib.corpus_free.argtypes, lib.corpus_free.restype = [P], None
    lib.controls.argtypes, lib.controls.restype = [P], ct.c_int
    lib.measure.argtypes, lib.measure.restype = [P, S, I64], ct.c_int
    lib.load_start.argtypes, lib.load_start.restype = [ct.c_int, ct.c_int, P], P
    lib.load_stop.argtypes, lib.load_stop.restype = [P, ct.POINTER(ct.c_int)], ct.c_longlong
    return lib


class Corp:
    def __init__(self, lib, alg, nk, per, seed):
        self.lib, self.alg, self.n = lib, alg, nk * per
        self.h = lib.corpus_new(alg.encode(), nk, per, seed)
        self.flags = lib.controls(self.h) if self.h else 0

    def timed(self, reps):
        out = (ct.c_int64 * 1)()
        rc = self.lib.measure(self.h, reps, out)
        return Fr(max(1, int(out[0])), reps * self.n), rc == 0

    def calib(self):
        t, _ = self.timed(1)
        return max(1, math.ceil(TARGET_NS / max(1.0, float(t) * self.n)))

    def free(self):
        if self.h:
            self.lib.corpus_free(self.h)
            self.h = None


def paired(lib, fa, cand, rf, rc, mode, sib, lc):
    h = None
    if mode:
        h = lib.load_start(mode, sib, lc.h if lc is not None else None)
        if not h:
            return None, False, 0, 0
    rs, ok = [], True
    for rd in range(ROUNDS):
        if rd % 2 == 0:
            tf, o1 = fa.timed(rf)
            tc, o2 = cand.timed(rc)
        else:
            tc, o2 = cand.timed(rc)
            tf, o1 = fa.timed(rf)
        ok = ok and o1 and o2
        rs.append(tc / tf)
    it, pinned = 0, 1
    if h:
        pv = ct.c_int(0)
        it = int(lib.load_stop(h, ct.byref(pv)))
        pinned = pv.value
    return max(rs), ok, it, pinned


def main():
    core, sib, smt = pick_pair()
    if core is not None:
        try:
            os.sched_setaffinity(0, {core})
        except Exception:
            pass
    en = set(oqs.get_enabled_sig_mechanisms())
    SLH = slh_alg(en)
    if not check('anchors_enabled', FA_ALG in en and ML_ALG in en and SLH is not None):
        bail('anchors missing')
    if not check('second_cpu_found', sib is not None):
        bail('no second cpu for sibling load')
    tmp = tempfile.mkdtemp(prefix='e1_')
    try:
        lib = build(tmp)
    except Exception as e:
        check('native_build', False)
        bail('native build failed: %s' % str(e)[:80])

    fa = Corp(lib, FA_ALG, N_KEYS, PER, 11)
    fa_load = Corp(lib, FA_ALG, 2, 2, 21)
    check('falcon_corpora_ok', bool(fa.h) and fa.flags == 15 and bool(fa_load.h) and fa_load.flags == 15)
    skipped = {c: 'not_enabled' for c in CANDS if c not in en}
    algs = [ML_ALG, SLH] + [c for c in CANDS if c in en]
    main_c, load_c = {}, {}
    for i, a in enumerate(algs):
        nk, per = (2, 1) if a == SLH else (N_KEYS, PER)
        m = Corp(lib, a, nk, per, 100 + i)
        l = Corp(lib, a, 1 if a == SLH else 2, 1, 300 + i)
        good = bool(m.h) and bool(l.h) and m.flags == 15 and l.flags == 15
        if not check('controls:' + a, good):
            skipped[a] = 'controls_m%d_l%d' % (m.flags, l.flags)
            m.free()
            l.free()
            continue
        main_c[a], load_c[a] = m, l
    check('anchor_corpora_ok', ML_ALG in main_c and SLH in main_c)
    n_en = len([c for c in CANDS if c in en])
    check('all_enabled_candidates_built', n_en > 0 and all(c in main_c for c in CANDS if c in en))
    if fails:
        bail('corpus')

    rf = fa.calib()
    reps = {a: c.calib() for a, c in main_c.items()}
    r = {a: [None] * 4 for a in main_c}
    load_info = {}
    ok_all = True
    for s in range(4):
        for a in main_c:
            lc = fa_load if s == 1 else (load_c[a] if s == 2 else None)
            rr, ok, it, pinned = paired(lib, fa, main_c[a], rf, reps[a], s, sib, lc)
            ok_all = ok_all and ok and rr is not None
            r[a][s] = rr
            if s:
                li = load_info.setdefault(STATES[s], {'min_iters': None, 'all_pinned': True})
                li['min_iters'] = it if li['min_iters'] is None else min(li['min_iters'], it)
                li['all_pinned'] = li['all_pinned'] and bool(pinned)
    check('timed_all_valid', ok_all)
    if fails:
        bail('timing')
    for st, li in load_info.items():
        check('load_ran:' + st, bool(li['min_iters']) and li['min_iters'] > 0)
        check('load_pinned:' + st, li['all_pinned'])

    ml, sl = r[ML_ALG], r[SLH]
    for s in range(4):
        check('ml_frozen_covers:' + STATES[s], FA_W * ml[s] <= ML_W)
        check('slh_frozen_covers:' + STATES[s], FA_W * sl[s] <= SLH_W)
    k_ml = max(Fr(1), max(ml) / ml[0])
    k_sl = max(Fr(1), max(sl) / sl[0])

    rows, cref, wmaxd = {}, {}, {}
    for c in CANDS:
        if c not in main_c:
            continue
        rc_ = r[c]
        r0, rmax = rc_[0], max(rc_)
        k = max(Fr(1), rmax / r0)
        tau = Fr(TAU_Q5[c])
        lf = 1 + LOAD_COEF * (k - 1)
        cpu = ceil_fr(FA_W * tau * r0 * lf)
        sig, pk = details(c)
        wf = cs(sig) + sig + cs(pk) + pk
        wr = cs(sig) + sig
        cr = max(Q5_REF[c], wr, cpu)
        cfirst = max(wf, cr)
        wmax = FA_W * tau * rmax
        check('covers_all_states:' + c, all(FA_W * tau * x <= cr for x in rc_))
        check('load_factor_ge_k:' + c, r0 * lf >= rmax)
        check('monotone_vs_q5:' + c, cr >= Q5_REF[c])
        n_blk = BLOCK_WU // cr
        mult = FALCON_BLOCK_MULT * Fr(n_blk) * wmax / BLOCK_WU
        check('cap_holds:' + c, mult <= FALCON_BLOCK_MULT and mult <= CAP)
        cref[c], wmaxd[c] = cr, wmax
        rows[c] = {'alg': c, 'sig_B': sig, 'pk_B': pk, 'tau_q5': f(tau),
                   'r_by_state': {STATES[i]: f(x) for i, x in enumerate(rc_)},
                   'worst_state': STATES[rc_.index(rmax)], 'k': f(k), 'load_factor': f(lf),
                   'charge_cpu_e1_wu': cpu, 'q5_ref_wu': Q5_REF[c], 'charge_ref_e1_wu': cr,
                   'charge_first_e1_wu': cfirst, 'q5_first_wu': Q5_FIRST.get(c),
                   'e1_binds': cpu > max(Q5_REF[c], wr),
                   'uplift_ref_vs_q5': f(Fr(cr, Q5_REF[c])),
                   'block_honest_multiple': f(mult, 6),
                   'pareto_first': cfirst < ML_W, 'pareto_ref': cr < ML_W,
                   'first_per_block': BLOCK_WU // cfirst, 'ref_per_block': n_blk}

    z_states = {}
    for s in range(4):
        sv = Solver()
        nF, nM, nS = Real('nF'), Real('nM'), Real('nS')
        sv.add(nF >= 0, nM >= 0, nS >= 0)
        w = [FA_W * nF, ML_W * nM, SLH_W * nS]
        cw = [FA_W * nF, rv(FA_W * ml[s]) * nM, rv(FA_W * sl[s]) * nS]
        for i, c in enumerate(rows):
            n = Real('n%d' % i)
            sv.add(n >= 0)
            w.append(cref[c] * n)
            cw.append(rv(FA_W * Fr(TAU_Q5[c]) * r[c][s]) * n)
        sv.add(Sum(w) <= BLOCK_WU, Sum(cw) > BLOCK_WU)
        z_states[STATES[s]] = str(sv.check())
        check('z3_unsat:' + STATES[s], z_states[STATES[s]] == 'unsat')
    ctrl_alg = max(rows, key=lambda c: wmaxd[c] / cref[c]) if rows else None
    z_ctrl = 'n/a'
    if ctrl_alg:
        cc = ceil_fr(wmaxd[ctrl_alg]) - 1
        n = Real('n_ctrl')
        s2 = Solver()
        s2.add(n >= 0, cc * n <= BLOCK_WU, rv(wmaxd[ctrl_alg]) * n > BLOCK_WU)
        z_ctrl = str(s2.check())
        check('z3_control_one_less_sat', z_ctrl == 'sat')

    for c in list(main_c.values()) + list(load_c.values()) + [fa, fa_load]:
        c.free()

    pf = sorted([x for x in rows.values() if x['pareto_first']], key=lambda x: (x['charge_first_e1_wu'], x['alg']))
    pr = sorted([x for x in rows.values() if x['pareto_ref']], key=lambda x: (x['charge_ref_e1_wu'], x['alg']))
    lost_first = sorted(c for c in Q5_FIRST if c in rows and not rows[c]['pareto_first'])
    lost_ref = sorted(c for c in Q5_REF if c in rows and not rows[c]['pareto_ref'])
    kmax = max(rows.values(), key=lambda x: x['k']) if rows else None
    binds = sorted(c for c in rows if rows[c]['e1_binds'])
    rules = [
        'E1.1 Paired native C ratios vs Falcon-padded-512 on one SMT core in 4 sibling states: idle, Falcon, same-alg distinct keys, 64 MiB stream.',
        'E1.2 k = max(1, max_s r_s / r_S0); C_cpu = ceil(1471 * tau_Q5 * r_S0 * (1 + 1.05*(k-1))).',
        'E1.3 C_ref = max(Q5 C_ref, sig witness, C_cpu); C_first = max(sig+pk witness, C_ref); never below Q5.',
        'E1.4 Frozen ML-DSA-44 3907 WU and SLH-DSA 28105 WU cover 1471*r_s in every state.',
        'E1.5 Z3 per state: charged block <= 4,000,000 WU implies work <= all-Falcon; charge-1 control breaks.',
        'E1.6 Enables nothing; 0 consensus bytes; v1.2 frozen; Q series closed.']
    if fails:
        verdict = 'SIT0002_E1_FAIL'
    elif not smt:
        verdict = 'SIT0002_E1_NO_SMT'
    else:
        verdict = 'SIT0002_E1_SMT_LOADED_PRICED'
    report = {
        'spec': 'SIT-BIP-0002 R6.5-E1 (enablement prerequisite named in Q5.6)', 'rules': rules,
        'cpu': core, 'sibling_cpu': sib, 'smt_pair': smt, 'machine': platform.machine(),
        'load_info': load_info,
        'ml_ratio_by_state': {STATES[i]: f(x) for i, x in enumerate(ml)}, 'ml_k': f(k_ml),
        'slh_ratio_by_state': {STATES[i]: f(x) for i, x in enumerate(sl)}, 'slh_k': f(k_sl),
        'skipped': skipped,
        'table': sorted(rows.values(), key=lambda x: (x['charge_ref_e1_wu'], x['alg'])),
        'e1_binds': binds,
        'pareto_first_e1': [(x['alg'], x['charge_first_e1_wu'], x['k']) for x in pf],
        'pareto_ref_e1': [(x['alg'], x['charge_ref_e1_wu'], x['k']) for x in pr],
        'lost_vs_q5': {'first': lost_first, 'ref': lost_ref},
        'z3': {'per_state': z_states, 'control_one_less': z_ctrl, 'control_alg': ctrl_alg,
               'version': get_version_string()},
        'checks_passed': len(checks) - len(fails), 'checks_total': len(checks), 'failures': fails,
        'verdict': verdict,
        'scope': 'One host, one SMT pair, liboqs from compiled C, no interpreter in timed regions. tau reused from Q5 (T2277), not re-ground. Load thread pinned via pthread_setaffinity_np. Price-only; no security claim; enables nothing; 0 consensus bytes; v1.2 frozen. Cross-CPU SMT behaviour pending bounty. No Core acceptance test.',
        'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    if fails:
        print('FAIL: SIT-BIP-0002 R6.5-E1 | ' + ' ; '.join(fails[:12]))
        sys.exit(1)
    br = pr[0] if pr else None
    print('PASS: SIT-BIP-0002 R6.5-E1 | %s | smt %s cpu %s/%s | %d candidates | k max %.4f (%s, %s) | E1 binds %s | ref <3907: %d%s | first <3907: %d | lost vs Q5 first %s ref %s | ML k %.3f SLH k %.3f | z3 %s control %s' % (
        verdict, smt, core, sib, len(rows), kmax['k'] if kmax else 0, kmax['alg'] if kmax else '-',
        kmax['worst_state'] if kmax else '-', binds, len(pr),
        (' (best %s %d WU)' % (br['alg'], br['charge_ref_e1_wu'])) if br else '', len(pf),
        lost_first, lost_ref, float(k_ml), float(k_sl),
        ','.join(sorted(set(z_states.values()))), z_ctrl))


if __name__ == '__main__':
    main()
