#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-E2: block-shaped, SMT-loaded enablement price for the 10 Q5/E1 candidates.

E1 (T2290) priced MAYO/OV/QRUOV from hot 16-item loops under 4 SMT sibling states. RT-Q3D
(T2279, T2286) asked what a hot loop cannot show: does a full 4,000,000 WU block of distinct keys
(spread) or of one key plus every reference spend that fits (dense) cost more per check than the
loop said? Both RT-Q3D runs died before executing. E2 times exactly those block shapes in native C
and folds them into the E1 price.

Rule text:
  E2.1 Shapes are real blocks at the E1 charges. Spread: floor(4e6 / C1_first) inputs, each under a
       distinct key, shuffled. Dense: one first spend plus floor((4e6 - C1_first) / C1_ref) references
       to the same key, shuffled. Baseline: an all-Falcon-padded-512 block of 2,719 inputs in the same
       shape (1,024 distinct keys cycled for spread, which favours Falcon, so it is conservative; one
       key for dense). Native OQS_SIG_verify only, one pinned core, paired, order alternated, 5 rounds.
       r_shape = max over rounds of the per-check time ratio.
  E2.2 lf = 1 + 1.05*(k_E1 - 1), with k_E1 frozen from T2290.
       C2_ref   = max(C1_ref, sig witness, ceil(1471 * tau_Q5 * r_dense  * lf)).
       C2_first = max(sig+pk witness, C2_ref, ceil(1471 * tau_Q5 * r_spread * lf)).
       E2 never lowers an E1 or Q5 price.
  E2.3 Every homogeneous block re-filled at E2 charges, plus one shuffled mixed block that gives each
       of the 12 algorithms (10 candidates, ML-DSA-44, SLH-DSA-128s) 1/12 of 4e6 WU of dense
       references, must time at most 1.2/1.179201 = 1.01764x the all-Falcon block (RT-Q3D cap).
  E2.4 The frozen ML-DSA-44 3,907 WU and SLH-DSA-128s 28,105 WU charges must cover
       1471 * r_shape * lf_E1 in both shapes.
  E2.5 Z3 per shape: no FA/ML/SLH/candidate mix within 4e6 charged WU exceeds all-Falcon work. The
       price side is the E2 integer charge and the work side is the measured block ratio. A charge
       one WU short for the tightest candidate must be sat.
  E2.6 Enables nothing; 0 consensus bytes; v1.2 frozen; Q series closed. Cross-CPU behaviour is
       the open T-E1-SMT-LOAD-XCPU bounty.
'''
import ctypes as ct, json, math, os, platform, random, subprocess, sys, tempfile, time, warnings
warnings.filterwarnings('ignore')
from fractions import Fraction as Fr
from pathlib import Path
import oqs
from z3 import Real, Solver, Sum, RealVal, get_version_string

BLOCK_WU = 4_000_000
FA_W, ML_W, SLH_W = 1471, 3907, 28105
FA_N = BLOCK_WU // FA_W
FA_ALG, ML_ALG = 'Falcon-padded-512', 'ML-DSA-44'
CANDS = ['MAYO-1', 'MAYO-2', 'MAYO-3', 'OV-Is', 'OV-Ip', 'OV-Is-pkc', 'OV-Ip-pkc',
         'OV-Is-pkc-skc', 'OV-Ip-pkc-skc', 'QRUOV-1q127L3-aes']
TAU_Q5 = {'MAYO-1': '1.0015', 'MAYO-2': '1.0019', 'MAYO-3': '1.0014', 'OV-Is': '1.1021',
          'OV-Ip': '1.0255', 'OV-Is-pkc': '1.0337', 'OV-Ip-pkc': '1.0085',
          'OV-Is-pkc-skc': '1.0175', 'OV-Ip-pkc-skc': '1.0076', 'QRUOV-1q127L3-aes': '1.0022'}
Q5_REF = {'OV-Is': 547, 'OV-Ip': 646, 'MAYO-2': 767, 'MAYO-1': 1597, 'OV-Ip-pkc': 1827,
          'OV-Ip-pkc-skc': 1828, 'OV-Is-pkc-skc': 2025, 'OV-Is-pkc': 2049,
          'QRUOV-1q127L3-aes': 2625, 'MAYO-3': 3484}
E1_REF = {'OV-Is': 611, 'OV-Ip': 714, 'MAYO-2': 1024, 'MAYO-1': 1978, 'OV-Ip-pkc': 2308,
          'OV-Ip-pkc-skc': 2351, 'OV-Is-pkc': 2645, 'OV-Is-pkc-skc': 2659,
          'QRUOV-1q127L3-aes': 3424, 'MAYO-3': 4626}
E1_K = {'OV-Is': '1.0', 'OV-Ip': '1.0', 'MAYO-2': '1.2073', 'MAYO-1': '1.1254',
        'OV-Ip-pkc': '1.1402', 'OV-Ip-pkc-skc': '1.1673', 'OV-Is-pkc': '1.1763',
        'OV-Is-pkc-skc': '1.1924', 'QRUOV-1q127L3-aes': '1.0', 'MAYO-3': '1.2005'}
ML_K, SLH_K = Fr('1.125'), Fr('1.171')
LOAD_COEF = Fr(105, 100)
CAP_REL = Fr(6, 5) / Fr(1179201, 1000000)
ROUNDS, FA_SPREAD_KEYS, DENSE_SIGS, SPREAD_CAP, SLH_SIGS = 5, 1024, 256, 2048, 4
T0 = time.time()
checks, fails = [], []

NATIVE = r'''
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct {
    OQS_SIG *s;
    size_t nk, ns, pkl, sgl;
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

void *corpus_new(const char *alg, size_t nk, size_t ns, unsigned seed) {
    corpus *c = (corpus *)calloc(1, sizeof *c);
    if (!c) return NULL;
    c->s = OQS_SIG_new(alg);
    if (!c->s || nk == 0 || ns < nk) { corpus_free(c); return NULL; }
    c->nk = nk; c->ns = ns;
    c->pkl = c->s->length_public_key;
    c->sgl = c->s->length_signature;
    size_t skl = c->s->length_secret_key;
    c->pk = (uint8_t *)malloc(nk * c->pkl);
    c->sig = (uint8_t *)malloc(ns * c->sgl);
    c->msg = (uint8_t *)malloc(ns * 32);
    c->slen = (size_t *)malloc(ns * sizeof(size_t));
    uint8_t *sk = (uint8_t *)malloc(skl);
    if (!c->pk || !c->sig || !c->msg || !c->slen || !sk) { free(sk); corpus_free(c); return NULL; }
    for (size_t k = 0; k < nk; k++) {
        if (OQS_SIG_keypair(c->s, c->pk + k * c->pkl, sk) != OQS_SUCCESS) {
            OQS_MEM_secure_free(sk, skl); corpus_free(c); return NULL;
        }
        for (size_t i = k; i < ns; i += nk) {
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
    for (size_t i = 0; i < c->ns; i++) {
        size_t k = i % c->nk;
        if (c->slen[i] != c->sgl) fixed = 0;
        if (!ver(c, i, c->msg + 32 * i, k)) valid = 0;
        memcpy(m, c->msg + 32 * i, 32);
        m[31] ^= 0x80;
        if (ver(c, i, m, k)) wm = 0;
        if (c->nk > 1 && ver(c, i, c->msg + 32 * i, (k + 1) % c->nk)) wk = 0;
    }
    return valid | (wm << 1) | (wk << 2) | (fixed << 3);
}

int measure_jobs(void **cs, const int *ci, const size_t *si, size_t n, int64_t *out) {
    struct timespec a, b;
    clock_gettime(CLOCK_MONOTONIC, &a);
    for (size_t j = 0; j < n; j++) {
        corpus *c = (corpus *)cs[ci[j]];
        size_t i = si[j];
        if (!ver(c, i, c->msg + 32 * i, i % c->nk)) return -1;
    }
    clock_gettime(CLOCK_MONOTONIC, &b);
    out[0] = ns_of(a, b);
    return 0;
}
'''


def check(name, cond):
    checks.append(name)
    if not cond:
        fails.append(name)
    return bool(cond)


def bail(msg):
    print(json.dumps({'failures': fails, 'checks_total': len(checks)}))
    print('FAIL: SIT-BIP-0002 R6.5-E2 | ' + msg + ' | ' + ' ; '.join(fails[:12]))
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


def lf(k):
    return 1 + LOAD_COEF * (Fr(k) - 1)


def med(xs):
    s = sorted(xs)
    return s[len(s) // 2]


def details(a):
    with oqs.Signature(a) as s:
        d = s.details
    return int(d['length_signature']), int(d['length_public_key'])


def slh_alg(en):
    for c in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple'):
        if c in en:
            return c
    return None


def build(tmp):
    src, so = Path(tmp) / 'e2.c', Path(tmp) / 'e2.so'
    src.write_text(NATIVE, encoding='utf-8')
    cmd = ['cc', '-std=gnu11', '-O2', '-fPIC', '-shared', str(src), '-I/usr/local/include',
           '-L/usr/local/lib', '-L/usr/local/lib64', '-Wl,-rpath,/usr/local/lib',
           '-Wl,-rpath,/usr/local/lib64', '-loqs', '-lcrypto', '-pthread', '-o', str(so)]
    subprocess.run(cmd, check=True, timeout=120)
    lib = ct.CDLL(str(so))
    P, S = ct.c_void_p, ct.c_size_t
    lib.corpus_new.argtypes, lib.corpus_new.restype = [ct.c_char_p, S, S, ct.c_uint], P
    lib.corpus_free.argtypes, lib.corpus_free.restype = [P], None
    lib.controls.argtypes, lib.controls.restype = [P], ct.c_int
    lib.measure_jobs.argtypes = [ct.POINTER(P), ct.POINTER(ct.c_int), ct.POINTER(S), S,
                                 ct.POINTER(ct.c_int64)]
    lib.measure_jobs.restype = ct.c_int
    return lib


class Bench:
    def __init__(self, lib):
        self.lib, self.h, self.arr = lib, [], None

    def corp(self, alg, nk, ns, seed):
        h = self.lib.corpus_new(alg.encode(), nk, ns, seed)
        if not h:
            return None, 0
        fl = self.lib.controls(h)
        self.h.append(h)
        return len(self.h) - 1, fl

    def freeze(self):
        self.arr = (ct.c_void_p * len(self.h))(*self.h)

    def jobs(self, pairs):
        n = len(pairs)
        ci = (ct.c_int * n)(*[p[0] for p in pairs])
        si = (ct.c_size_t * n)(*[p[1] for p in pairs])
        return (ci, si, n)

    def run(self, jb):
        out = (ct.c_int64 * 1)()
        rc = self.lib.measure_jobs(self.arr, jb[0], jb[1], jb[2], out)
        return max(1, int(out[0])), rc == 0

    def free(self):
        for h in self.h:
            self.lib.corpus_free(h)
        self.h = []


def paired(B, jc, jf):
    _, o1 = B.run(jc)
    _, o2 = B.run(jf)
    ok = o1 and o2
    tcl, tfl = [], []
    for rd in range(ROUNDS):
        if rd % 2 == 0:
            tf, a = B.run(jf)
            tc, b = B.run(jc)
        else:
            tc, b = B.run(jc)
            tf, a = B.run(jf)
        ok = ok and a and b
        tcl.append(tc)
        tfl.append(tf)
    nc, nf = jc[2], jf[2]
    r = [Fr(tc, nc) / Fr(tf, nf) for tc, tf in zip(tcl, tfl)]
    D = [Fr(tc, tf) for tc, tf in zip(tcl, tfl)]
    return {'r_max': max(r), 'r_med': med(r), 'D_med': med(D), 'ok': ok}


def main():
    core = None
    try:
        allowed = sorted(os.sched_getaffinity(0))
        core = allowed[len(allowed) // 2]
        os.sched_setaffinity(0, {core})
    except Exception:
        pass
    en = set(oqs.get_enabled_sig_mechanisms())
    SLH = slh_alg(en)
    if not check('anchors_enabled', FA_ALG in en and ML_ALG in en and SLH is not None):
        bail('anchors missing')
    tmp = tempfile.mkdtemp(prefix='e2_')
    try:
        lib = build(tmp)
    except Exception as e:
        check('native_build', False)
        bail('native build failed: %s' % str(e)[:80])
    B = Bench(lib)
    rng = random.Random(2291)

    def shuffled(slot, nsig, n):
        js = [(slot, j % nsig) for j in range(n)]
        rng.shuffle(js)
        return js

    fsp, fl1 = B.corp(FA_ALG, FA_SPREAD_KEYS, FA_SPREAD_KEYS, 11)
    fdn, fl2 = B.corp(FA_ALG, 1, DENSE_SIGS, 12)
    check('falcon_corpora_ok', fsp is not None and fdn is not None and fl1 == 15 and fl2 == 15)
    nml, nsl = BLOCK_WU // ML_W, BLOCK_WU // SLH_W
    msp, g1 = B.corp(ML_ALG, nml, nml, 21)
    mdn, g2 = B.corp(ML_ALG, 1, DENSE_SIGS, 22)
    ssp, g3 = B.corp(SLH, SLH_SIGS, SLH_SIGS, 31)
    sdn, g4 = B.corp(SLH, 1, SLH_SIGS, 32)
    check('anchor_corpora_ok', None not in (msp, mdn, ssp, sdn) and (g1, g2, g3, g4) == (15, 15, 15, 15))
    skipped, spec = {}, {}
    for i, c in enumerate(CANDS):
        if c not in en:
            skipped[c] = 'not_enabled'
            continue
        sig, pk = details(c)
        wr = cs(sig) + sig
        wf = wr + cs(pk) + pk
        c1r = E1_REF[c]
        c1f = max(wf, c1r)
        n_sp = BLOCK_WU // c1f
        n_dn = 1 + (BLOCK_WU - c1f) // c1r
        k_sp = min(n_sp, SPREAD_CAP)
        s_dn = min(DENSE_SIGS, n_dn)
        sp, h1 = B.corp(c, k_sp, k_sp, 500 + i)
        dn, h2 = B.corp(c, 1, s_dn, 700 + i)
        if not check('controls:' + c, sp is not None and dn is not None and h1 == 15 and h2 == 15):
            skipped[c] = 'controls_%d_%d' % (h1, h2)
            continue
        spec[c] = {'sig': sig, 'pk': pk, 'wr': wr, 'wf': wf, 'c1r': c1r, 'c1f': c1f, 'n_sp': n_sp,
                   'n_dn': n_dn, 'k_sp': k_sp, 's_dn': s_dn, 'sp': sp, 'dn': dn}
    check('all_enabled_candidates_built', len(spec) > 0 and all(c in spec for c in CANDS if c in en))
    if fails:
        B.free()
        bail('corpus')
    B.freeze()

    J, raw = {}, {}
    J[('FA', 'spread')] = B.jobs(shuffled(fsp, FA_SPREAD_KEYS, FA_N))
    J[('FA', 'dense')] = B.jobs(shuffled(fdn, DENSE_SIGS, FA_N))
    J[('ML', 'spread')] = B.jobs(shuffled(msp, nml, nml))
    J[('ML', 'dense')] = B.jobs(shuffled(mdn, DENSE_SIGS, nml))
    J[('SLH', 'spread')] = B.jobs(shuffled(ssp, SLH_SIGS, nsl))
    J[('SLH', 'dense')] = B.jobs(shuffled(sdn, SLH_SIGS, nsl))
    for c, s in spec.items():
        raw[(c, 'spread')] = shuffled(s['sp'], s['k_sp'], s['n_sp'])
        raw[(c, 'dense')] = shuffled(s['dn'], s['s_dn'], s['n_dn'])
        J[(c, 'spread')] = B.jobs(raw[(c, 'spread')])
        J[(c, 'dense')] = B.jobs(raw[(c, 'dense')])

    res, ok_all = {}, True
    for a in ['ML', 'SLH'] + list(spec):
        for sh in ('spread', 'dense'):
            p = paired(B, J[(a, sh)], J[('FA', sh)])
            ok_all = ok_all and p['ok']
            res[(a, sh)] = p
    check('timed_all_valid', ok_all)
    if fails:
        B.free()
        bail('timing')

    lml, lsl = lf(ML_K), lf(SLH_K)
    anchors = {}
    for a, W, L in (('ML', ML_W, lml), ('SLH', SLH_W, lsl)):
        for sh in ('spread', 'dense'):
            need = FA_W * res[(a, sh)]['r_max'] * L
            check('%s_frozen_covers_%s' % (a, sh), need <= W)
            anchors['%s_%s' % (a, sh)] = {'r_max': f(res[(a, sh)]['r_max']), 'loaded_need_wu': f(need, 1),
                                          'frozen_wu': W, 'block_ratio_med': f(res[(a, sh)]['D_med'])}

    rows, wk, c2r_d, c2f_d = {}, {}, {}, {}
    for c, s in spec.items():
        tau, L = Fr(TAU_Q5[c]), lf(E1_K[c])
        rsp, rdn = res[(c, 'spread')]['r_max'], res[(c, 'dense')]['r_max']
        wk[(c, 'spread')] = FA_W * tau * rsp * L
        wk[(c, 'dense')] = FA_W * tau * rdn * L
        cpu_dn, cpu_sp = ceil_fr(wk[(c, 'dense')]), ceil_fr(wk[(c, 'spread')])
        c2r = max(s['c1r'], s['wr'], cpu_dn)
        c2f = max(s['wf'], c2r, cpu_sp)
        c2r_d[c], c2f_d[c] = c2r, c2f
        n2sp = BLOCK_WU // c2f
        n2dn = 1 + (BLOCK_WU - c2f) // c2r
        check('monotone:' + c, c2r >= s['c1r'] and c2f >= s['c1f'] and c2r >= Q5_REF[c])
        check('arith_dominance:' + c, Fr(n2sp) * wk[(c, 'spread')] <= BLOCK_WU and
              Fr(n2dn) * wk[(c, 'dense')] <= BLOCK_WU)
        D2 = {}
        for sh, n1, n2 in (('spread', s['n_sp'], n2sp), ('dense', s['n_dn'], n2dn)):
            if n2 == n1:
                D2[sh] = res[(c, sh)]['D_med']
            else:
                p = paired(B, B.jobs(raw[(c, sh)][:n2]), J[('FA', sh)])
                check('retime_valid:%s:%s' % (c, sh), p['ok'])
                D2[sh] = p['D_med']
            check('block_cap:%s:%s' % (c, sh), D2[sh] <= CAP_REL)
        binds = c2r > s['c1r'] or c2f > s['c1f']
        rows[c] = {'alg': c, 'sig_B': s['sig'], 'pk_B': s['pk'], 'tau_q5': f(tau), 'k_e1': E1_K[c],
                   'load_factor': f(L), 'r_spread_max': f(rsp), 'r_dense_max': f(rdn),
                   'n_e1_spread': s['n_sp'], 'distinct_keys_spread': s['k_sp'], 'n_e1_dense': s['n_dn'],
                   'e1_block_D_spread': f(res[(c, 'spread')]['D_med']),
                   'e1_block_D_dense': f(res[(c, 'dense')]['D_med']),
                   'charge_ref_e1_wu': s['c1r'], 'charge_first_e1_wu': s['c1f'],
                   'charge_ref_e2_wu': c2r, 'charge_first_e2_wu': c2f, 'e2_binds': binds,
                   'n_e2_spread': n2sp, 'n_e2_dense': n2dn,
                   'e2_block_D_spread': f(D2['spread']), 'e2_block_D_dense': f(D2['dense']),
                   'pareto_first': c2f < ML_W, 'pareto_ref': c2r < ML_W}

    algs = list(spec) + ['ML', 'SLH']
    share = BLOCK_WU // len(algs)
    mix, charged, mix_counts = [], 0, {}
    for a in algs:
        if a == 'ML':
            price, slot, ns = ML_W, mdn, DENSE_SIGS
        elif a == 'SLH':
            price, slot, ns = SLH_W, sdn, SLH_SIGS
        else:
            price, slot, ns = c2r_d[a], spec[a]['dn'], spec[a]['s_dn']
        n = share // price
        mix += [(slot, j % ns) for j in range(n)]
        charged += n * price
        mix_counts[a] = n
    rng.shuffle(mix)
    check('mix_within_block', charged <= BLOCK_WU)
    pm = paired(B, B.jobs(mix), J[('FA', 'dense')])
    check('mix_valid', pm['ok'])
    check('mix_cap', pm['D_med'] <= CAP_REL)

    z = {}
    for sh in ('spread', 'dense'):
        sv = Solver()
        nF, nM, nS = Real('nF'), Real('nM'), Real('nS')
        sv.add(nF >= 0, nM >= 0, nS >= 0)
        price = [FA_W * nF, ML_W * nM, SLH_W * nS]
        work = [FA_W * nF, rv(FA_W * res[('ML', sh)]['r_max'] * lml) * nM,
                rv(FA_W * res[('SLH', sh)]['r_max'] * lsl) * nS]
        for i, c in enumerate(rows):
            n = Real('n%d' % i)
            sv.add(n >= 0)
            price.append((c2f_d[c] if sh == 'spread' else c2r_d[c]) * n)
            work.append(rv(wk[(c, sh)]) * n)
        sv.add(Sum(price) <= BLOCK_WU, Sum(work) > BLOCK_WU)
        z[sh] = str(sv.check())
        check('z3_unsat:' + sh, z[sh] == 'unsat')
    tight = max(wk, key=lambda k: wk[k] / (c2f_d[k[0]] if k[1] == 'spread' else c2r_d[k[0]]))
    cc = ceil_fr(wk[tight]) - 1
    n = Real('n_ctrl')
    s2 = Solver()
    s2.add(n >= 0, cc * n <= BLOCK_WU, rv(wk[tight]) * n > BLOCK_WU)
    z_ctrl = str(s2.check())
    check('z3_control_one_less_sat', z_ctrl == 'sat')
    B.free()

    pf = sorted([x for x in rows.values() if x['pareto_first']], key=lambda x: (x['charge_first_e2_wu'], x['alg']))
    pr = sorted([x for x in rows.values() if x['pareto_ref']], key=lambda x: (x['charge_ref_e2_wu'], x['alg']))
    binds = sorted(c for c in rows if rows[c]['e2_binds'])
    worst = max(rows.values(), key=lambda x: max(x['e2_block_D_spread'], x['e2_block_D_dense']))
    verdict = 'SIT0002_E2_FAIL' if fails else 'SIT0002_E2_BLOCK_SHAPED_PRICED'
    report = {
        'spec': 'SIT-BIP-0002 R6.5-E2 (block-shaped enablement price; answers RT-Q3D)',
        'cpu': core, 'machine': platform.machine(), 'rounds': ROUNDS, 'falcon_block_inputs': FA_N,
        'cap_rel': f(CAP_REL, 5), 'anchors': anchors, 'skipped': skipped,
        'table': sorted(rows.values(), key=lambda x: (x['charge_ref_e2_wu'], x['alg'])),
        'e2_binds': binds,
        'mixed_block': {'counts': mix_counts, 'charged_wu': charged, 'D_med': f(pm['D_med'], 5),
                        'r_per_check_med': f(pm['r_med'], 5), 'cap_ok': pm['D_med'] <= CAP_REL},
        'pareto_first_e2': [(x['alg'], x['charge_first_e2_wu']) for x in pf],
        'pareto_ref_e2': [(x['alg'], x['charge_ref_e2_wu']) for x in pr],
        'z3': {'per_shape': z, 'control_one_less': z_ctrl, 'control': list(tight),
               'version': get_version_string()},
        'checks_passed': len(checks) - len(fails), 'checks_total': len(checks), 'failures': fails,
        'verdict': verdict,
        'scope': 'One host, one pinned core, liboqs from compiled C, no interpreter in timed regions. Block shapes at E1 charges; k frozen from T2290, not re-measured under block shape. Falcon spread baseline cycles 1,024 keys (favours Falcon, conservative). SLH uses 4 keys (32 B pk). Price-only; enables nothing; 0 consensus bytes; v1.2 frozen. No Core acceptance test.',
        'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    if fails:
        print('FAIL: SIT-BIP-0002 R6.5-E2 | ' + ' ; '.join(fails[:12]))
        sys.exit(1)
    print('PASS: SIT-BIP-0002 R6.5-E2 | %s | %d candidates | E2 binds %s | worst re-filled block %s D=%.4f (cap %.5f) | mixed 12-alg block D=%.4f | ref<3907: %d first<3907: %d | z3 %s control %s | %.1fs' % (
        verdict, len(rows), binds, worst['alg'], max(worst['e2_block_D_spread'], worst['e2_block_D_dense']),
        float(CAP_REL), float(pm['D_med']), len(pr), len(pf), ','.join(sorted(set(z.values()))), z_ctrl,
        time.time() - T0))


if __name__ == '__main__':
    main()
