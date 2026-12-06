#!/usr/bin/env python3
'''SIT-BIP-0002 R6.5-Q5: native-harness density freeze for the Q4 Pareto candidates (closes RT-Q2D).

RT-Q2D (T2270) showed that Q2-Q4 timed verification through liboqs-python. A fixed per-call
wrapper cost c is added to both t_alg and t_FA, so (t_alg+c)/(t_FA+c) < t_alg/t_FA for every
algorithm slower than Falcon, and every ratio-derived charge is understated. On the RunPod core
c was 6.29% of native Falcon verify time against a 1.947% break threshold.

Rule text (adopts RT-Q2D fixes Q2D.1-Q2D.3 unchanged):
  Q5.1 Every density ratio comes from a compiled C harness calling OQS_SIG_verify directly:
       one pinned core, paired against Falcon-padded-512 in the same round, order alternated,
       batch reps calibrated to about 4 ms. No interpreter runs inside a timed region.
  Q5.2 tau is re-measured natively: per-item minimum of 9 single verifies over 64 items
       (8 keys x 8 signatures), and a grind test (128 signatures under one key; the 8 slowest of
       a first pass are re-timed in a fresh pass). tau = max(1, panel, grind).
  Q5.3 C_cpu = ceil(1471 * r_hi * tau), r_hi = highest native ratio over 7 rounds.
       C_first = max(sig+pk witness, C_cpu), C_ref = max(sig witness, C_cpu). Charges are frozen
       table constants; nodes never measure time.
  Q5.4 SQIsign re-entry: native t_SQI/t_FA <= 15625/1471 AND sig <= 195 B.
  Q5.5 Z3 checks jointly that no block mixing FA / ML-DSA-44 / SLH-DSA and every candidate at
       native adversarial work exceeds all-Falcon work, so no block exceeds R6.5.F's 1.179201x
       honest multiple and the 1.2x cap holds. A charge one WU lower must break it (control).
  Q5.6 Q5 enables nothing and adds 0 consensus bytes. The v1.2 table stays frozen. The
       S1/Q1-Q5 pricing series closes at turn 6 of 6; later changes come only from the
       cross-CPU bounty or a Red-Team receipt.
Exit 0 iff every check holds.
'''
import ctypes as ct, json, math, os, platform, statistics, subprocess, sys, tempfile, time, warnings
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
Q4_FIRST = {'MAYO-1': 1926, 'MAYO-2': 3171, 'MAYO-3': 3673}
Q4_REF = {'MAYO-2': 812, 'OV-Ip': 1051, 'OV-Is': 1076, 'MAYO-1': 1600, 'OV-Ip-pkc-skc': 1859,
          'OV-Ip-pkc': 1863, 'OV-Is-pkc-skc': 2069, 'OV-Is-pkc': 2075, 'QRUOV-1q127L3-aes': 2584,
          'MAYO-3': 3407}
FALCON_BLOCK_MULT = Fr(1179201, 1000000)
CAP = Fr(6, 5)
REENTRY = Fr(15625, 1471)
SQI_SIG_MAX = 195
N_KEYS, PER_KEY, GRIND, TOP, ROUNDS = 8, 8, 128, 8, 7
TARGET_NS = 4_000_000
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
    struct timespec w0, w1, c0, c1;
    clock_gettime(CLOCK_MONOTONIC, &w0);
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &c0);
    for (size_t r = 0; r < reps; r++)
        for (size_t i = 0; i < c->n; i++)
            if (!ver(c, i, c->msg + 32 * i, i / c->per)) return -1;
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &c1);
    clock_gettime(CLOCK_MONOTONIC, &w1);
    out[0] = ns_of(w0, w1);
    out[1] = ns_of(c0, c1);
    return 0;
}

int per_item_min(void *v, size_t reps, int64_t *out) {
    corpus *c = (corpus *)v;
    struct timespec a, b;
    for (size_t i = 0; i < c->n; i++) {
        int64_t best = INT64_MAX;
        for (size_t r = 0; r < reps; r++) {
            clock_gettime(CLOCK_MONOTONIC, &a);
            int ok = ver(c, i, c->msg + 32 * i, i / c->per);
            clock_gettime(CLOCK_MONOTONIC, &b);
            if (!ok) return -1;
            int64_t d = ns_of(a, b);
            if (d < best) best = d;
        }
        out[i] = best;
    }
    return 0;
}

int64_t timer_overhead(size_t n) {
    struct timespec a, b;
    int64_t best = INT64_MAX;
    for (size_t i = 0; i < n; i++) {
        clock_gettime(CLOCK_MONOTONIC, &a);
        clock_gettime(CLOCK_MONOTONIC, &b);
        int64_t d = ns_of(a, b);
        if (d < best) best = d;
    }
    return best;
}
'''


def check(name, cond):
    checks.append(name)
    if not cond:
        fails.append(name)
    return bool(cond)


def bail(msg):
    print(json.dumps({'failures': fails, 'checks_total': len(checks)}))
    print('FAIL: SIT-BIP-0002 R6.5-Q5 | ' + msg + ' | ' + ' ; '.join(fails[:12]))
    sys.exit(1)


def pin():
    try:
        cpus = sorted(os.sched_getaffinity(0))
        c = cpus[len(cpus) // 2]
        os.sched_setaffinity(0, {c})
        return c
    except Exception:
        return None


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


def sqisign_alg(en):
    out = []
    for m in en:
        if 'sqisign' in m.lower():
            sl, pl = details(m)
            out.append((sl, pl, m))
    out.sort()
    return out[0] if out else None


def build(tmp):
    src, so = Path(tmp) / 'q5.c', Path(tmp) / 'q5.so'
    src.write_text(NATIVE, encoding='utf-8')
    cmd = ['cc', '-std=gnu11', '-O2', '-fPIC', '-shared', str(src), '-I/usr/local/include',
           '-L/usr/local/lib', '-L/usr/local/lib64', '-Wl,-rpath,/usr/local/lib',
           '-Wl,-rpath,/usr/local/lib64', '-loqs', '-lcrypto', '-o', str(so)]
    subprocess.run(cmd, check=True, timeout=180)
    lib = ct.CDLL(str(so))
    P, S, I64 = ct.c_void_p, ct.c_size_t, ct.POINTER(ct.c_int64)
    lib.corpus_new.argtypes, lib.corpus_new.restype = [ct.c_char_p, S, S, ct.c_uint], P
    lib.corpus_free.argtypes, lib.corpus_free.restype = [P], None
    lib.controls.argtypes, lib.controls.restype = [P], ct.c_int
    lib.measure.argtypes, lib.measure.restype = [P, S, I64], ct.c_int
    lib.per_item_min.argtypes, lib.per_item_min.restype = [P, S, I64], ct.c_int
    lib.timer_overhead.argtypes, lib.timer_overhead.restype = [S], ct.c_int64
    return lib


class Corp:
    def __init__(self, lib, alg, nk, per, seed):
        self.lib, self.alg, self.n = lib, alg, nk * per
        self.h = lib.corpus_new(alg.encode(), nk, per, seed)
        self.flags = lib.controls(self.h) if self.h else 0

    def timed(self, reps):
        out = (ct.c_int64 * 2)()
        rc = self.lib.measure(self.h, reps, out)
        return Fr(max(1, int(out[0])), reps * self.n), rc == 0

    def items(self, reps):
        out = (ct.c_int64 * self.n)()
        rc = self.lib.per_item_min(self.h, reps, out)
        return [max(1, int(x)) for x in out] if rc == 0 else None

    def calib(self):
        t, _ = self.timed(1)
        return max(1, math.ceil(TARGET_NS / max(1.0, float(t) * self.n)))

    def free(self):
        if self.h:
            self.lib.corpus_free(self.h)
            self.h = None


def tau_of(xs):
    return Fr(max(xs) * len(xs), sum(xs))


def grind(lib, alg, seed):
    g = Corp(lib, alg, 1, GRIND, seed)
    if not g.h or g.flags != 15:
        g.free()
        return None
    first = g.items(5)
    fresh = g.items(11)
    g.free()
    if first is None or fresh is None:
        return None
    top = sorted(range(GRIND), key=lambda i: -first[i])[:TOP]
    mean = Fr(sum(fresh), GRIND)
    return {'first_pass_tau': tau_of(first),
            'persist_top8': Fr(sum(fresh[i] for i in top), TOP) / mean,
            'tau_grind': Fr(max(fresh[i] for i in top)) / mean}


def main():
    core = pin()
    en = set(oqs.get_enabled_sig_mechanisms())
    SLH, SQ = slh_alg(en), sqisign_alg(en)
    if not check('anchors_enabled', FA_ALG in en and ML_ALG in en and SLH is not None):
        bail('anchors missing')
    tmp = tempfile.mkdtemp(prefix='q5_')
    try:
        lib = build(tmp)
    except Exception as e:
        check('native_build', False)
        bail('native build failed: %s' % str(e)[:80])
    timer_ns = int(lib.timer_overhead(20000))
    anc = {FA_ALG: Corp(lib, FA_ALG, N_KEYS, PER_KEY, 11),
           ML_ALG: Corp(lib, ML_ALG, N_KEYS, PER_KEY, 12),
           SLH: Corp(lib, SLH, 2, 1, 13)}
    for a, c in anc.items():
        check('anchor_controls:' + a, bool(c.h) and c.flags == 15)
    if fails:
        bail('anchor corpus')

    rows, skipped, corp = {}, {}, {}
    for k, c in enumerate(CANDS):
        if c not in en:
            skipped[c] = 'not_enabled'
            continue
        sig_len, pk_len = details(c)
        cp = Corp(lib, c, N_KEYS, PER_KEY, 100 + k)
        if not check('cand_controls:' + c, bool(cp.h) and cp.flags == 15):
            skipped[c] = 'controls_flags_%d' % cp.flags
            cp.free()
            continue
        g = grind(lib, c, 200 + k)
        pi = cp.items(9)
        if not check('cand_timing_valid:' + c, g is not None and pi is not None):
            skipped[c] = 'timing_verify_failed'
            cp.free()
            continue
        tau_p = tau_of(pi)
        tau = max(Fr(1), tau_p, g['tau_grind'])
        rows[c] = {'alg': c, 'sig_B': sig_len, 'pk_B': pk_len,
                   'native_item_min_ns_median': int(statistics.median(pi)),
                   'tau_panel': f(tau_p), 'grind_first_pass_tau': f(g['first_pass_tau']),
                   'grind_persist_top8': f(g['persist_top8']), 'tau_grind': f(g['tau_grind']),
                   'tau': f(tau), '_tau': tau}
        corp[c] = cp
    n_en = len([c for c in CANDS if c in en])
    check('all_enabled_candidates_priced', len(rows) == n_en and n_en > 0)

    sqc = None
    if SQ:
        sqc = Corp(lib, SQ[2], 4, 1, 300)
        if not sqc.h or (sqc.flags & 7) != 7:
            skipped[SQ[2]] = 'sqisign_corpus_flags_%d' % sqc.flags
            sqc.free()
            sqc = None

    fa_pi = anc[FA_ALG].items(9)
    check('falcon_items_valid', fa_pi is not None)
    fa_item_med = int(statistics.median(fa_pi)) if fa_pi else 1
    check('timer_overhead_lt_1pct_falcon', timer_ns * 100 < fa_item_med)

    pool = dict(anc)
    pool.update(corp)
    reps = {a: c.calib() for a, c in pool.items()}
    order_a = [FA_ALG, ML_ALG, SLH]
    ml_fa, slh_fa, sq_fa = [], [], []
    ratios = {c: [] for c in rows}
    cl = list(rows)
    ok_all = True
    for rd in range(ROUNDS):
        k = rd % 3
        tt = {}
        for a in order_a[k:] + order_a[:k]:
            t, ok = anc[a].timed(reps[a])
            ok_all = ok_all and ok
            tt[a] = t
        ml_fa.append(tt[ML_ALG] / tt[FA_ALG])
        slh_fa.append(tt[SLH] / tt[FA_ALG])
        j = rd % len(cl) if cl else 0
        for c in cl[j:] + cl[:j]:
            if rd % 2 == 0:
                tf, o1 = anc[FA_ALG].timed(reps[FA_ALG])
                tc, o2 = corp[c].timed(reps[c])
            else:
                tc, o2 = corp[c].timed(reps[c])
                tf, o1 = anc[FA_ALG].timed(reps[FA_ALG])
            ok_all = ok_all and o1 and o2
            ratios[c].append(tc / tf)
        if sqc:
            if rd % 2 == 0:
                tf, o1 = anc[FA_ALG].timed(reps[FA_ALG])
                ts, o2 = sqc.timed(1)
            else:
                ts, o2 = sqc.timed(1)
                tf, o1 = anc[FA_ALG].timed(reps[FA_ALG])
            ok_all = ok_all and o1 and o2
            sq_fa.append(ts / tf)
    check('timed_all_valid', ok_all)
    r_ml, r_slh = max(ml_fa), max(slh_fa)
    check('premise_falcon_densest_native', FA_W * r_ml <= ML_W and FA_W * r_slh <= SLH_W)

    radv, cref = {}, {}
    for c, row in rows.items():
        r_hi = max(ratios[c])
        tau = row.pop('_tau')
        r_adv = r_hi * tau
        c5 = ceil_fr(FA_W * r_adv)
        sig, pk = row['sig_B'], row['pk_B']
        wf = cs(sig) + sig + cs(pk) + pk
        wr = cs(sig) + sig
        cf, cr = max(wf, c5), max(wr, c5)
        check('covers:' + c, FA_W * r_adv <= cr <= cf)
        check('cpu_minimal:' + c, (c5 - 1) < FA_W * r_adv)
        n_blk = BLOCK_WU // cr
        mult = FALCON_BLOCK_MULT * Fr(n_blk * FA_W) * r_adv / BLOCK_WU
        check('cap_holds:' + c, mult <= FALCON_BLOCK_MULT and mult <= CAP)
        radv[c], cref[c] = r_adv, cr
        row.update({'r_hi_native_vs_falcon': f(r_hi), 'r_med_native_vs_falcon': f(statistics.median(ratios[c])),
                    'r_adv_native': f(r_adv), 'witness_first_wu': wf, 'witness_ref_wu': wr,
                    'charge_cpu_q5_wu': c5, 'charge_first_q5_wu': cf, 'charge_ref_q5_wu': cr,
                    'cpu_binds_ref': c5 > wr, '_wr': wr,
                    'q4_first_wu': Q4_FIRST.get(c), 'q4_ref_wu': Q4_REF.get(c),
                    'uplift_ref_vs_q4': f(Fr(cr, Q4_REF[c])) if c in Q4_REF else None,
                    'candidate_only_block_honest_multiple': f(mult, 6),
                    'pareto_first_q5': cf < ML_W, 'pareto_ref_q5': cr < ML_W,
                    'first_per_block_q5': BLOCK_WU // cf, 'ref_per_block_q5': n_blk})

    sqi = None
    if sqc and sq_fa:
        r_sq = max(sq_fa)
        sl, pl, name = SQ
        wit = cs(sl) + sl + cs(pl) + pl
        ch = max(wit, ceil_fr(FA_W * r_sq))
        sqi = {'alg': name, 'sig_B': sl, 'pk_B': pl, 'r_hi_native': f(r_sq),
               'r_rounds_native': [f(x, 3) for x in sq_fa], 'charge_first_wu': ch,
               'per_block': BLOCK_WU // ch, 'reentry_bar': f(REENTRY),
               'reentry_passes': bool(r_sq <= REENTRY and sl <= SQI_SIG_MAX),
               'rt_q2d_native_reference_wu': 156615}
        check('sqisign_native_charge_covers', FA_W * r_sq <= ch)

    s = Solver()
    nF, nM, nS = Real('n_FA'), Real('n_ML'), Real('n_SLH')
    s.add(nF >= 0, nM >= 0, nS >= 0)
    w = [FA_W * nF, ML_W * nM, SLH_W * nS]
    cw = [FA_W * nF, rv(FA_W * r_ml) * nM, rv(FA_W * r_slh) * nS]
    for i, c in enumerate(rows):
        n = Real('n_%d' % i)
        s.add(n >= 0)
        w.append(cref[c] * n)
        cw.append(rv(FA_W * radv[c]) * n)
    s.add(Sum(w) <= BLOCK_WU, Sum(cw) > BLOCK_WU)
    z_joint = str(s.check())
    check('z3_joint_native_mix_le_all_falcon_unsat', z_joint == 'unsat')
    z_ctrl, ctrl_alg = 'n/a', None
    for c, row in rows.items():
        if row['cpu_binds_ref']:
            ctrl_alg = c
            n = Real('n_ctrl')
            s2 = Solver()
            s2.add(n >= 0, (cref[c] - 1) * n <= BLOCK_WU, rv(FA_W * radv[c]) * n > BLOCK_WU)
            z_ctrl = str(s2.check())
            check('z3_control_one_less_sat', z_ctrl == 'sat')
            break

    for c in list(pool.values()) + ([sqc] if sqc else []):
        c.free()
    for row in rows.values():
        row.pop('_wr', None)

    pf = sorted([r for r in rows.values() if r['pareto_first_q5']], key=lambda r: (r['charge_first_q5_wu'], r['alg']))
    pr = sorted([r for r in rows.values() if r['pareto_ref_q5']], key=lambda r: (r['charge_ref_q5_wu'], r['alg']))
    lost_first = sorted(c for c in Q4_FIRST if c in rows and not rows[c]['pareto_first_q5'])
    lost_ref = sorted(c for c in Q4_REF if c in rows and not rows[c]['pareto_ref_q5'])
    up = max(rows.values(), key=lambda r: r['uplift_ref_vs_q4'] or 0) if rows else None
    tmax = max(rows.values(), key=lambda r: r['tau']) if rows else None
    rules = [
        'Q5.1 Density ratios from a compiled C harness (OQS_SIG_verify, one pinned core, paired vs Falcon-padded-512, order alternated, ~4 ms batches); no interpreter in a timed region.',
        'Q5.2 tau = max(1, native panel max/mean over 64 items, native re-timed slowest-8-of-128 max/fresh mean).',
        'Q5.3 C_cpu = ceil(1471 * r_hi * tau); C_first = max(sig+pk witness, C_cpu); C_ref = max(sig witness, C_cpu); frozen constants, nodes never time.',
        'Q5.4 SQIsign re-entry: native t_SQI/t_FA <= 15625/1471 AND sig <= 195 B.',
        'Q5.5 Z3: FA/ML/SLH plus every candidate at native adversarial work <= all-Falcon work (<= 1.179201x honest); charge-1 control must break.',
        'Q5.6 Enables nothing; 0 consensus bytes; v1.2 frozen; S1/Q1-Q5 pricing series closed at 6 of 6.']
    verdict = 'SIT0002_Q5_NATIVE_DENSITY_FROZEN' if not fails else 'SIT0002_Q5_FAIL'
    report = {
        'spec': 'SIT-BIP-0002 R6.5-Q5 (closes RT-Q2D, T2270)', 'rules': rules,
        'pinned_cpu': core, 'machine': platform.machine(),
        'timer_overhead_ns': timer_ns, 'falcon_item_min_ns_median': fa_item_med,
        'ml_over_fa_native_max': f(r_ml), 'slh_over_fa_native_max': f(r_slh),
        'skipped': skipped,
        'table': sorted(rows.values(), key=lambda r: (r['charge_ref_q5_wu'], r['alg'])),
        'pareto_first_q5': [(r['alg'], r['charge_first_q5_wu'], r['tau']) for r in pf],
        'pareto_ref_q5': [(r['alg'], r['charge_ref_q5_wu'], r['tau']) for r in pr],
        'lost_vs_q4': {'first': lost_first, 'ref': lost_ref},
        'sqisign_native': sqi,
        'z3': {'joint_native_mix_le_all_falcon': z_joint, 'control_one_less': z_ctrl,
               'control_alg': ctrl_alg, 'version': get_version_string()},
        'checks_passed': len(checks) - len(fails), 'checks_total': len(checks), 'failures': fails,
        'verdict': verdict,
        'scope': 'One host, one pinned core, liboqs called from compiled C with no interpreter in any timed region. Grind covers signature choice under one key and key choice across 8 keys, not adaptive key search. Malleability results are inherited from Q4. Price-only: no security claim for any candidate. 0 consensus bytes; frozen v1.2 table unchanged. Cross-CPU ratios pending bounty. No Core acceptance test.',
        'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    if fails:
        print('FAIL: SIT-BIP-0002 R6.5-Q5 | ' + ' ; '.join(fails[:12]))
        sys.exit(1)
    bf, br = (pf[0] if pf else None), (pr[0] if pr else None)
    print('PASS: SIT-BIP-0002 R6.5-Q5 | %s | %d candidates native-priced | tau max %.4f (%s) | first-use <3907: %d%s | reuse <3907: %d%s | lost vs Q4 first %s ref %s | max uplift vs Q4 %.3fx (%s) | ML/FA %.3f SLH/FA %.3f | SQI %s | timer %d ns vs FA %d ns | z3 joint %s control %s' % (
        verdict, len(rows), tmax['tau'] if tmax else 0, tmax['alg'] if tmax else '-',
        len(pf), (' (best %s %d WU)' % (bf['alg'], bf['charge_first_q5_wu'])) if bf else '',
        len(pr), (' (best %s %d WU)' % (br['alg'], br['charge_ref_q5_wu'])) if br else '',
        lost_first, lost_ref, (up['uplift_ref_vs_q4'] or 0) if up else 0, up['alg'] if up else '-',
        float(r_ml), float(r_slh),
        ('r=%.2f -> %d WU, re-entry %s' % (sqi['r_hi_native'], sqi['charge_first_wu'], sqi['reentry_passes'])) if sqi else 'n/a',
        timer_ns, fa_item_med, z_joint, z_ctrl))


if __name__ == '__main__':
    main()
