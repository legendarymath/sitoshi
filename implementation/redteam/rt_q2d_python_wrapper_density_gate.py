#!/usr/bin/env python3
'''RT-Q2D: does SIT-BIP-0002 R6.5-Q2 measure verify density through the Python wrapper?

Q2 (T2261) prices a check as C = max(witness, ceil(1471 * t_alg / t_FA)) and sets the
SQIsign re-entry bar at t_SQI/t_FA <= 15625/1471 = 10.622. Both times come from
liboqs-python calls timed with perf_counter_ns around a Python loop. A fixed per-call
wrapper cost c is added to both sides, so (t_S + c)/(t_F + c) < t_S/t_F whenever
t_S > t_F. The ratio, and therefore the charge, is understated.

Why it matters: the frozen v1.2 table already lets an all-Falcon block run at
1.179201x honest work (R6.5.F). The 1.2x cap leaves 1.2/1.179201 = 1.01764x headroom.
A scheme that passes Q2's Python gate exactly at r = 10.622 runs natively at
1 + c*(r-1)/(r*t_F_native) times Falcon density, so it breaks the cap once
c / t_F_native > 0.017638 * r/(r-1) = 1.947%.

This gate times the same algorithms both ways on one pinned core: through
liboqs-python exactly as Q2 does, and through a C harness that calls OQS_SIG_verify
with no interpreter in the loop. It reports the wrapper overhead, whether a check
admitted at Q2's boundary exceeds 1.2x natively, the SQIsign charge recomputed from
native ratios, and whether Q2's charge admits a block denser than Falcon natively.
Z3 checks (i) the wrapper never overstates the ratio, (ii) the 1.947% threshold is exact,
and (iii) native-ratio pricing keeps every mixed block at or below Falcon density.

Proposed fix (RT-Q2D):
  Q2D.1 Density ratios come from a native harness (no interpreter, same core, paired,
        order-rotated), never from a scripting-language wrapper.
  Q2D.2 The resulting charge is a frozen table constant; nodes never time anything.
  Q2D.3 Re-entry is t_alg/t_FA <= 15625/1471 in native units.
Exit 0 iff all controls and Z3 lemmas hold. The verdict reports BREAK or NO_BREAK.
'''
import ctypes as ct, hashlib, json, os, platform, statistics, subprocess, sys, tempfile, time, warnings
warnings.filterwarnings('ignore')
from fractions import Fraction as Fr
from pathlib import Path
import oqs
from z3 import Real, Reals, Ints, RealVal, Solver, Not, get_version_string

BLOCK_WU = 4_000_000
FROZEN = {'ML': 3907, 'FA': 1471, 'SLH': 28105}
FALCON_BLOCK_MULT = Fr(1179201, 1000000)
CAP = Fr(6, 5)
HEADROOM = CAP / FALCON_BLOCK_MULT
RSTAR = Fr(BLOCK_WU // 256, 1471)
Q2_T2261 = {'charge_wu': 147422, 'per_block': 27, 'r_hi': 100.219}
ML_ALG, FA_ALG = 'ML-DSA-44', 'Falcon-padded-512'
N_FAST, N_SQI, N_SLH = 32, 16, 4
ROUNDS = 9
REPS_PY_FAST, REPS_NAT_FAST = 8, 16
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
    size_t n, pkl, sgl;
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

void *corpus_new(const char *alg, size_t n, unsigned seed) {
    corpus *c = (corpus *)calloc(1, sizeof *c);
    if (!c) return NULL;
    c->s = OQS_SIG_new(alg);
    if (!c->s) { free(c); return NULL; }
    c->n = n;
    c->pkl = c->s->length_public_key;
    c->sgl = c->s->length_signature;
    c->pk = (uint8_t *)malloc(n * c->pkl);
    c->sig = (uint8_t *)malloc(n * c->sgl);
    c->msg = (uint8_t *)malloc(n * 32);
    c->slen = (size_t *)malloc(n * sizeof(size_t));
    uint8_t *sk = (uint8_t *)malloc(c->s->length_secret_key);
    if (!c->pk || !c->sig || !c->msg || !c->slen || !sk) { free(sk); corpus_free(c); return NULL; }
    for (size_t i = 0; i < n; i++) {
        fill(c->msg + 32 * i, 32, ((uint64_t)seed << 32) ^ (uint64_t)i);
        if (OQS_SIG_keypair(c->s, c->pk + i * c->pkl, sk) != OQS_SUCCESS ||
            OQS_SIG_sign(c->s, c->sig + i * c->sgl, &c->slen[i], c->msg + 32 * i, 32, sk) != OQS_SUCCESS) {
            free(sk); corpus_free(c); return NULL;
        }
    }
    OQS_MEM_secure_free(sk, c->s->length_secret_key);
    return c;
}

static int ver(corpus *c, size_t i, const uint8_t *m, size_t k) {
    return OQS_SIG_verify(c->s, m, 32, c->sig + i * c->sgl, c->slen[i], c->pk + k * c->pkl) == OQS_SUCCESS;
}

int controls(void *v) {
    corpus *c = (corpus *)v;
    uint8_t m[32];
    for (size_t i = 0; i < c->n; i++) {
        if (!ver(c, i, c->msg + 32 * i, i)) return 0;
        memcpy(m, c->msg + 32 * i, 32);
        m[0] ^= 1;
        if (ver(c, i, m, i)) return 0;
        if (c->n > 1 && ver(c, i, c->msg + 32 * i, (i + 1) % c->n)) return 0;
    }
    return 1;
}

int measure(void *v, size_t reps, int64_t *out) {
    corpus *c = (corpus *)v;
    struct timespec w0, w1, c0, c1;
    clock_gettime(CLOCK_MONOTONIC, &w0);
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &c0);
    for (size_t r = 0; r < reps; r++)
        for (size_t i = 0; i < c->n; i++)
            if (!ver(c, i, c->msg + 32 * i, i)) return -1;
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &c1);
    clock_gettime(CLOCK_MONOTONIC, &w1);
    out[0] = ns_of(w0, w1);
    out[1] = ns_of(c0, c1);
    return 0;
}
'''


def check(name, cond):
    checks.append(name)
    if not cond:
        fails.append(name)
    return bool(cond)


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


def q(x):
    x = Fr(x)
    return RealVal('%d/%d' % (x.numerator, x.denominator))


def sqisign_alg():
    out = []
    for m in oqs.get_enabled_sig_mechanisms():
        if 'sqisign' in m.lower():
            with oqs.Signature(m) as s:
                d = s.details
            out.append((int(d['length_signature']), int(d['length_public_key']), m))
    out.sort()
    return out[0] if out else None


def slh_alg():
    en = set(oqs.get_enabled_sig_mechanisms())
    for c in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple'):
        if c in en:
            return c
    return None


def build(tmp):
    src, so = Path(tmp) / 'rt_q2d.c', Path(tmp) / 'rt_q2d.so'
    src.write_text(NATIVE, encoding='utf-8')
    cmd = ['cc', '-std=gnu11', '-O2', '-fPIC', '-shared', str(src), '-I/usr/local/include',
           '-L/usr/local/lib', '-L/usr/local/lib64', '-Wl,-rpath,/usr/local/lib',
           '-Wl,-rpath,/usr/local/lib64', '-loqs', '-lcrypto', '-o', str(so)]
    subprocess.run(cmd, check=True, timeout=180)
    lib = ct.CDLL(str(so))
    P, S = ct.c_void_p, ct.c_size_t
    lib.corpus_new.argtypes, lib.corpus_new.restype = [ct.c_char_p, S, ct.c_uint], P
    lib.corpus_free.argtypes, lib.corpus_free.restype = [P], None
    lib.controls.argtypes, lib.controls.restype = [P], ct.c_int
    lib.measure.argtypes, lib.measure.restype = [P, S, ct.POINTER(ct.c_int64)], ct.c_int
    return lib


def py_fixture(alg, n, tag):
    items = []
    for i in range(n):
        msg = hashlib.sha256(('RT-Q2D|%s|%s|%d' % (alg, tag, i)).encode()).digest()
        with oqs.Signature(alg) as s:
            pk = s.generate_keypair()
            sig = s.sign(msg)
        items.append((msg, bytes(sig), bytes(pk)))
    return items


def py_timed(v, items, reps):
    # identical to Q2's timed(): Python loop, perf_counter_ns, liboqs-python verify
    ok = True
    t0 = time.perf_counter_ns()
    for _ in range(reps):
        for m, s, p in items:
            ok = bool(v.verify(m, s, p)) and ok
    dt = time.perf_counter_ns() - t0
    return Fr(dt, reps * len(items)), ok


def nat_timed(lib, c, n, reps):
    out = (ct.c_int64 * 2)()
    rc = lib.measure(c, reps, out)
    return Fr(int(out[0]), reps * n), Fr(int(out[1]), reps * n), rc == 0


def z3_lemmas(r_nat_hi, C_nat, C_py, tf_nat):
    res = {}
    ts, tf, c = Reals('ts tf c')
    s = Solver()
    s.add(tf > 0, ts > tf, c > 0, (ts + c) * tf >= ts * (tf + c))
    res['wrapper_understates_ratio'] = str(s.check())
    c2 = Real('c2')
    r, h, t = q(RSTAR), q(HEADROOM), q(tf_nat)
    s = Solver()
    s.add(c2 >= 0, Not((r * (t + c2) - c2 > h * r * t) == (c2 * (r - 1) > (h - 1) * r * t)))
    res['threshold_exact'] = str(s.check())
    p, qq = r_nat_hi.numerator, r_nat_hi.denominator
    nF, nS = Ints('nF nS')
    s = Solver()
    s.add(nF >= 0, nS >= 0, 1471 * nF + C_nat * nS <= BLOCK_WU, 1471 * (nF * qq + nS * p) > BLOCK_WU * qq)
    res['native_pricing_mixed_block_le_falcon'] = str(s.check())
    s = Solver()
    s.add(nF >= 0, nS >= 0, 1471 * nF + C_py * nS <= BLOCK_WU, 1471 * (nF * qq + nS * p) > BLOCK_WU * qq)
    res['q2_charge_block_exceeds_falcon_native'] = str(s.check())
    return res


def bail(msg):
    print(json.dumps({'failures': fails, 'checks_total': len(checks)}))
    print('FAIL: RT-Q2D | ' + msg + ' | ' + ' ; '.join(fails))
    sys.exit(1)


def main():
    core = pin()
    sq = sqisign_alg()
    if not check('sqisign_enabled', sq is not None):
        bail('no SQIsign mechanism')
    sig_len, pk_len, SQI = sq
    SLH = slh_alg()
    algs = [FA_ALG, SQI, ML_ALG]
    sizes = {FA_ALG: N_FAST, SQI: N_SQI, ML_ALG: N_FAST}
    if SLH:
        sizes[SLH] = N_SLH
    tmp = tempfile.mkdtemp(prefix='rt_q2d_')
    try:
        lib = build(tmp)
    except Exception as e:
        check('native_build', False)
        bail('native build failed: %s' % e)
    corp = {}
    for k, a in enumerate(sizes):
        c = lib.corpus_new(a.encode(), sizes[a], 7000 + k)
        check('native_corpus:' + a, bool(c))
        if c:
            check('native_controls:' + a, lib.controls(c) == 1)
        corp[a] = c
    if fails:
        bail('native corpus/controls')
    fx = {a: py_fixture(a, sizes[a], 'k%d' % k) for k, a in enumerate(algs)}
    ver = {a: oqs.Signature(a) for a in algs}
    for a in algs:
        _, ok = py_timed(ver[a], fx[a], 1)
        check('py_valid:' + a, ok)
        wrong = sum(bool(ver[a].verify(hashlib.sha256(m).digest(), s, p)) for m, s, p in fx[a])
        check('py_wrong_digest_rejected:' + a, wrong == 0)
    for a in algs:
        nat_timed(lib, corp[a], sizes[a], 1)
        py_timed(ver[a], fx[a], 1)

    nat = {a: [] for a in sizes}
    natc = {a: [] for a in sizes}
    py = {a: [] for a in algs}
    ok_all = True
    for rd in range(ROUNDS):
        order = algs[rd % 3:] + algs[:rd % 3]
        for a in order:
            rn = 1 if a == SQI else REPS_NAT_FAST
            rp = 1 if a == SQI else REPS_PY_FAST
            if rd % 2 == 0:
                w, cpu, ok1 = nat_timed(lib, corp[a], sizes[a], rn)
                t, ok2 = py_timed(ver[a], fx[a], rp)
            else:
                t, ok2 = py_timed(ver[a], fx[a], rp)
                w, cpu, ok1 = nat_timed(lib, corp[a], sizes[a], rn)
            ok_all = ok_all and ok1 and ok2
            nat[a].append(w)
            natc[a].append(cpu)
            py[a].append(t)
        if SLH:
            w, cpu, ok1 = nat_timed(lib, corp[SLH], sizes[SLH], 1)
            ok_all = ok_all and ok1
            nat[SLH].append(w)
            natc[SLH].append(cpu)
    check('timed_all_valid', ok_all)
    for c in corp.values():
        lib.corpus_free(c)

    med = statistics.median
    r_py = [py[SQI][i] / py[FA_ALG][i] for i in range(ROUNDS)]
    r_nat = [nat[SQI][i] / nat[FA_ALG][i] for i in range(ROUNDS)]
    r_py_hi, r_nat_hi = max(r_py), max(r_nat)
    wit = cs(sig_len) + sig_len + cs(pk_len) + pk_len
    C_py = max(wit, ceil_fr(1471 * r_py_hi))
    C_nat = max(wit, ceil_fr(1471 * r_nat_hi))
    n_py, n_nat = BLOCK_WU // C_py, BLOCK_WU // C_nat
    q2_block_vs_falcon = Fr(n_py * 1471) * r_nat_hi / BLOCK_WU
    q2_block_mult = FALCON_BLOCK_MULT * q2_block_vs_falcon

    oh = {a: [py[a][i] - nat[a][i] for i in range(ROUNDS)] for a in algs}
    c_F = med(oh[FA_ALG])
    tF_nat, tF_py = med(nat[FA_ALG]), med(py[FA_ALG])
    c_eff = max(c_F, Fr(0))
    c_ratio = c_eff / tF_nat
    c_threshold = (HEADROOM - 1) * RSTAR / (RSTAR - 1)
    inflation = 1 + c_eff * (RSTAR - 1) / (RSTAR * tF_nat)
    reentry_mult = FALCON_BLOCK_MULT * inflation
    reentry_break = reentry_mult > CAP
    understated_rounds = sum(1 for i in range(ROUNDS) if r_py[i] < r_nat[i])

    keymap = {FA_ALG: 'FA', ML_ALG: 'ML'}
    if SLH:
        keymap[SLH] = 'SLH'
    dens_nat = {k: float(med(nat[a])) / FROZEN[k] for a, k in keymap.items()}
    dens_py = {k: float(med(py[a])) / FROZEN[k] for a, k in keymap.items() if a in py}
    premise_native = all(dens_nat['FA'] >= v for k, v in dens_nat.items() if k != 'FA')

    z = z3_lemmas(r_nat_hi, C_nat, C_py, tF_nat)
    check('z3_wrapper_understates_ratio_unsat', z['wrapper_understates_ratio'] == 'unsat')
    check('z3_threshold_exact_unsat', z['threshold_exact'] == 'unsat')
    check('z3_native_pricing_le_falcon_unsat', z['native_pricing_mixed_block_le_falcon'] == 'unsat')
    check('py_native_charge_density_holds', n_nat * r_nat_hi * 1471 <= BLOCK_WU)

    breaks = []
    if reentry_break:
        breaks.append('Q2.3: a check admitted at the Python boundary 15625/1471 runs at %.4fx honest natively (> 1.2x)' % float(reentry_mult))
    if q2_block_mult > CAP:
        breaks.append('Q2.1: Q2-priced SQIsign block runs at %.4fx honest natively (> 1.2x)' % float(q2_block_mult))
    if not premise_native:
        breaks.append('Q2.2: Falcon is not the densest frozen check under native timing')
    verdict = 'RT_Q2D_BREAK_PY_WRAPPER_UNDERSTATES_DENSITY' if breaks else 'RT_Q2D_NO_BREAK_THIS_HOST'
    if fails:
        verdict = 'RT_Q2D_FAIL'

    report = {
        'gate': 'RT-Q2D (attacks SIT-BIP-0002 R6.5-Q2, T2261)', 'pinned_cpu': core,
        'machine': platform.machine(), 'oqs_python': getattr(oqs, '__version__', None),
        'sqisign_alg': SQI, 'sig_B': sig_len, 'pk_B': pk_len, 'witness_wu': wit, 'slh_alg': SLH,
        'rounds': ROUNDS, 'sizes': sizes,
        'median_ns_python': {a: round(float(med(py[a])), 1) for a in py},
        'median_ns_native_wall': {a: round(float(med(nat[a])), 1) for a in nat},
        'median_ns_native_cpu': {a: round(float(med(natc[a])), 1) for a in natc},
        'wrapper_overhead_ns_median': {a: round(float(med(oh[a])), 1) for a in oh},
        'overhead_over_native_falcon': round(float(c_ratio), 5),
        'break_threshold_overhead_over_native_falcon': round(float(c_threshold), 5),
        'headroom_over_falcon_block': round(float(HEADROOM), 6),
        'reentry_boundary': {'ratio_python': round(float(RSTAR), 4),
                             'native_inflation': round(float(inflation), 5),
                             'honest_multiple_native': round(float(reentry_mult), 5),
                             'breaks_cap': reentry_break,
                             'native_verify_max_ns_this_host': round(float(RSTAR * tF_nat), 1)},
        'sqi_over_fa': {'python_rounds': [round(float(x), 3) for x in r_py],
                        'native_rounds': [round(float(x), 3) for x in r_nat],
                        'python_hi': round(float(r_py_hi), 4), 'native_hi': round(float(r_nat_hi), 4),
                        'rounds_python_below_native': understated_rounds},
        'charge': {'q2_method_wu': C_py, 'q2_method_per_block': n_py,
                   'native_wu': C_nat, 'native_per_block': n_nat,
                   'q2_block_vs_falcon_native': round(float(q2_block_vs_falcon), 5),
                   'q2_block_honest_multiple_native': round(float(q2_block_mult), 5),
                   't2261_reference': Q2_T2261},
        'density_ns_per_wu_native': {k: round(v, 3) for k, v in dens_nat.items()},
        'density_ns_per_wu_python': {k: round(v, 3) for k, v in dens_py.items()},
        'premise_falcon_densest_native': premise_native,
        'z3': z, 'z3_version': get_version_string(),
        'breaks': breaks,
        'fix_rules': [
            'Q2D.1 Density ratios come from a native harness (OQS_SIG_verify in C, same pinned core, paired, order-rotated); no interpreter in the timed loop.',
            'Q2D.2 Charges derived this way are frozen table constants; consensus never measures time.',
            'Q2D.3 SQIsign re-entry: native t_SQI/t_FA <= 15625/1471 AND sig <= 195 B.'],
        'checks_passed': len(checks) - len(fails), 'checks_total': len(checks), 'failures': fails,
        'verdict': verdict,
        'scope': 'One host, one pinned core, liboqs via liboqs-python and via a C shared object from the same library. The 1.179201x all-Falcon multiple is taken from R6.5.F and assumed native. Wall time is used for pairing, and native thread-CPU time is reported alongside. Relay and consensus bytes unchanged; this attacks the pricing method only.',
        'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(report, indent=1, default=str))
    if fails:
        print('FAIL: RT-Q2D | ' + ' ; '.join(fails))
        sys.exit(1)
    print('PASS: RT-Q2D | %s | FA native %.0f ns, wrapper +%.0f ns (%.2f%% vs %.3f%% threshold) | re-entry boundary %.4fx honest (cap 1.2) | SQI/FA py %.3f native %.3f | Q2 charge %d WU (%d/block) vs native %d WU (%d/block), Q2 block %.4fx honest | z3 %s/%s/%s' % (
        verdict, float(tF_nat), float(c_F), 100 * float(c_ratio), 100 * float(c_threshold),
        float(reentry_mult), float(r_py_hi), float(r_nat_hi), C_py, n_py, C_nat, n_nat, float(q2_block_mult),
        z['wrapper_understates_ratio'], z['threshold_exact'], z['native_pricing_mixed_block_le_falcon']))


if __name__ == '__main__':
    main()
