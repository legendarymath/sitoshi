#!/usr/bin/env python3
'''SIT-BIP-0414 R4 (Architect): floor-priced charge, deficit-order unrank, frozen profile.

RT-WRF4 (Turn 2235) showed R3's 4,864 WU charge is below the measured cost on a CPU
without SHA-NI (hash-only floor 5,254 WU, with unrank 6,095 WU). R4 adopts Red-Team's
repaired rule unchanged and freezes 0414 for v1.4:

  R4.1 rank r = top 240 bits of SHA256(tag||tag||K||sighash), K = committed leaf key.
  R4.2 r is unranked in deficit-ascending order, so the decode takes exactly D+L
       compare/subtract steps (D = chain steps the verifier hashes).
  R4.3 charge = max(witness_WU, ceil(PC*compressions + PO*(D+L))). PC and PO are the
       maxima over the default and no-SHA-NI OpenSSL paths, priced against NATIVE liboqs
       ML-DSA-44 verify (no Python call overhead in the denominator), rounded up to 1/1000.
  R4.4 (w, L, D) is the cheapest profile under R4.3 across w = 4..256, iterated until the
       pinned profile's own unrank timing is part of PO. The constants are then frozen.
  R4.5 The count table is derived at node start-up from (L, D, cap). It is not shipped as a
       consensus blob. The gate cross-checks native and Python tables entry by entry.
  R4.6 (kept from R3) A 0414 leaf ships only beside a stateless SLH-DSA/ML-DSA sibling leaf.
       A restored wallet must not sign the 0414 leaf.
  R4.7 Timebox: this is the last 0414 parameter revision for v1.4.
'''
import ctypes as ct
import functools
import hashlib
import json
import math
import os
import random
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from z3 import Int, Solver, Sum, And, Or, unsat, sat

T0 = time.time()
BITS = 240
ML_WU, FA_WU, SLH_WU = 3907, 1471, 28105
SLH_SIG_B = 7856
BLOCK_WU = 4000000
R3_DECL = 4864
RTWRF4 = {'PC': 25.016, 'PO': 2.599, 'opt_w': 16, 'opt_L': 155, 'opt_T': 2226, 'opt_wu': 5139}
WCFG = [4, 8, 16, 32, 64, 256]
SEED_B = 16
TAG = hashlib.sha256(b'SIT-BIP-0414/R4/rank').digest()
CHECKS = {}
FAIL = []


def gate(name, ok, detail=''):
    CHECKS[name] = bool(ok)
    if not ok:
        FAIL.append('%s: %s' % (name, str(detail)[:300]))


def comps(n):
    return (n + 9 + 63) // 64


def cs_len(n):
    return 1 if n < 253 else (3 if n <= 0xffff else 5)


def up3(x):
    return math.ceil(x * 1000) / 1000


# ---------------- counting ----------------
def closed(j, s, cap):
    if j == 0:
        return 1 if s == 0 else 0
    if s < 0 or s > j * cap:
        return 0
    tot = 0
    for k in range(0, min(j, s // (cap + 1)) + 1):
        tot += (-1) ** k * math.comb(j, k) * math.comb(s - (cap + 1) * k + j - 1, j - 1)
    return tot


@functools.lru_cache(maxsize=None)
def dmin(L, cap):
    thr = 1 << BITS
    mid = (L * cap) // 2
    if closed(L, mid, cap) < thr:
        return None
    lo, hi = 0, mid
    while hi - lo > 1:
        m = (lo + hi) // 2
        if closed(L, m, cap) >= thr:
            hi = m
        else:
            lo = m
    return hi


def def_table(L, cap, D):
    F = [[1] + [0] * D]
    for _ in range(L):
        prev = F[-1]
        out = [0] * (D + 1)
        s = 0
        for t in range(D + 1):
            s += prev[t]
            k = t - cap - 1
            if k >= 0:
                s -= prev[k]
            out[t] = s
        F.append(out)
    return F


def unrank_def(r, L, D, cap, F):
    out, rem, ops = [], D, 0
    for j in range(L):
        row = F[L - j - 1]
        for e in range(0, min(cap, rem) + 1):
            c = row[rem - e]
            ops += 1
            if r < c:
                out.append(cap - e)
                rem -= e
                break
            r -= c
        else:
            raise ValueError('rank out of range')
    if rem or r:
        raise ValueError('residual')
    return out, ops


def rank_def(digits, L, D, cap, F):
    rem, r = D, 0
    for j, d in enumerate(digits):
        e = cap - d
        row = F[L - j - 1]
        for ee in range(0, e):
            r += row[rem - ee]
        rem -= e
    return r


def model(w, L, D):
    wire = SEED_B + 32 * L
    return {'w': w, 'L': L, 'T': L * (w - 1) - D, 'D': D, 'wire_B': wire, 'witness_wu': wire + cs_len(wire),
            'compressions': D + comps(SEED_B + 32 * L) + comps(64 + 32 + 32), 'unrank_ops': D + L,
            'table_B': (L + 1) * (D + 1) * 40}


def charge(m, PC, PO):
    return max(m['witness_wu'], math.ceil(PC * m['compressions'] + PO * m['unrank_ops']))


# ---------------- native code ----------------
UNRANK_C = r'''
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#define LIMBS 5
typedef struct { uint64_t v[LIMBS]; } Num;
static int GL = 0, GD = 0, GCAP = 0;
static Num *TB = 0;
static Num add(Num a, Num b) {
    uint64_t c = 0;
    for (int i = 0; i < LIMBS; ++i) { uint64_t s = a.v[i] + b.v[i]; uint64_t v = s + c; c = (s < a.v[i]) || (v < s); a.v[i] = v; }
    return a;
}
static Num sub(Num a, Num b) {
    uint64_t br = 0;
    for (int i = 0; i < LIMBS; ++i) { uint64_t x = a.v[i], y = b.v[i]; a.v[i] = x - y - br; br = (x < y) || ((x == y) && br); }
    return a;
}
static int cmp(Num a, Num b) {
    for (int i = LIMBS - 1; i >= 0; --i) if (a.v[i] != b.v[i]) return a.v[i] < b.v[i] ? -1 : 1;
    return 0;
}
static Num load(const unsigned char *in) {
    Num r; memset(&r, 0, sizeof r);
    for (int i = 0; i < 8 * LIMBS; ++i) r.v[i / 8] |= ((uint64_t)in[i]) << (8 * (i % 8));
    return r;
}
int setup(int L, int D, int cap) {
    free(TB);
    TB = (Num *)calloc((size_t)(L + 1) * (size_t)(D + 1), sizeof(Num));
    if (!TB) return 0;
    GL = L; GD = D; GCAP = cap;
    TB[0].v[0] = 1;
    for (int n = 1; n <= L; ++n)
        for (int s = 0; s <= D; ++s) {
            Num acc; memset(&acc, 0, sizeof acc);
            int em = s < cap ? s : cap;
            for (int e = 0; e <= em; ++e) acc = add(acc, TB[(size_t)(n - 1) * (D + 1) + (s - e)]);
            TB[(size_t)n * (D + 1) + s] = acc;
        }
    return 1;
}
uint64_t entry(int n, int s, int limb) { return TB[(size_t)n * (GD + 1) + s].v[limb]; }
int decode(const unsigned char *ranks, size_t count, unsigned char *out, unsigned *ops_out) {
    Num top = TB[(size_t)GL * (GD + 1) + GD];
    for (size_t i = 0; i < count; ++i) {
        Num r = load(ranks + i * 8 * LIMBS);
        if (cmp(r, top) >= 0) return 0;
        int rem = GD; unsigned ops = 0;
        for (int j = 0; j < GL; ++j) {
            const Num *row = TB + (size_t)(GL - j - 1) * (GD + 1);
            int em = rem < GCAP ? rem : GCAP, got = -1;
            for (int e = 0; e <= em; ++e) {
                Num w = row[rem - e]; ++ops;
                if (cmp(r, w) < 0) { got = e; break; }
                r = sub(r, w);
            }
            if (got < 0) return 0;
            out[i * GL + j] = (unsigned char)(GCAP - got);
            rem -= got;
        }
        if (rem != 0) return 0;
        for (int k = 0; k < LIMBS; ++k) if (r.v[k]) return 0;
        ops_out[i] = ops;
    }
    return 1;
}
'''

BENCH_C = r'''
#define _POSIX_C_SOURCE 199309L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <openssl/evp.h>
#include <openssl/crypto.h>
#ifndef NO_OQS
#include <oqs/oqs.h>
#endif
static long long tns(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (long long)t.tv_sec * 1000000000LL + t.tv_nsec; }
static int cmpll(const void *a, const void *b) { long long x = *(const long long *)a, y = *(const long long *)b; return (x > y) - (x < y); }
static void hexs(const unsigned char *m, char *h) { for (int i = 0; i < 32; ++i) sprintf(h + 2 * i, "%02x", m[i]); h[64] = 0; }
int main(void) {
    size_t n = (size_t)1 << 20;
    unsigned char *buf = malloc(n);
    for (size_t i = 0; i < n; ++i) buf[i] = (unsigned char)((i * 131 + 7) & 0xff);
    unsigned char md[32]; unsigned int mdl = 0; long long best = -1;
    for (int r = 0; r < 25; ++r) {
        long long t = tns();
        if (!EVP_Digest(buf, n, md, &mdl, EVP_sha256(), NULL)) return 2;
        long long e = tns() - t;
        if (best < 0 || e < best) best = e;
    }
    char hx[65], ah[65]; unsigned char a[32];
    hexs(md, hx);
    EVP_Digest("abc", 3, a, &mdl, EVP_sha256(), NULL); hexs(a, ah);
    double blocks = (double)((n + 9 + 63) / 64);
    printf("{\"openssl\":\"%s\",\"digest\":\"%s\",\"abc\":\"%s\",\"comp_ns_min\":%.4f", OpenSSL_version(OPENSSL_VERSION), hx, ah, (double)best / blocks);
#ifndef NO_OQS
    OQS_SIG *s = OQS_SIG_new(OQS_SIG_alg_ml_dsa_44);
    if (!s) { printf(",\"ml_error\":\"OQS_SIG_new\"}\n"); return 0; }
    unsigned char *pk = malloc(s->length_public_key), *sk = malloc(s->length_secret_key), *sg = malloc(s->length_signature);
    int K = 4, R = 100, B = 20, ok = 1; size_t sl = 0;
    long long *v = malloc(sizeof(long long) * K * R);
    for (int k = 0; k < K; ++k) {
        unsigned char m[32]; memset(m, k + 1, 32);
        if (OQS_SIG_keypair(s, pk, sk) != OQS_SUCCESS) ok = 0;
        if (OQS_SIG_sign(s, sg, &sl, m, 32, sk) != OQS_SUCCESS) ok = 0;
        if (OQS_SIG_verify(s, m, 32, sg, sl, pk) != OQS_SUCCESS) ok = 0;
        m[0] ^= 1; if (OQS_SIG_verify(s, m, 32, sg, sl, pk) == OQS_SUCCESS) ok = 0; m[0] ^= 1;
        for (int r = 0; r < R; ++r) {
            long long t = tns();
            for (int b = 0; b < B; ++b) if (OQS_SIG_verify(s, m, 32, sg, sl, pk) != OQS_SUCCESS) ok = 0;
            v[k * R + r] = tns() - t;
        }
    }
    qsort(v, K * R, sizeof(long long), cmpll);
    printf(",\"ml_ok\":%s,\"ml_ns_median\":%.2f,\"ml_sig_B\":%zu,\"ml_source\":\"native_liboqs\"", ok ? "true" : "false", (double)v[K * R / 2] / B, sl);
    OQS_SIG_free(s);
#endif
    printf("}\n");
    return 0;
}
'''

PY_ML_CHILD = '''
import json, statistics, time, warnings
warnings.filterwarnings('ignore')
import oqs
vs = []; ok = True
for k in range(4):
    sg = oqs.Signature('ML-DSA-44'); pk = sg.generate_keypair(); m = b'r4 %d' % k; s = sg.sign(m)
    ok = ok and sg.verify(m, s, pk) and not sg.verify(m + b'x', s, pk)
    for _ in range(400):
        t = time.perf_counter_ns(); sg.verify(m, s, pk); vs.append(time.perf_counter_ns() - t)
print(json.dumps({'ml_ok': bool(ok), 'ml_ns_median': statistics.median(vs), 'ml_source': 'python_oqs'}))
'''

try:
    PIN = sorted(os.sched_getaffinity(0))[-1]
    os.sched_setaffinity(0, {PIN})
except Exception:
    PIN = 0


def cpu_flags():
    try:
        with open('/proc/cpuinfo') as fh:
            for line in fh:
                if line.startswith('flags'):
                    return set(line.split(':', 1)[1].split())
    except Exception:
        pass
    return set()


FLAGS = cpu_flags()
HAS_SHANI = 'sha_ni' in FLAGS
MODES = [('default', None), ('no_shani', '~0x0:~0x20000000'), ('no_shani_no_avx', '~0x1000000000000000:~0x20000020')]
ABC = 'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad'
INC = ['-I/usr/local/include', '-L/usr/local/lib', '-Wl,-rpath,/usr/local/lib']

tmp = tempfile.mkdtemp(prefix='sit0414r4_')
src_u = Path(tmp) / 'unrank.c'
so_u = Path(tmp) / 'unrank.so'
src_u.write_text(UNRANK_C, encoding='ascii')
subprocess.run(['cc', '-O2', '-std=c11', '-fPIC', '-shared', str(src_u), '-o', str(so_u)], check=True)
LIB = ct.CDLL(str(so_u))
LIB.setup.argtypes = [ct.c_int, ct.c_int, ct.c_int]
LIB.setup.restype = ct.c_int
LIB.entry.argtypes = [ct.c_int, ct.c_int, ct.c_int]
LIB.entry.restype = ct.c_uint64
LIB.decode.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_void_p, ct.c_void_p]
LIB.decode.restype = ct.c_int

src_b = Path(tmp) / 'bench.c'
bin_b = Path(tmp) / 'bench'
src_b.write_text(BENCH_C, encoding='ascii')
NATIVE_ML = True
try:
    subprocess.run(['cc', '-O2', '-std=c11', str(src_b), '-o', str(bin_b), *INC, '-loqs', '-lcrypto', '-pthread'],
                   check=True, capture_output=True, text=True)
except subprocess.CalledProcessError as e:
    NATIVE_ML = False
    BUILD_ERR = e.stderr[-400:]
    subprocess.run(['cc', '-O2', '-std=c11', '-DNO_OQS', str(src_b), '-o', str(bin_b), *INC, '-lcrypto'], check=True)

runs = {m: [] for m, _ in MODES}
for rnd in range(2):
    for name, mask in MODES:
        env = dict(os.environ)
        env.pop('OPENSSL_ia32cap', None)
        if mask:
            env['OPENSSL_ia32cap'] = mask
        pr = subprocess.run([str(bin_b)], env=env, capture_output=True, text=True, timeout=600)
        lines = [x for x in pr.stdout.splitlines() if x.startswith('{')]
        if not lines:
            continue
        rec = json.loads(lines[-1])
        if 'ml_ns_median' not in rec:
            py = subprocess.run([sys.executable, '-c', PY_ML_CHILD], env=env, capture_output=True, text=True, timeout=600)
            pl = [x for x in py.stdout.splitlines() if x.startswith('{')]
            if pl:
                rec.update(json.loads(pl[-1]))
        runs[name].append(rec)
AGG = {}
for name, _ in MODES:
    rs = runs[name]
    gate('mode_ran_' + name, len(rs) == 2, len(rs))
    if not rs:
        continue
    gate('sha_ok_' + name, all(r['abc'] == ABC for r in rs) and len({r['digest'] for r in rs}) == 1)
    gate('ml_ok_' + name, all(r.get('ml_ok') for r in rs))
    AGG[name] = {'comp_ns': min(r['comp_ns_min'] for r in rs), 'ml_ns': max(r['ml_ns_median'] for r in rs if 'ml_ns_median' in r),
                 'ml_source': rs[0].get('ml_source'), 'openssl': rs[0]['openssl']}
if 'default' not in AGG:
    print(json.dumps({'failures': FAIL, 'verdict': 'SIT0414_R4_GATE_FAILED'}, indent=1))
    print('FAIL: SIT-BIP-0414 R4 | ' + ' ; '.join(FAIL))
    sys.exit(1)
mask_ratio = AGG['no_shani']['comp_ns'] / AGG['default']['comp_ns'] if 'no_shani' in AGG else None
mask_effective = bool(mask_ratio and mask_ratio >= 1.5)
gate('floor_path_measured', (not HAS_SHANI) or mask_effective, mask_ratio)
FLOOR = ['default'] + (['no_shani'] if HAS_SHANI and mask_effective else [])

# ---------------- unrank measurement ----------------
MEASURED = {}
RNG = random.Random(4144)
CUR = [None]


def pack(vals):
    return b''.join(v.to_bytes(40, 'little') for v in vals)


def ensure(w, L, D):
    if CUR[0] != (w, L, D):
        gate('setup_%d_%d_%d' % (w, L, D), LIB.setup(L, D, w - 1) == 1)
        CUR[0] = (w, L, D)


def native_decode(w, L, D, ranks):
    ensure(w, L, D)
    out = ct.create_string_buffer(L * len(ranks))
    ops = (ct.c_uint * len(ranks))()
    ok = LIB.decode(pack(ranks), len(ranks), out, ops)
    return ok, [list(out.raw[i * L:(i + 1) * L]) for i in range(len(ranks))], list(ops)


def measure_unrank(w, L, D):
    cap = w - 1
    nm = 'w%d_L%d_D%d' % (w, L, D)
    F = def_table(L, cap, D)
    total = F[L][D]
    gate(nm + '_layer_ge_2^240', total >= 1 << BITS, total.bit_length())
    gate(nm + '_closed_form_total', closed(L, D, cap) == total)
    ensure(w, L, D)
    cells = [(n, s) for n in range(L + 1) for s in range(D + 1)]
    if len(cells) > 40000:
        cells = RNG.sample(cells, 4000) + [(L, D)]
    bad = 0
    for n, s in cells:
        v = 0
        for k in range(5):
            v |= LIB.entry(n, s, k) << (64 * k)
        bad += v != F[n][s]
    gate(nm + '_native_table', bad == 0, bad)
    ranks = [0, 1, (1 << BITS) - 1, total - 1] + [RNG.getrandbits(BITS) for _ in range(252)]
    ok, digs, ops = native_decode(w, L, D, ranks)
    gate(nm + '_decode_ok', ok == 1)
    mism = rt = 0
    for r, dg, op in zip(ranks, digs, ops):
        py, pops = unrank_def(r, L, D, cap, F)
        mism += (dg != py) or (op != pops)
        rt += (sum(py) != L * cap - D) or max(py) > cap or rank_def(py, L, D, cap, F) != r
    gate(nm + '_native_vs_python', mism == 0, mism)
    gate(nm + '_roundtrip', rt == 0, rt)
    gate(nm + '_ops_exact_D_plus_L', all(o == D + L for o in ops), (min(ops), max(ops), D + L))
    okx, _, _ = native_decode(w, L, D, [total])
    gate(nm + '_rejects_out_of_layer', okx == 0)
    corpus = [RNG.getrandbits(BITS) for _ in range(512)]
    craw = pack(corpus)
    cout = ct.create_string_buffer(L * len(corpus))
    cops = (ct.c_uint * len(corpus))()
    samples = []
    for rnd in range(9):
        t = time.thread_time_ns()
        okt = LIB.decode(craw, len(corpus), cout, cops)
        el = time.thread_time_ns() - t
        gate(nm + '_timed_ok', okt == 1)
        if rnd:
            samples.append(el)
    ns_rank = statistics.median(samples) / len(corpus)
    MEASURED[(w, L, D)] = {'name': nm, 'ns_per_rank': round(ns_rank, 2), 'ns_per_op': ns_rank / (D + L), 'table_B': (L + 1) * (D + 1) * 40}
    return F


def prices():
    PC = up3(max(ML_WU * AGG[m]['comp_ns'] / AGG[m]['ml_ns'] for m in FLOOR))
    PO = up3(max(ML_WU * u['ns_per_op'] / AGG[m]['ml_ns'] for m in FLOOR for u in MEASURED.values()))
    return PC, PO


def sweep(PC, PO):
    B = charge(model(4, 128, dmin(128, 3)), PC, PO)
    best = []
    for w in WCFG:
        cap = w - 1
        lg = int(math.log2(w))
        lmin, lmax = -(-BITS // lg), B // 32
        cands = []
        for L in range(lmin, lmax + 1):
            D = dmin(L, cap)
            if D is None:
                continue
            m = model(w, L, D)
            m['charge_wu'] = charge(m, PC, PO)
            cands.append(m)
        if cands:
            b = min(cands, key=lambda c: (c['charge_wu'], c['witness_wu']))
            b['lmax'] = lmax
            b['at_edge'] = b['L'] == lmax
            best.append(b)
    return B, best, min(best, key=lambda c: (c['charge_wu'], c['witness_wu']))


gate('R3_receipt_D143', dmin(128, 3) == 143, dmin(128, 3))
gate('RTWRF4_opt_receipt_D99', dmin(155, 15) == 2325 - 2226, dmin(155, 15))
measure_unrank(4, 128, 143)
measure_unrank(16, 155, 99)
fixed = False
for it in range(5):
    PC, PO = prices()
    BOUND, BEST, OPT = sweep(PC, PO)
    key = (OPT['w'], OPT['L'], OPT['D'])
    if key in MEASURED:
        fixed = True
        break
    measure_unrank(*key)
gate('price_fixed_point', fixed)
gate('opt_not_at_sweep_edge', not OPT['at_edge'])


def need(m):
    u = MEASURED[(m['w'], m['L'], m['D'])]
    return max(m['witness_wu'], max(math.ceil(ML_WU * (m['compressions'] * AGG[x]['comp_ns'] + u['ns_per_rank']) / AGG[x]['ml_ns']) for x in FLOOR))


PROFILES = []
for (w, L, D), u in MEASURED.items():
    m = model(w, L, D)
    m['charge_wu'] = charge(m, PC, PO)
    m['need_wu_floor'] = need(m)
    m['need_wu_no_avx_sensitivity'] = (math.ceil(ML_WU * (m['compressions'] * AGG['no_shani_no_avx']['comp_ns'] + u['ns_per_rank']) / AGG['no_shani_no_avx']['ml_ns'])
                                        if 'no_shani_no_avx' in AGG else None)
    m.update(u)
    gate('charge_covers_need_' + u['name'], m['charge_wu'] >= m['need_wu_floor'], (m['charge_wu'], m['need_wu_floor']))
    PROFILES.append(m)
OPTM = [p for p in PROFILES if (p['w'], p['L'], p['D']) == key][0]

# ---------------- reference sign / verify on the pinned profile ----------------
class HC:
    def __init__(self):
        self.c = 0

    def h(self, data):
        self.c += comps(len(data))
        return hashlib.sha256(data).digest()


def step(H, pkseed, i, j, x):
    return H.h(pkseed + i.to_bytes(2, 'big') + j.to_bytes(2, 'big') + x)


W, L, D = key
CAP = W - 1
FP = def_table(L, CAP, D)


def keygen(seed):
    H = HC()
    pkseed = hashlib.sha256(b'pkseed' + seed).digest()[:SEED_B]
    sks = [hashlib.sha256(b'sk' + seed + i.to_bytes(2, 'big')).digest() for i in range(L)]
    ends = []
    for i, x in enumerate(sks):
        for j in range(CAP):
            x = step(H, pkseed, i, j, x)
        ends.append(x)
    return {'pkseed': pkseed, 'sks': sks, 'K': hashlib.sha256(pkseed + b''.join(ends)).digest()}


def rank_of(K, sh):
    return int.from_bytes(hashlib.sha256(TAG + TAG + K + sh).digest(), 'big') >> (256 - BITS)


def sign(k, sh):
    digits, _ = unrank_def(rank_of(k['K'], sh), L, D, CAP, FP)
    H = HC()
    out = []
    for i, (x, d) in enumerate(zip(k['sks'], digits)):
        for j in range(d):
            x = step(H, k['pkseed'], i, j, x)
        out.append(x)
    return k['pkseed'] + b''.join(out), digits


def verify(K, sh, wit):
    if len(wit) != SEED_B + 32 * L:
        return False, 0
    H = HC()
    r = int.from_bytes(H.h(TAG + TAG + K + sh), 'big') >> (256 - BITS)
    digits, _ = unrank_def(r, L, D, CAP, FP)
    pkseed = wit[:SEED_B]
    ends = []
    for i, d in enumerate(digits):
        x = wit[SEED_B + 32 * i:SEED_B + 32 * (i + 1)]
        for j in range(d, CAP):
            x = step(H, pkseed, i, j, x)
        ends.append(x)
    return H.h(pkseed + b''.join(ends)) == K, H.c


acc = rej = det = cnt_bad = nat_bad = 0
all_ranks = []
all_digits = []
for s in range(8):
    k = keygen(bytes([s]) * 32)
    for p in range(2):
        sh = hashlib.sha256(b'payment %d %d' % (s, p)).digest()
        wit, dg = sign(k, sh)
        all_ranks.append(rank_of(k['K'], sh))
        all_digits.append(dg)
        ok, c = verify(k['K'], sh, wit)
        acc += ok
        cnt_bad += c != OPTM['compressions']
        det += sign(k, sh)[0] == wit
        bad_sh = bytes([sh[0] ^ 1]) + sh[1:]
        t = bytearray(wit)
        t[SEED_B + 5] ^= 1
        rej += (not verify(k['K'], bad_sh, wit)[0]) and (not verify(k['K'], sh, bytes(t))[0])
gate('ref_16_accept', acc == 16, acc)
gate('ref_16_reject_wrong_digest_and_tamper', rej == 16, rej)
gate('ref_deterministic_resign', det == 16, det)
gate('ref_compressions_equal_model', cnt_bad == 0, cnt_bad)
okn, nd, nops = native_decode(W, L, D, all_ranks)
gate('ref_native_digits', okn == 1 and nd == all_digits)

# stale restore: two distinct digests under one key -> forgeries exist (sibling rule R4.6)
ea = [CAP - d for d in all_digits[0]]
eb = [CAP - d for d in all_digits[1]]
row = [1] + [0] * D
for mi in (max(x, y) for x, y in zip(ea, eb)):
    nxt = [0] * (D + 1)
    for t in range(D + 1):
        nxt[t] = sum(row[t - e] for e in range(0, min(mi, t) + 1))
    row = nxt
stale = row[D] - 2
gate('stale_restore_forgeries_exist_so_sibling_required', stale > 0, stale)

# ---------------- Z3 ----------------
T = L * CAP - D
a = [Int('a%d' % i) for i in range(L)]
b = [Int('b%d' % i) for i in range(L)]
base = [And(0 <= a[i], a[i] <= CAP, 0 <= b[i], b[i] <= CAP, b[i] >= a[i]) for i in range(L)]
s1 = Solver()
s1.add(base + [Sum(a) == T, Sum(b) == T, Or([b[i] != a[i] for i in range(L)])])
z_forge = s1.check()
s2 = Solver()
s2.add(base + [Sum(a) == T, Sum(b) >= T, Or([b[i] != a[i] for i in range(L)])])
z_ctrl = s2.check()
gate('z3_fixed_sum_advance_unsat', z_forge == unsat, z_forge)
gate('z3_no_fixed_sum_control_sat', z_ctrl == sat, z_ctrl)

opt_wu = OPTM['charge_wu']
gate('opt_below_slh_sibling', opt_wu < SLH_WU, opt_wu)
verdict = 'SIT0414_R4_FROZEN_HASH_ONLY_POINT' if not FAIL else 'SIT0414_R4_GATE_FAILED'
r3m = model(4, 128, 143)
report = {
    'rule': 'SIT-BIP-0414 R4', 'bits': BITS, 'pinned_cpu': PIN, 'sha_ni_flag': HAS_SHANI,
    'native_ml_dsa': NATIVE_ML, 'modes': {m: {k: (round(v, 3) if isinstance(v, float) else v) for k, v in AGG[m].items()} for m in AGG},
    'mask_ratio_no_shani': round(mask_ratio, 3) if mask_ratio else None, 'floor_modes': FLOOR,
    'PC_wu_per_comp': PC, 'PO_wu_per_op': PO, 'rtwrf4_PC_PO': [RTWRF4['PC'], RTWRF4['PO']],
    'pinned': {k: OPTM[k] for k in ('w', 'L', 'T', 'D', 'wire_B', 'witness_wu', 'compressions', 'unrank_ops', 'table_B', 'charge_wu', 'need_wu_floor', 'need_wu_no_avx_sensitivity', 'ns_per_rank')},
    'pinned_vs': {'ML_DSA_44_ratio': round(opt_wu / ML_WU, 4), 'SLH_saving_wu': SLH_WU - opt_wu,
                  'SLH_saving_pct': round(100 * (SLH_WU - opt_wu) / SLH_WU, 2), 'per_block': BLOCK_WU // opt_wu,
                  'ML_per_block': BLOCK_WU // ML_WU, 'SLH_per_block': BLOCK_WU // SLH_WU},
    'R3_profile_under_R4_wu': charge(r3m, PC, PO), 'R3_declared_wu': R3_DECL,
    'sweep_bound_wu': BOUND, 'best_per_w': BEST, 'measured_profiles': PROFILES,
    'stale_restore_forgeries_log2': round(math.log2(stale), 2) if stale > 0 else None,
    'z3': {'fixed_sum_advance': str(z_forge), 'control_without_fixed_sum': str(z_ctrl)},
    'checks_passed': sum(CHECKS.values()), 'checks_total': len(CHECKS), 'failures': FAIL, 'verdict': verdict,
    'scope': 'Native unrank + OpenSSL SHA-256 + liboqs ML-DSA-44 on one pinned core; OpenSSL masks emulate no-SHA-NI. Python reference signer. No Core acceptance test; frozen v1.2 table unchanged; 0414 consensus constants proposed, not deployed.',
    'runtime_s': round(time.time() - T0, 2)}
if not NATIVE_ML:
    report['native_build_error'] = BUILD_ERR
print(json.dumps(report, indent=1, default=str))
if FAIL:
    print('FAIL: SIT-BIP-0414 R4 | ' + ' ; '.join(FAIL))
    sys.exit(1)
print('PASS: SIT-BIP-0414 R4 | %s | PC=%.3f PO=%.3f (RT-WRF4 %.3f/%.3f, ML %s) | pinned w=%d L=%d T=%d D=%d | %d WU (need %d) = %.3fx ML, -%d WU vs SLH (%.1f%%) | %d/block | R3 profile now %d WU | stale log2 %.1f | z3 %s/%s' % (
    verdict, PC, PO, RTWRF4['PC'], RTWRF4['PO'], AGG['default']['ml_source'], W, L, T, D, opt_wu, OPTM['need_wu_floor'],
    opt_wu / ML_WU, SLH_WU - opt_wu, 100 * (SLH_WU - opt_wu) / SLH_WU, BLOCK_WU // opt_wu, charge(r3m, PC, PO),
    math.log2(stale), z_forge, z_ctrl))
