#!/usr/bin/env python3
"""FN-DSA-H2: Falcon-512 HashToPoint block cost timed in native code.

Follow-up to FN-DSA-H1 (T2027, verdict H1_OPEN_REPRICE_FALCON_TO_1461_WU; frozen by
R6.5.F1 at 1,468 WU). H1 timed both of its inputs through Python: liboqs verify showed
no 8-vs-9 SHAKE-block difference, and the variable-time model used a hashlib Keccak
block over a Python-inflated t_verify. Neither number is a native measurement.

H2 links a small C harness directly against the liboqs shared library that the oqs
module loads, and times:
  V  OQS_SIG_verify per signature (balanced 8-block and 9-block signatures),
  T  a reference SHAKE256 (plain Keccak-f[1600]) at 7..11 squeezed blocks, whose full
     output is checked byte-for-byte against hashlib,
  S  liboqs OQS_SHA3_shake256 at 7..11 squeezed blocks (only if exported),
  K  one bare reference Keccak-f[1600] permutation.
It reprices the 1,446 WU Falcon charge with native numbers at the H1 threat model
(b_max 10, per-signature tail 2^-60.16), reports b_max 9 as a sensitivity row, checks
whether the frozen 1,468 WU covers the native delta, and prints the native core-years
needed to grind B >= 10 for a full block.

Link note (T2029 fix): some liboqs builds leave pthread_once etc. unresolved, so the
harness link is retried with -lpthread / -ldl / -lm / -lcrypto, and as a last resort
with --allow-shlib-undefined (runtime-loader resolution, same as ctypes). Native
correctness is enforced in-binary regardless: every signature must verify and a
mutated one must be rejected (C5).

Exit 0 iff every sanity check passes; the verdict is printed either way.
0 consensus bytes. No new rule.
"""
RECEIPT_KIND = 'AUDIT_NO_RULE'

import os, sys, json, time, math, glob, hashlib, struct, random, shutil
import subprocess, tempfile, ctypes, ctypes.util, statistics
from collections import Counter
from fractions import Fraction

T0 = time.time()


def log(*a):
    print('[rt-fndsa-h2 %6.2fs]' % (time.time() - T0), *a, file=sys.stderr, flush=True)


ALG = 'Falcon-padded-512'
N, Q = 512, 12289
ACC = 5 * Q
RATE = 136
MSG_LEN = 32
PK_LEN, SIG_LEN = 897, 666
WU_MAX = 4_000_000
C_NOW = 1446
C_FROZEN = 1468
LIMIT = Fraction(27672, 10)
P8_H1 = 0.4074638798296493
H1_LOG2_TAIL10 = -60.16
H1_DELTA, H1_REPRICE = 0.010365883419739154, 1461
GRIND_LOG2_FEASIBLE = -64
PER_CLASS = int(os.environ.get('H2_PER_CLASS', '100'))
REPS = int(os.environ.get('H2_REPS', '200'))
ROUNDS = int(os.environ.get('H2_ROUNDS', '9'))
SEC_PER_YEAR = 31557600.0
NB_RANGE = list(range(7, 12))
LINK_VARIANTS = [
    [],
    ['-lpthread'],
    ['-pthread', '-lpthread', '-ldl', '-lm'],
    ['-pthread', '-lpthread', '-ldl', '-lm', '-lcrypto'],
    ['-Wl,--allow-shlib-undefined', '-pthread', '-lpthread', '-ldl', '-lm'],
]

C_SRC = r'''
#define _POSIX_C_SOURCE 199309L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef struct OQS_SIG OQS_SIG;
OQS_SIG *OQS_SIG_new(const char *method_name);
int OQS_SIG_verify(const OQS_SIG *sig, const uint8_t *message, size_t message_len,
                   const uint8_t *signature, size_t signature_len, const uint8_t *public_key);
void OQS_SIG_free(OQS_SIG *sig);
#ifdef HAVE_SHAKE
void OQS_SHA3_shake256(uint8_t *output, size_t outlen, const uint8_t *input, size_t inplen);
#endif

static volatile uint64_t sink;
static const uint64_t RC[24] = {
  0x0000000000000001ULL, 0x0000000000008082ULL, 0x800000000000808aULL, 0x8000000080008000ULL,
  0x000000000000808bULL, 0x0000000080000001ULL, 0x8000000080008081ULL, 0x8000000000008009ULL,
  0x000000000000008aULL, 0x0000000000000088ULL, 0x0000000080008009ULL, 0x000000008000000aULL,
  0x000000008000808bULL, 0x800000000000008bULL, 0x8000000000008089ULL, 0x8000000000008003ULL,
  0x8000000000008002ULL, 0x8000000000000080ULL, 0x000000000000800aULL, 0x800000008000000aULL,
  0x8000000080008081ULL, 0x8000000000008080ULL, 0x0000000080000001ULL, 0x8000000080008008ULL};
static const int ROTC[24] = {1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44};
static const int PILN[24] = {10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1};
#define ROTL64(x, y) (((x) << (y)) | ((x) >> (64 - (y))))
static void keccakf(uint64_t st[25]) {
  int i, j, r;
  uint64_t t, bc[5];
  for (r = 0; r < 24; r++) {
    for (i = 0; i < 5; i++) bc[i] = st[i] ^ st[i + 5] ^ st[i + 10] ^ st[i + 15] ^ st[i + 20];
    for (i = 0; i < 5; i++) {
      t = bc[(i + 4) % 5] ^ ROTL64(bc[(i + 1) % 5], 1);
      for (j = 0; j < 25; j += 5) st[j + i] ^= t;
    }
    t = st[1];
    for (i = 0; i < 24; i++) {
      j = PILN[i];
      bc[0] = st[j];
      st[j] = ROTL64(t, ROTC[i]);
      t = bc[0];
    }
    for (j = 0; j < 25; j += 5) {
      for (i = 0; i < 5; i++) bc[i] = st[j + i];
      for (i = 0; i < 5; i++) st[j + i] ^= (~bc[(i + 1) % 5]) & bc[(i + 2) % 5];
    }
    st[0] ^= RC[r];
  }
}
/* Reference SHAKE256 (rate 136, little-endian lanes, x86-64). */
static void shake256_ref(uint8_t *out, size_t outlen, const uint8_t *in, size_t inlen) {
  uint64_t st[25];
  uint8_t *sb = (uint8_t *)st;
  size_t i;
  memset(st, 0, sizeof st);
  while (inlen >= 136) {
    for (i = 0; i < 136; i++) sb[i] ^= in[i];
    keccakf(st);
    in += 136;
    inlen -= 136;
  }
  for (i = 0; i < inlen; i++) sb[i] ^= in[i];
  sb[inlen] ^= 0x1F;
  sb[135] ^= 0x80;
  keccakf(st);
  while (outlen > 0) {
    size_t n = outlen < 136 ? outlen : 136;
    memcpy(out, sb, n);
    out += n;
    outlen -= n;
    if (outlen) keccakf(st);
  }
}
static uint64_t now_ns(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (uint64_t)t.tv_sec * 1000000000ull + (uint64_t)t.tv_nsec;
}
static int cmpd(const void *a, const void *b) {
  double x = *(const double *)a, y = *(const double *)b;
  return (x > y) - (x < y);
}
static double med(double *v, int n) {
  qsort(v, n, sizeof(double), cmpd);
  return v[n / 2];
}
int main(int argc, char **argv) {
  if (argc < 5) return 2;
  int reps = atoi(argv[2]), rounds = atoi(argv[3]);
  FILE *f = fopen(argv[1], "rb");
  if (!f) return 3;
  uint32_t hdr[4];
  if (fread(hdr, sizeof(uint32_t), 4, f) != 4) return 3;
  uint32_t n = hdr[0], pkl = hdr[1], ml = hdr[2], sl = hdr[3];
  uint8_t *pk = (uint8_t *)malloc((size_t)n * pkl);
  uint8_t *m = (uint8_t *)malloc((size_t)n * ml);
  uint8_t *s = (uint8_t *)malloc((size_t)n * sl);
  for (uint32_t i = 0; i < n; i++) {
    if (fread(pk + (size_t)i * pkl, 1, pkl, f) != pkl) return 3;
    if (fread(m + (size_t)i * ml, 1, ml, f) != ml) return 3;
    if (fread(s + (size_t)i * sl, 1, sl, f) != sl) return 3;
  }
  fclose(f);
  OQS_SIG *sg = OQS_SIG_new(argv[4]);
  if (!sg) return 4;
  for (uint32_t i = 0; i < n; i++)
    if (OQS_SIG_verify(sg, m + (size_t)i * ml, ml, s + (size_t)i * sl, sl, pk + (size_t)i * pkl) != 0) {
      printf("BAD %u\n", i);
      return 5;
    }
  {
    uint8_t *tmp = (uint8_t *)malloc(sl);
    memcpy(tmp, s, sl);
    tmp[sl / 2] ^= 1;
    printf("NEG %d\n", OQS_SIG_verify(sg, m, ml, tmp, sl, pk) != 0);
    free(tmp);
  }
  double *t = (double *)malloc(sizeof(double) * (size_t)n * rounds);
  double *w = (double *)malloc(sizeof(double) * (size_t)(rounds * 8 + 8));
  for (int r = 0; r < rounds; r++)
    for (uint32_t j = 0; j < n; j++) {
      uint32_t i = (j + (uint32_t)r * 37u) % n;
      int acc = 0;
      uint64_t a = now_ns();
      for (int k = 0; k < reps; k++)
        acc += OQS_SIG_verify(sg, m + (size_t)i * ml, ml, s + (size_t)i * sl, sl, pk + (size_t)i * pkl);
      uint64_t b = now_ns();
      sink += (uint64_t)acc;
      t[(size_t)i * rounds + r] = (double)(b - a) / reps;
    }
  for (uint32_t i = 0; i < n; i++) {
    memcpy(w, t + (size_t)i * rounds, sizeof(double) * rounds);
    printf("V %u %.3f\n", i, med(w, rounds));
  }
  {
    uint64_t st[25];
    memset(st, 0, sizeof st);
    uint8_t *sb = (uint8_t *)st;
    for (int i = 0; i < 72; i++) sb[i] ^= (uint8_t)i;
    sb[72] ^= 0x1F;
    sb[135] ^= 0x80;
    keccakf(st);
    printf("H ");
    for (int i = 0; i < 32; i++) printf("%02x", sb[i]);
    printf("\n");
    int kr = reps * 200;
    for (int r = 0; r < rounds; r++) {
      uint64_t a = now_ns();
      for (int k = 0; k < kr; k++) keccakf(st);
      uint64_t b = now_ns();
      w[r] = (double)(b - a) / kr;
    }
    sink += st[0];
    printf("K %.3f\n", med(w, rounds));
  }
  {
    uint8_t in[72], out[136 * 12];
    for (int i = 0; i < 72; i++) in[i] = (uint8_t)i;
    shake256_ref(out, 136 * 11, in, 72);
    printf("R ");
    for (int i = 0; i < 136 * 11; i++) printf("%02x", out[i]);
    printf("\n");
    int sr = reps * 50;
    double *ts = (double *)malloc(sizeof(double) * 5 * rounds);
    for (int r = 0; r < rounds; r++)
      for (int nb = 7; nb <= 11; nb++) {
        uint64_t a = now_ns();
        for (int k = 0; k < sr; k++) {
          in[0] = (uint8_t)k;
          shake256_ref(out, (size_t)nb * 136, in, 72);
          sink += out[(size_t)nb * 136 - 1];
        }
        uint64_t b = now_ns();
        ts[(nb - 7) * rounds + r] = (double)(b - a) / sr;
      }
    for (int nb = 7; nb <= 11; nb++) printf("T %d %.3f\n", nb, med(ts + (nb - 7) * rounds, rounds));
    free(ts);
  }
#ifdef HAVE_SHAKE
  {
    uint8_t in[72], out[136 * 12];
    for (int i = 0; i < 72; i++) in[i] = (uint8_t)i;
    int sr = reps * 50;
    double *ts = (double *)malloc(sizeof(double) * 5 * rounds);
    for (int r = 0; r < rounds; r++)
      for (int nb = 7; nb <= 11; nb++) {
        uint64_t a = now_ns();
        for (int k = 0; k < sr; k++) {
          in[0] = (uint8_t)k;
          OQS_SHA3_shake256(out, (size_t)nb * 136, in, 72);
          sink += out[(size_t)nb * 136 - 1];
        }
        uint64_t b = now_ns();
        ts[(nb - 7) * rounds + r] = (double)(b - a) / sr;
      }
    for (int nb = 7; nb <= 11; nb++) printf("S %d %.3f\n", nb, med(ts + (nb - 7) * rounds, rounds));
    free(ts);
  }
#endif
  OQS_SIG_free(sg);
  return 0;
}
'''


def p_ge_512(samples):
    if samples < N:
        return Fraction(0)
    rej = 65536 - ACC
    num = 0
    for k in range(N, samples + 1):
        num += math.comb(samples, k) * ACC ** k * rej ** (samples - k)
    return Fraction(num, 65536 ** samples)


def cdf(b):
    # B <= b iff at least 512 of the first 68*b 16-bit samples are accepted
    return p_ge_512((RATE // 2) * b)


def flog2(fr):
    return math.log2(fr.numerator) - math.log2(fr.denominator)


def exact_dist():
    cd = {b: cdf(b) for b in range(0, 15)}
    pmf = {b: cd[b] - cd[b - 1] for b in range(8, 12)}
    e = sum((1 - cd[b]) for b in range(0, 15))
    return cd, pmf, e, 1 - cd[9], 1 - cd[10]


def h2p_blocks(nonce, msg):
    st = hashlib.shake_256(nonce + msg).digest(RATE * 16)
    acc = 0
    i = 0
    while acc < N:
        t = (st[i] << 8) | st[i + 1]
        i += 2
        if t < ACC:
            acc += 1
    return -(-i // RATE)


def gen_records():
    import oqs
    rng = random.Random(20261206)
    signers = [oqs.Signature(ALG) for _ in range(4)]
    pks = [s.generate_keypair() for s in signers]
    recs = {8: [], 9: []}
    all_b = []
    fmt_ok, py_ok, tries = True, True, 0
    while (len(recs[8]) < PER_CLASS or len(recs[9]) < PER_CLASS) and tries < 4000:
        k = tries % 4
        tries += 1
        msg = rng.getrandbits(8 * MSG_LEN).to_bytes(MSG_LEN, 'little')
        sig = signers[k].sign(msg)
        if len(sig) != SIG_LEN or sig[0] != 0x39 or len(pks[k]) != PK_LEN:
            fmt_ok = False
            continue
        if not signers[k].verify(msg, sig, pks[k]):
            py_ok = False
        b = h2p_blocks(sig[1:41], msg)
        all_b.append(b)
        if b in recs and len(recs[b]) < PER_CLASS:
            recs[b].append((bytes(pks[k]), msg, bytes(sig)))
    return recs, all_b, fmt_ok, py_ok, tries


def find_lib():
    c = []
    try:
        import oqs.oqs as oo
        f = getattr(oo, 'native', None)
        if callable(f):
            c.append(getattr(f(), '_name', None))
        h = getattr(oo, '_liboqs', None)
        if h is not None:
            c.append(getattr(h, '_name', None))
    except Exception as e:
        log('oqs native lookup failed', repr(e))
    home = os.path.expanduser('~')
    for pat in [home + '/_oqs/lib/liboqs.so*', '/usr/local/lib/liboqs.so*', '/usr/local/lib64/liboqs.so*',
                '/usr/lib/x86_64-linux-gnu/liboqs.so*', '/usr/lib/liboqs.so*', '/opt/*/lib/liboqs.so*',
                '/workspace/*/lib/liboqs.so*', '/workspace/sitoshi/*/lib/liboqs.so*']:
        c += sorted(glob.glob(pat))
    fl = ctypes.util.find_library('oqs')
    if fl:
        c.append(fl)
    for p in c:
        if p and os.path.isabs(p) and os.path.exists(p):
            return os.path.realpath(p), [x for x in c if x]
    return None, [x for x in c if x]


def lib_version(lib):
    try:
        h = ctypes.CDLL(lib)
        f = h.OQS_version
        f.restype = ctypes.c_char_p
        return f().decode()
    except Exception:
        return None


def shake_exported(lib):
    try:
        return hasattr(ctypes.CDLL(lib), 'OQS_SHA3_shake256')
    except OSError:
        return False


def build_harness(lib, has_shake, tmp):
    src, exe = os.path.join(tmp, 'h2.c'), os.path.join(tmp, 'h2')
    with open(src, 'w') as f:
        f.write(C_SRC)
    cc = None
    for x in ('gcc', 'cc', 'clang'):
        if shutil.which(x):
            cc = shutil.which(x)
            break
    attempts = []
    if cc is None:
        return None, None, None, attempts, 'no C compiler'
    for extra in LINK_VARIANTS:
        cmd = [cc, '-O2'] + (['-DHAVE_SHAKE'] if has_shake else []) + ['-o', exe, src, lib,
                                                                       '-Wl,-rpath,' + os.path.dirname(lib)] + extra
        cp = subprocess.run(cmd, capture_output=True, text=True)
        attempts.append({'cmd': ' '.join(cmd), 'rc': cp.returncode, 'err': cp.stderr[-300:]})
        if cp.returncode == 0:
            log('harness linked with extra flags', extra)
            return exe, cc, extra, attempts, None
        log('link attempt failed with', extra, '|', cp.stderr.strip().splitlines()[-1:] if cp.stderr else '')
    return None, cc, None, attempts, 'compile failed: ' + attempts[-1]['err']


def run_harness(lib, has_shake, rows):
    tmp = tempfile.mkdtemp(prefix='fndsa_h2_')
    rec = os.path.join(tmp, 'recs.bin')
    with open(rec, 'wb') as f:
        f.write(struct.pack('<4I', len(rows), PK_LEN, MSG_LEN, SIG_LEN))
        for _, (pk, msg, sig) in rows:
            f.write(pk + msg + sig)
    exe, cc, extra, attempts, err = build_harness(lib, has_shake, tmp)
    if exe is None:
        return {'ok': False, 'rc': None, 'err': err, 'cc': cc, 'link_attempts': attempts, 'BAD': None}
    env = dict(os.environ)
    env['LD_LIBRARY_PATH'] = os.path.dirname(lib) + (':' + env['LD_LIBRARY_PATH'] if env.get('LD_LIBRARY_PATH') else '')
    t = time.time()
    pr = subprocess.run([exe, rec, str(REPS), str(ROUNDS), ALG], capture_output=True, text=True, timeout=1800, env=env)
    res = {'ok': pr.returncode == 0, 'rc': pr.returncode, 'secs': round(time.time() - t, 2), 'cc': cc,
           'link_extra': extra, 'link_attempts': len(attempts), 'V': {}, 'S': {}, 'T': {}, 'K': None, 'H': None,
           'R': None, 'NEG': None, 'BAD': [], 'err': pr.stderr[-400:]}
    for line in pr.stdout.splitlines():
        p = line.split()
        if not p:
            continue
        if p[0] == 'V':
            res['V'][int(p[1])] = float(p[2])
        elif p[0] == 'S':
            res['S'][int(p[1])] = float(p[2])
        elif p[0] == 'T':
            res['T'][int(p[1])] = float(p[2])
        elif p[0] == 'K':
            res['K'] = float(p[1])
        elif p[0] == 'H':
            res['H'] = p[1]
        elif p[0] == 'R':
            res['R'] = p[1]
        elif p[0] == 'NEG':
            res['NEG'] = int(p[1])
        elif p[0] == 'BAD':
            res['BAD'].append(int(p[1]))
    return res


def mean_se(xs):
    m = statistics.fmean(xs)
    sd = statistics.stdev(xs) if len(xs) > 1 else 0.0
    return m, sd, sd / math.sqrt(len(xs))


def linfit(xs, ys):
    mx, my = statistics.fmean(xs), statistics.fmean(ys)
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    slope = sxy / sxx
    icpt = my - slope * mx
    ss_res = sum((y - icpt - slope * x) ** 2 for x, y in zip(xs, ys))
    ss_tot = sum((y - my) ** 2 for y in ys)
    return slope, icpt, (1 - ss_res / ss_tot) if ss_tot > 0 else 0.0


def dfrac(delta):
    return Fraction(delta).limit_denominator(10 ** 12) if delta > 0 else Fraction(0)


def slack_at(c):
    return float(LIMIT / (WU_MAX // c)) - 1


def reprice(delta):
    d = dfrac(delta)
    c = C_NOW
    while (WU_MAX // c) * (1 + d) > LIMIT:
        c += 1
    return c


def z3_breach(c, delta):
    from z3 import Solver, Int, RealVal, ToReal
    d = 1 + dfrac(delta)
    s = Solver()
    n = Int('n')
    s.add(n >= 0, n * c <= WU_MAX)
    s.add(ToReal(n) * RealVal('%d/%d' % (d.numerator, d.denominator)) > RealVal('27672/10'))
    return str(s.check())


def finish(out, checks):
    fails = [k for k, v in checks.items() if not v]
    out['checks'] = checks
    out['fails'] = fails
    out['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(out, indent=1, default=str))
    return fails


NATIVE_CHECKS = ['C5_native_verify_all_and_neg_rejects', 'C6_ref_keccak_matches_hashlib', 'C7_shake_linear',
                 'C8_resolution_one_block', 'C9_z3_agrees']


def no_native(out, checks, reason):
    for k in NATIVE_CHECKS:
        checks.setdefault(k, False)
    out['verdict'] = 'H2_NO_NATIVE_MEASUREMENT_H1_STANDS_AT_%d_WU' % H1_REPRICE
    fails = finish(out, checks)
    print('FAIL: FN-DSA-H2 | %s | failed %s' % (reason, fails))
    return 1


def main():
    checks = {}
    out = {'audit': 'FN-DSA-H2 native HashToPoint block cost', 'receipt_kind': RECEIPT_KIND,
           'note': '0 consensus bytes. No new rule.'}
    cd, pmf, e_b, tail10, tail11 = exact_dist()
    eb = float(e_b)
    p8, p9 = float(pmf[8]), float(pmf[9])
    l10, l11 = flog2(tail10), flog2(tail11)
    log('exact P8 %.12f P9 %.12f E[B] %.9f log2P(B>=10) %.3f log2P(B>=11) %.3f' % (p8, p9, eb, l10, l11))
    out['exact'] = {'p8': p8, 'p9': p9, 'e_blocks': eb, 'log2_p_ge10': round(l10, 4), 'log2_p_ge11': round(l11, 4)}
    checks['C1_exact_p8_matches_h1'] = abs(p8 - P8_H1) < 1e-12
    checks['C2_tail10_matches_h1'] = round(l10, 2) == H1_LOG2_TAIL10
    b_max = 10 if l10 >= GRIND_LOG2_FEASIBLE else 9

    recs, all_b, fmt_ok, py_ok, tries = gen_records()
    cnt = Counter(all_b)
    ns = len(all_b)
    p9_hat = cnt.get(9, 0) / ns if ns else 0.0
    z9 = (p9_hat - p9) / math.sqrt(p9 * (1 - p9) / ns) if ns else float('inf')
    log('signatures %d tries %d blocks %s P9 hat %.4f z %.2f' % (ns, tries, dict(sorted(cnt.items())), p9_hat, z9))
    out['empirical'] = {'signatures': ns, 'blocks': {str(k): v for k, v in sorted(cnt.items())},
                        'p9_hat': round(p9_hat, 4), 'z9': round(z9, 2)}
    checks['C3_empirical_block_dist'] = abs(z9) < 4 and len(recs[8]) == PER_CLASS and len(recs[9]) == PER_CLASS
    checks['C4_format_verify_classes'] = fmt_ok and py_ok

    lib, cands = find_lib()
    has_shake = shake_exported(lib) if lib else False
    ver = lib_version(lib) if lib else None
    log('liboqs', lib, 'version', ver, 'shake exported', has_shake)
    out['liboqs'] = {'path': lib, 'version': ver, 'shake_exported': has_shake, 'candidates': cands}
    if lib is None:
        out['harness'] = {'ok': False, 'err': 'liboqs shared library not found'}
        return no_native(out, checks, 'liboqs shared library not found')

    rows = [(8, r) for r in recs[8]] + [(9, r) for r in recs[9]]
    res = run_harness(lib, has_shake, rows)
    out['harness'] = {k: res.get(k) for k in ('ok', 'rc', 'secs', 'cc', 'link_extra', 'link_attempts', 'err',
                                             'NEG', 'BAD', 'K')}
    if not res['ok']:
        return no_native(out, checks, 'harness failed: %s' % res.get('err'))

    V = res['V']
    c5 = (not res['BAD']) and res['NEG'] == 1 and len(V) == len(rows) and all(v > 0 for v in V.values())
    checks['C5_native_verify_all_and_neg_rejects'] = c5
    if not c5:
        return no_native(out, checks, 'native verify sanity failed (NEG %s, V %d/%d)' % (res['NEG'], len(V), len(rows)))

    ref = hashlib.shake_256(bytes(range(72))).digest(RATE * 11)
    K = res['K'] or 0.0
    checks['C6_ref_keccak_matches_hashlib'] = res['H'] == ref[:32].hex() and res['R'] == ref.hex() and K > 0

    v8 = [V[i] for i, (b, _) in enumerate(rows) if b == 8]
    v9 = [V[i] for i, (b, _) in enumerate(rows) if b == 9]
    m8, sd8, se8 = mean_se(v8)
    m9, sd9, se9 = mean_se(v9)
    diff = m9 - m8
    se_diff = math.sqrt(se8 ** 2 + se9 ** 2)
    t_v = p8 * m8 + p9 * m9
    vartime = diff > 3 * se_diff
    log('native verify ns: B8 %.1f (sd %.1f) B9 %.1f (sd %.1f) diff %+.1f se %.1f t_v %.1f vartime %s'
        % (m8, sd8, m9, sd9, diff, se_diff, t_v, vartime))

    T = res['T']
    t_ok = sorted(T) == NB_RANGE
    s_ref, i_ref, r2_ref = linfit(NB_RANGE, [T[k] for k in NB_RANGE]) if t_ok else (0.0, 0.0, 0.0)
    S = res['S']
    s_ok = has_shake and sorted(S) == NB_RANGE
    s_lib, i_lib, r2_lib = linfit(NB_RANGE, [S[k] for k in NB_RANGE]) if s_ok else (None, None, None)
    lin_ref = t_ok and r2_ref >= 0.99 and 0.5 * K <= s_ref <= 2.0 * K
    lin_lib = (not has_shake) or (s_ok and r2_lib >= 0.99 and s_lib > 0)
    checks['C7_shake_linear'] = lin_ref and lin_lib
    t_blk = s_lib if s_ok else s_ref
    blk_src = 'liboqs_OQS_SHA3_shake256_slope' if s_ok else 'reference_shake256_slope'
    log('keccak perm K %.1f ns | ref shake slope %.1f ns R2 %.5f | liboqs shake slope %s | t_blk %.1f (%s)'
        % (K, s_ref, r2_ref, ('%.1f R2 %.5f' % (s_lib, r2_lib)) if s_ok else 'n/a', t_blk, blk_src))
    checks['C8_resolution_one_block'] = t_blk > 0 and 3 * se_diff < t_blk

    extra_blocks = b_max - eb
    delta_vt = extra_blocks * t_blk / t_v
    delta_lib = max(0.0, diff) * extra_blocks / t_v
    delta_bind = max(delta_vt, delta_lib)
    delta_vt9 = (9 - eb) * t_blk / t_v
    delta_lib9 = max(0.0, diff) * (9 - eb) / t_v
    delta_bind9 = max(delta_vt9, delta_lib9)
    slack = slack_at(C_NOW)
    slack_frozen = slack_at(C_FROZEN)
    c_new = reprice(delta_bind)
    c_new9 = reprice(delta_bind9)
    breach = delta_bind > slack
    frozen_covers = delta_bind <= slack_frozen
    z = {'Z1_breach_at_1446': z3_breach(C_NOW, delta_bind),
         'Z2_breach_at_reprice_%d' % c_new: z3_breach(c_new, delta_bind),
         'Z3_breach_at_1468': z3_breach(C_FROZEN, delta_bind)}
    checks['C9_z3_agrees'] = ((z['Z1_breach_at_1446'] == 'sat') == breach
                              and z['Z2_breach_at_reprice_%d' % c_new] == 'unsat'
                              and (z['Z3_breach_at_1468'] == 'unsat') == frozen_covers)

    try_ns = 9 * t_blk  # a grinder must squeeze at least 9 blocks to learn B >= 10
    cy_per_sig = (2.0 ** (-l10)) * try_ns / 1e9 / SEC_PER_YEAR
    checks_per_block = WU_MAX // C_FROZEN
    cy_full_block = cy_per_sig * checks_per_block

    if breach:
        verdict = 'H2_NATIVE_REPRICE_FALCON_TO_%d_WU_%s' % (c_new, '1468_COVERS' if frozen_covers else '1468_INSUFFICIENT')
    else:
        verdict = 'H2_NATIVE_CLOSED_WITHIN_SLACK_AT_1446'
    out['native'] = {
        'verify_ns': {'mean8': round(m8, 1), 'sd8': round(sd8, 1), 'mean9': round(m9, 1), 'sd9': round(sd9, 1),
                      'diff': round(diff, 2), 'se_diff': round(se_diff, 2), 't_verify': round(t_v, 1),
                      'vartime_detected': vartime, 'per_class': PER_CLASS, 'reps': REPS, 'rounds': ROUNDS},
        'keccak_perm_ns': round(K, 2),
        'ref_shake_ns': {str(k): T[k] for k in sorted(T)}, 'ref_slope_ns': round(s_ref, 2), 'ref_r2': round(r2_ref, 6),
        'liboqs_shake_ns': {str(k): S[k] for k in sorted(S)} or None,
        'liboqs_slope_ns': round(s_lib, 2) if s_ok else None, 'liboqs_r2': round(r2_lib, 6) if s_ok else None,
        't_block_ns': round(t_blk, 2), 't_block_source': blk_src}
    out['model'] = {
        'b_max': b_max, 'extra_blocks': extra_blocks,
        'delta_vartime': delta_vt, 'delta_liboqs': delta_lib, 'delta_binding': delta_bind,
        'h1_delta_python': H1_DELTA, 'native_over_h1': (delta_bind / H1_DELTA) if H1_DELTA else None,
        'slack_1446': slack, 'slack_1468': slack_frozen, 'reprice_wu': c_new, 'h1_reprice_wu': H1_REPRICE,
        'frozen_1468_covers': frozen_covers,
        'sensitivity_bmax9': {'delta_binding': delta_bind9, 'reprice_wu': c_new9, 'breach_1446': delta_bind9 > slack},
        'grind_b10': {'log2_tries_per_sig': round(-l10, 2), 'try_ns': round(try_ns, 1),
                      'core_years_per_sig': cy_per_sig, 'core_years_full_block': cy_full_block,
                      'checks_per_block_1468': checks_per_block}}
    out['z3'] = z
    out['verdict'] = verdict
    out['scope'] = ['x86-64 server core only; ARM64 not timed',
                    'liboqs verify timed in C, no Python overhead',
                    't_block from liboqs SHAKE if exported, else portable reference Keccak (upper bound vs SIMD)',
                    'B=10 treated as grindable at per-sig prob >= 2^-64 (H1 threat model)']
    log('delta_vt %.5f%% delta_lib %.5f%% slack1446 %.5f%% slack1468 %.5f%% | reprice %d (b_max9 %d) | %s | z3 %s'
        % (100 * delta_vt, 100 * delta_lib, 100 * slack, 100 * slack_frozen, c_new, c_new9, verdict, z))
    fails = finish(out, checks)
    tag = 'PASS' if not fails else 'FAIL'
    print('%s: FN-DSA-H2 | %s | t_v %.0f ns diff %+.1f se %.1f | t_blk %.1f ns (%s) | delta %.4f%% (H1 %.4f%%) | '
          'slack1446 %.4f%% slack1468 %.4f%% | reprice %d WU (b_max9 %d) | grind B10 full block %.3g core-yr | failed %s'
          % (tag, verdict, t_v, diff, se_diff, t_blk, blk_src, 100 * delta_bind, 100 * H1_DELTA, 100 * slack,
             100 * slack_frozen, c_new, c_new9, cy_full_block, fails))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())
