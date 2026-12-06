#!/usr/bin/env python3
'''Red-Team R621-F1b (SIT-BIP-0002 R6.8.3 floors / R6.21 anchor audit).

Question 1: Turn 1337 proposed repaired floors of 6,961 WU (Falcon-padded-512) and
90,592 WU (SLH-DSA-SHA2-128s) from Python-API p90 timings. Turn 1335 then measured
Falcon-padded at 7,690 WU with a native C loop over rotating keys. Does the repair
still keep a block of candidate checks within 1.2 x a 1,024-check ML-DSA-44 block
(anchor A) when timed natively, interleaved, with a distinct key on every check?

Question 2 (anchor C, optional): how do the frozen floors compare with today's worst
legacy block, 80,000 BIP-342 Schnorr checks verified by libsecp256k1? Only measured if
a libsecp256k1 shared library exists on the host; otherwise reported as unavailable
with every path tried (R621-F1 on RunPod already found no Schnorr binding).

Method: one pinned core; a C loop dlopens liboqs and calls OQS_SIG_verify directly;
ML-DSA-44 and candidate passes alternate order every sample; every fixture verifies
and fails after a one-bit message change before timing. Consensus unchanged; x86 only.

R621-F1b fix: the RunPod liboqs build uses pthread_once without listing libpthread
as a dependency. Python already has libpthread loaded; the standalone program did not.
The program now really links libpthread (calls pthread_once, built with --no-as-needed
-lpthread) and loads libpthread plus the libcrypto/libssl that Python has mapped with
RTLD_GLOBAL before opening liboqs.
'''
import ctypes.util
import glob
import hashlib
import json
import math
import os
import struct
import subprocess
import sys
import tempfile
from fractions import Fraction

import oqs
import z3

BLOCK_WU = 4_000_000
H_ML = 1024
CAP = Fraction(6, 5)
BIP342_CHECKS = 80_000
REF_OVERHEAD = 238  # Turn 58 framing: w_ref = sig + 238 (ML-DSA 2420 -> 2658, SLH 7856 -> 8094)
SAMPLES = 31
FROZEN = {'ML-DSA-44': 3256, 'Falcon-padded-512': 1446, 'Falcon-512': 1446, 'SLH-DSA-SHA2-128s': 6721}
T1337_REPAIR = {'Falcon-padded-512': 6961, 'SLH-DSA-SHA2-128s': 90592}
T1335_NATIVE_ROT = {'Falcon-padded-512': 7690}
REQUIRED = ('Falcon-padded-512', 'SLH-DSA-SHA2-128s')
CANDS = {
    'ML-DSA-44': (['ML-DSA-44'], 256),
    'Falcon-padded-512': (['Falcon-padded-512'], 256),
    'Falcon-512': (['Falcon-512'], 256),
    'SLH-DSA-SHA2-128s': (['SLH-DSA-SHA2-128s', 'SLH_DSA_PURE_SHA2_128S', 'SPHINCS+-SHA2-128s-simple'], 12),
}
REPS = {'ML-DSA-44': 6, 'Falcon-padded-512': 6, 'Falcon-512': 6, 'SLH-DSA-SHA2-128s': 4, 'secp': 6}
CFLAGS = ['-std=c99', '-O2', '-Wall', '-pthread']
LDFLAGS = ['-Wl,--no-as-needed', '-lpthread', '-ldl']

C_SRC = r'''
#define _GNU_SOURCE
#include <dlfcn.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef void *(*sig_new_t)(const char *);
typedef int (*sig_verify_t)(const void *, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *);
typedef void *(*ctx_create_t)(unsigned int);
typedef int (*kp_create_t)(const void *, unsigned char *, const unsigned char *);
typedef int (*kp_xonly_t)(const void *, unsigned char *, int *, const unsigned char *);
typedef int (*sign32_t)(const void *, unsigned char *, const unsigned char *, const unsigned char *, const unsigned char *);
typedef int (*sverify_t)(const void *, const unsigned char *, const unsigned char *, size_t, const unsigned char *);

typedef struct { uint32_t n, pklen, smax, mlen; size_t rec; uint8_t *buf; void *alg; } fix_t;

static sig_verify_t oqs_verify;
static sverify_t s_verify;
static void *s_ctx;
static unsigned char s_sig[256][64], s_msg[256][32], s_pub[256][64];
static pthread_once_t once_flag = PTHREAD_ONCE_INIT;
static int once_ran;

static void once_init(void) { once_ran = 1; }

/* liboqs on RunPod references pthread_once without listing libpthread as a dependency; load the
   same symbol set the Python process has (libpthread, libcrypto, ...) globally first. */
static void preload(void) {
  char buf[8192];
  const char *e = getenv("R621_PRELOAD");
  pthread_once(&once_flag, once_init);
  dlopen("libpthread.so.0", RTLD_NOW | RTLD_GLOBAL);
  if (!e) return;
  strncpy(buf, e, sizeof buf - 1);
  buf[sizeof buf - 1] = 0;
  for (char *p = strtok(buf, ":"); p; p = strtok(NULL, ":"))
    if (!dlopen(p, RTLD_NOW | RTLD_GLOBAL)) fprintf(stderr, "preload %s: %s\n", p, dlerror());
}

static double now_ns(void) {
  struct timespec t;
  clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
  return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}

static int load(const char *path, fix_t *f) {
  FILE *fp = fopen(path, "rb");
  uint32_t h[4];
  if (!fp || fread(h, 4, 4, fp) != 4) return -1;
  f->n = h[0]; f->pklen = h[1]; f->smax = h[2]; f->mlen = h[3];
  f->rec = (size_t)f->pklen + f->mlen + 4 + f->smax;
  f->buf = malloc(f->rec * f->n);
  if (!f->buf || fread(f->buf, f->rec, f->n, fp) != f->n) return -1;
  fclose(fp);
  return 0;
}

static int oqs_one(const fix_t *f, uint32_t i, int flip) {
  const uint8_t *pk = f->buf + f->rec * i, *m = pk + f->pklen, *s = m + f->mlen + 4;
  uint32_t sl;
  uint8_t mm[64];
  memcpy(&sl, m + f->mlen, 4);
  if (!flip) return oqs_verify(f->alg, m, f->mlen, s, sl, pk);
  memcpy(mm, m, f->mlen);
  mm[0] ^= 1;
  return oqs_verify(f->alg, mm, f->mlen, s, sl, pk);
}

static double oqs_pass(const fix_t *f, int reps, int *bad) {
  double t0 = now_ns();
  for (int r = 0; r < reps; r++)
    for (uint32_t i = 0; i < f->n; i++)
      if (oqs_one(f, i, 0) != 0) (*bad)++;
  return (now_ns() - t0) / ((double)reps * f->n);
}

static double secp_pass(int reps, int *bad) {
  double t0 = now_ns();
  for (int r = 0; r < reps; r++)
    for (int i = 0; i < 256; i++)
      if (s_verify(s_ctx, s_sig[i], s_msg[i], 32, s_pub[i]) != 1) (*bad)++;
  return (now_ns() - t0) / ((double)reps * 256);
}

static int precheck(const fix_t *f, int *bad, int *rej) {
  for (uint32_t i = 0; i < f->n; i++) {
    if (oqs_one(f, i, 0) != 0) (*bad)++;
    if (oqs_one(f, i, 1) != 0) (*rej)++;
  }
  return (int)f->n;
}

static int secp_setup(const char *lib, int *bad, int *rej) {
  void *h = dlopen(lib, RTLD_NOW | RTLD_LOCAL);
  if (!h) { fprintf(stderr, "%s", dlerror()); return -1; }
  ctx_create_t cc = (ctx_create_t)dlsym(h, "secp256k1_context_create");
  kp_create_t kc = (kp_create_t)dlsym(h, "secp256k1_keypair_create");
  kp_xonly_t kx = (kp_xonly_t)dlsym(h, "secp256k1_keypair_xonly_pub");
  sign32_t sg = (sign32_t)dlsym(h, "secp256k1_schnorrsig_sign32");
  s_verify = (sverify_t)dlsym(h, "secp256k1_schnorrsig_verify");
  if (!cc || !kc || !kx || !sg || !s_verify) { fprintf(stderr, "missing schnorrsig/extrakeys symbols"); return -2; }
  s_ctx = cc(0x0301);
  for (int i = 0; i < 256; i++) {
    unsigned char sk[32] = {0}, kp[96], aux[32] = {0};
    int parity;
    sk[0] = 0x11; sk[31] = (unsigned char)(i + 1); sk[30] = (unsigned char)(i == 255);
    for (int k = 0; k < 32; k++) s_msg[i][k] = (unsigned char)(i * 31 + k);
    if (!kc(s_ctx, kp, sk) || !kx(s_ctx, s_pub[i], &parity, kp) || !sg(s_ctx, s_sig[i], s_msg[i], kp, aux)) return -3;
    if (s_verify(s_ctx, s_sig[i], s_msg[i], 32, s_pub[i]) != 1) (*bad)++;
    s_msg[i][0] ^= 1;
    if (s_verify(s_ctx, s_sig[i], s_msg[i], 32, s_pub[i]) != 1) (*rej)++;
    s_msg[i][0] ^= 1;
  }
  return 0;
}

int main(int argc, char **argv) {
  if (argc < 10) return 1;
  preload();
  if (!once_ran) return 8;
  void *h = dlopen(argv[2], RTLD_NOW | RTLD_LOCAL);
  if (!h) { fprintf(stderr, "%s", dlerror()); return 2; }
  sig_new_t nw = (sig_new_t)dlsym(h, "OQS_SIG_new");
  oqs_verify = (sig_verify_t)dlsym(h, "OQS_SIG_verify");
  if (!nw || !oqs_verify) return 3;
  fix_t a = {0}, c = {0};
  if (load(argv[4], &a)) return 4;
  a.alg = nw(argv[3]);
  if (!a.alg) return 5;
  int samples = atoi(argv[7]), ar = atoi(argv[8]), cr = atoi(argv[9]);
  int bad = 0, rej = 0, tb = 0, secp = strcmp(argv[1], "secp") == 0;
  int total = precheck(&a, &bad, &rej);
  if (secp) {
    int rc = secp_setup(argv[5], &bad, &rej);
    if (rc) return 10 - rc;
    total += 256;
  } else {
    if (load(argv[6], &c)) return 6;
    c.alg = nw(argv[5]);
    if (!c.alg) return 7;
    total += precheck(&c, &bad, &rej);
  }
  printf("P %d %d %d", bad, rej, total); putchar(10);
  for (int s = -1; s < samples; s++) {
    double ta, tc;
    if (s & 1) { tc = secp ? secp_pass(cr, &tb) : oqs_pass(&c, cr, &tb); ta = oqs_pass(&a, ar, &tb); }
    else { ta = oqs_pass(&a, ar, &tb); tc = secp ? secp_pass(cr, &tb) : oqs_pass(&c, cr, &tb); }
    if (s >= 0) { printf("S %.1f %.1f", ta, tc); putchar(10); }
  }
  printf("T %d", tb); putchar(10);
  return 0;
}
'''


def resolve(names):
    enabled = set(oqs.get_enabled_sig_mechanisms())
    for n in names:
        if n in enabled:
            return n
    return None


def mapped_libs():
    out = []
    try:
        with open('/proc/self/maps') as fh:
            for line in fh:
                parts = line.split()
                if len(parts) < 6:
                    continue
                path = parts[-1]
                if '.so' in path and os.path.exists(path) and path not in out:
                    out.append(path)
    except OSError:
        pass
    return out


def liboqs_path():
    try:
        from oqs import oqs as mod
        lib = mod.native() if hasattr(mod, 'native') else getattr(mod, '_liboqs', None)
        name = getattr(lib, '_name', None)
        if name and os.path.isabs(name) and os.path.exists(name):
            return os.path.realpath(name)
    except Exception:
        pass
    for path in mapped_libs():
        if os.path.basename(path).startswith('liboqs'):
            return path
    for pat in ('/root/_oqs/lib/liboqs.so*', '/usr/local/lib/liboqs.so*', '/usr/lib/liboqs.so*', '/workspace/**/liboqs.so*'):
        hits = sorted(glob.glob(pat, recursive=True))
        if hits:
            return os.path.realpath(hits[0])
    raise RuntimeError('liboqs shared library not found')


def preload_list():
    # Libraries the Python process (where liboqs-python works) already has mapped and that
    # liboqs may use without listing them as dependencies.
    keep = ('libpthread', 'libcrypto', 'libssl')
    return [p for p in mapped_libs() if os.path.basename(p).startswith(keep)]


def secp_candidates():
    pats = ['/usr/lib/x86_64-linux-gnu/libsecp256k1.so*', '/usr/local/lib/libsecp256k1.so*',
            '/usr/lib/libsecp256k1.so*', '/usr/local/lib64/libsecp256k1.so*', '/opt/*/lib/libsecp256k1.so*',
            '/workspace/sitoshi/tools/*/lib/libsecp256k1.so*', '/workspace/sitoshi/tools/*/.libs/libsecp256k1.so*',
            '/workspace/sitoshi/tools/*/src/secp256k1/.libs/libsecp256k1.so*']
    for p in sys.path:
        if p and os.path.isdir(p):
            pats += [os.path.join(p, 'coincurve', '_libsecp256k1*.so'), os.path.join(p, 'coincurve', 'libsecp256k1*.so*'),
                     os.path.join(p, 'coincurve.libs', 'libsecp256k1*.so*'), os.path.join(p, 'secp256k1', '_libsecp256k1*.so')]
    out = []
    for pat in pats:
        for f in sorted(glob.glob(pat)):
            r = os.path.realpath(f)
            if r not in out:
                out.append(r)
    lib = ctypes.util.find_library('secp256k1')
    if lib and lib not in out:
        out.append(lib)
    return out


def make_fixtures(alg, n, path):
    recs = []
    for i in range(n):
        msg = hashlib.sha256(('R621-F1b|%s|%d' % (alg, i)).encode()).digest()
        with oqs.Signature(alg) as s:
            pk = s.generate_keypair()
            sig = s.sign(msg)
        with oqs.Signature(alg) as v:
            assert v.verify(msg, sig, pk), alg
            assert not v.verify(bytes([msg[0] ^ 1]) + msg[1:], sig, pk), alg
        recs.append((pk, msg, sig))
    pklen = len(recs[0][0])
    smax = max(len(r[2]) for r in recs)
    with open(path, 'wb') as f:
        f.write(struct.pack('<IIII', n, pklen, smax, 32))
        for pk, msg, sig in recs:
            f.write(pk)
            f.write(msg)
            f.write(struct.pack('<I', len(sig)))
            f.write(sig.ljust(smax, bytes(1)))
    return {'n': n, 'pk': pklen, 'sig_min': min(len(r[2]) for r in recs), 'sig_max': smax}


def run(binary, args, env):
    p = subprocess.run([binary] + args, capture_output=True, text=True, timeout=900, env=env)
    if p.returncode != 0:
        return None, p.returncode, p.stderr[-300:]
    out = {'pre': None, 'samples': [], 'timed_bad': None}
    for line in p.stdout.splitlines():
        f = line.split()
        if not f:
            continue
        if f[0] == 'P':
            out['pre'] = tuple(int(x) for x in f[1:])
        elif f[0] == 'S':
            out['samples'].append((float(f[1]), float(f[2])))
        elif f[0] == 'T':
            out['timed_bad'] = int(f[1])
    return out, 0, p.stderr[-300:]


def clean(out):
    return (out is not None and out['pre'] is not None and out['pre'][0] == 0
            and out['pre'][1] == out['pre'][2] and out['timed_bad'] == 0 and len(out['samples']) == SAMPLES)


def q(xs, p):
    s = sorted(xs)
    return s[max(0, math.ceil(p * len(s)) - 1)]


def block_ratio(floor_wu, w, r):
    n = BLOCK_WU // max(w, floor_wu)
    return n, n * r / H_ML


def fits(floor_wu, w, r):
    return (BLOCK_WU // max(w, floor_wu)) * r <= CAP * H_ML


def exact_floor(w, r):
    if fits(0, w, r):
        return 0
    f = max(w + 1, int(BLOCK_WU * r / (CAP * H_ML)) - 2)
    while not fits(f, w, r):
        f += 1
    return f


def formula_floor(r):
    return math.ceil(BLOCK_WU * r / (CAP * H_ML))


def z3_violation(floor_wu, w, r):
    n = z3.Int('n')
    s = z3.Solver()
    s.add(n >= 0, n * max(w, floor_wu) <= BLOCK_WU,
          n * r.numerator * CAP.denominator > CAP.numerator * H_ML * r.denominator)
    return str(s.check())


def ratios_of(out):
    return [Fraction(math.ceil(c / a * 10**6), 10**6) for a, c in out['samples']]


def analyse(label, fx, out):
    ratios = ratios_of(out)
    r50, r90, rmax = q(ratios, 0.5), q(ratios, 0.9), max(ratios)
    w_ref = fx['sig_min'] + REF_OVERHEAD
    w_first = w_ref + fx['pk'] + (3 if fx['pk'] >= 253 else 1)
    res = {'fixture': fx, 'w_ref': w_ref, 'w_first': w_first,
           'mldsa_ns_median': q([a for a, _ in out['samples']], 0.5),
           'cand_ns_median': q([c for _, c in out['samples']], 0.5),
           'ratio': {'p50': float(r50), 'p90': float(r90), 'max': float(rmax)}}
    for name, table in (('frozen', FROZEN), ('t1337_repair', T1337_REPAIR), ('t1335_native', T1335_NATIVE_ROT)):
        if label in table:
            f = table[label]
            n, br = block_ratio(f, w_ref, r90)
            res[name] = {'floor_wu': f, 'checks_per_block': n, 'block_vs_TA_p90': round(float(br), 4),
                         'block_vs_TA_p50': round(float(block_ratio(f, w_ref, r50)[1]), 4),
                         'z3_violation_p90': z3_violation(f, w_ref, r90)}
    new90, newmax = exact_floor(w_ref, r90), exact_floor(w_ref, rmax)
    res['repair'] = {'exact_floor_p90': new90, 'formula_floor_p90': formula_floor(r90),
                     'exact_floor_max': newmax, 'formula_floor_max': formula_floor(rmax),
                     'z3_violation_at_p90_floor': z3_violation(new90, w_ref, r90),
                     'z3_violation_one_below': z3_violation(new90 - 1, w_ref, r90) if new90 > w_ref + 1 else 'n/a',
                     'first_use_block_vs_TA_p90': round(float(block_ratio(new90, w_first, r90)[1]), 4)}
    return res, r90


def build(tmp):
    src, binp = os.path.join(tmp, 'bench.c'), os.path.join(tmp, 'bench')
    with open(src, 'w') as fh:
        fh.write(C_SRC)
    errs = []
    for cc in ('gcc', 'cc'):
        try:
            subprocess.run([cc] + CFLAGS + ['-o', binp, src] + LDFLAGS, check=True, capture_output=True, text=True)
            return binp
        except OSError as e:
            errs.append('%s: %r' % (cc, e))
        except subprocess.CalledProcessError as e:
            errs.append('%s: %s' % (cc, e.stderr[-400:]))
    raise RuntimeError('C build failed: ' + ' | '.join(errs))


def main():
    assert formula_floor(Fraction(1)) == 3256 and exact_floor(2658, Fraction(1)) == 3255
    tmp = tempfile.mkdtemp(prefix='r621f1b_')
    binp = build(tmp)
    oqs_lib = liboqs_path()
    preload = preload_list()
    env = dict(os.environ, R621_PRELOAD=':'.join(preload))
    names, files, fx = {}, {}, {}
    for label, (cands, n) in CANDS.items():
        alg = resolve(cands)
        if alg is None:
            continue
        names[label] = alg
        files[label] = os.path.join(tmp, label + '.bin')
        fx[label] = make_fixtures(alg, n, files[label])
    if 'ML-DSA-44' not in names:
        raise RuntimeError('ML-DSA-44 not enabled')
    cpus = sorted(os.sched_getaffinity(0))
    cpu = cpus[len(cpus) // 2]
    os.sched_setaffinity(0, {cpu})

    results, r90s, failures = {}, {}, []
    for label in CANDS:
        if label == 'ML-DSA-44' or label not in names:
            continue
        args = ['oqs', oqs_lib, names['ML-DSA-44'], files['ML-DSA-44'], names[label], files[label],
                str(SAMPLES), str(REPS['ML-DSA-44']), str(REPS[label])]
        out, rc, err = run(binp, args, env)
        if not clean(out):
            failures.append({'label': label, 'rc': rc, 'err': err, 'pre': out['pre'] if out else None,
                             'timed_bad': out['timed_bad'] if out else None})
            continue
        results[label], r90s[label] = analyse(label, fx[label], out)
        results[label]['mechanism'] = names[label]
    for label in REQUIRED:
        if label not in names:
            failures.append({'label': label, 'rc': None, 'err': 'mechanism not enabled in liboqs', 'pre': None})

    anchor_c = {'available': False, 'attempted': []}
    for lib in secp_candidates():
        args = ['secp', oqs_lib, names['ML-DSA-44'], files['ML-DSA-44'], lib, '-',
                str(SAMPLES), str(REPS['ML-DSA-44']), str(REPS['secp'])]
        out, rc, err = run(binp, args, env)
        ok = clean(out)
        anchor_c['attempted'].append({'lib': lib, 'rc': rc, 'clean': ok, 'err': err if not ok else ''})
        if not ok:
            if out is not None:  # library loaded but self-test or timing failed: integrity failure
                failures.append({'label': 'anchorC:' + lib, 'rc': rc, 'err': err, 'pre': out['pre'],
                                 'timed_bad': out['timed_bad']})
            continue
        rs = ratios_of(out)
        r_s = q(rs, 0.5)
        scale = Fraction(BIP342_CHECKS) * r_s / H_ML
        rows = {}
        for label, res in results.items():
            r90, w_ref = r90s[label], res['w_ref']
            ent = {'floor_wu_anchorC_p90': math.ceil(BLOCK_WU * r90 / (CAP * H_ML * scale))}
            if label in FROZEN:
                n = BLOCK_WU // max(w_ref, FROZEN[label])
                ent['frozen_block_vs_T_C_p90'] = round(float(n * r90 / (H_ML * scale)), 4)
            rows[label] = ent
        anchor_c.update({'available': True, 'lib': lib,
                         'schnorr_over_mldsa': {'p10': float(q(rs, 0.1)), 'p50': float(r_s), 'p90': float(q(rs, 0.9))},
                         'T_C_over_T_A_p50': round(float(scale), 4),
                         'mldsa_frozen_block_vs_T_C': round(float((BLOCK_WU // FROZEN['ML-DSA-44']) / (H_ML * scale)), 4),
                         'rows': rows})
        break
    if not anchor_c['available']:
        anchor_c['note'] = ('no loadable libsecp256k1 with schnorrsig on this host; anchor C not measured '
                            '(optional, matches R621-F1 on RunPod)')

    integrity = []
    for label, res in results.items():
        if res['repair']['z3_violation_at_p90_floor'] != 'unsat':
            integrity.append(label + ': repaired floor not z3-unsat')
    summary = {
        'frozen_violates_anchorA_p90': sorted(l for l, r in results.items() if r.get('frozen', {}).get('z3_violation_p90') == 'sat'),
        't1337_repair_violates_p90': sorted(l for l, r in results.items() if r.get('t1337_repair', {}).get('z3_violation_p90') == 'sat'),
        't1335_native_violates_p90': sorted(l for l, r in results.items() if r.get('t1335_native', {}).get('z3_violation_p90') == 'sat'),
        'repaired_floor_p90': {l: r['repair']['exact_floor_p90'] for l, r in results.items()},
        'repaired_floor_max': {l: r['repair']['exact_floor_max'] for l, r in results.items()},
        'ratio_p90': {l: r['ratio']['p90'] for l, r in results.items()},
    }
    status = 'PASS' if not failures and not integrity and all(l in results for l in REQUIRED) else 'FAIL'
    report = {'audit': 'R621-F1b', 'target': 'SIT-BIP-0002 R6.8.3 floors / R6.21 anchor',
              'liboqs': oqs_lib, 'preload': preload, 'build': CFLAGS + LDFLAGS, 'pinned_cpu': cpu,
              'samples': SAMPLES, 'mechanisms': names, 'results': results, 'anchor_c': anchor_c,
              'failures': failures, 'integrity': integrity, 'summary': summary,
              'scope': 'x86 RunPod, one pinned core, native dlopen loop, distinct key per check, ML-DSA interleaved; '
                       'no ARM64; consensus unchanged.',
              'status': status}
    print(json.dumps(report, indent=1, sort_keys=False, default=str))
    if status != 'PASS':
        why = [f['label'] + ' rc=' + str(f['rc']) for f in failures] + integrity
        print('FAIL: ' + '; '.join(why or ['required candidate missing']))
        sys.exit(1)
    fp, sl = results['Falcon-padded-512'], results['SLH-DSA-SHA2-128s']
    print('PASS: R621-F1b native rotating-key p90 ratios Falcon-padded %.3f / SLH %.3f; frozen violates=%s; '
          'T1337 repair violates=%s; repaired p90 floors Falcon-padded %d / SLH %d WU (T1337 6961 / 90592, T1335 7690); '
          'anchor C %s' % (
              fp['ratio']['p90'], sl['ratio']['p90'],
              ','.join(summary['frozen_violates_anchorA_p90']) or 'none',
              ','.join(summary['t1337_repair_violates_p90']) or 'none',
              fp['repair']['exact_floor_p90'], sl['repair']['exact_floor_p90'],
              ('T_C/T_A=%s' % anchor_c['T_C_over_T_A_p50']) if anchor_c['available'] else 'unavailable'))


if __name__ == '__main__':
    main()
