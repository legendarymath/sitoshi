#!/usr/bin/env python3
"""FN-DSA-H3: consistent variable-time HashToPoint model for the Falcon-512 charge.

FN-DSA-H2 (T2030) returned H2_NATIVE_REPRICE_FALCON_TO_1547_WU_1468_INSUFFICIENT with
delta = (b_max - E[B]) * t_blk / t_v = 1.4075 * 1719.0 / 34386.2 = 7.04%.
Those two numbers come from two different verifiers:
  t_blk 1,719 ns  is H2's own rolled-loop reference Keccak (index loops with % 5, -O2),
  t_v  34,386 ns  is liboqs OQS_SIG_verify, which runs liboqs's own (much faster) Keccak.
A verifier that really used the slow Keccak would also pay it on every honest block, so
its t_v would be larger and its relative delta smaller. And liboqs's verify itself showed
no block-count dependence in H1 (-6.1 +/- 13.7 ns) or H2 (+35.5 +/- 15.7 ns).

H3 measures everything on one consistent basis:
  1. 240 native liboqs verifies over messages of 32..576 bytes. The absorb-permutation
     count A = floor((40 + len)/136) moves 0..4, the squeeze count B is 8 or 9. OLS
     t = b0 + bA*A + bB*B gives bA = liboqs's Keccak permutation cost *inside verify*
     and bB = liboqs's marginal cost per squeezed block.
  2. Keccak-f[1600] permutation cost for H2's exact rolled code and for a Core-style
     fully unrolled lane-variable Keccak (generated from the FIPS 202 offset recurrence),
     both generic -O2, both checked byte-for-byte against hashlib SHAKE256.
  3. OpenSSL SHAKE256 per-block cost via hashlib squeeze slope (call overhead cancels).
Model for a variable-time verifier V_k = liboqs verify with its HashToPoint replaced by
a vartime one at Keccak cost k per permutation (32-byte sighash, A = 0):
  honest T(k) = t_v - h_lib + E[B]*k,  h_lib <= 12*bA (ct HashToPoint squeezes 11 blocks)
  delta(k)   = (b_max - E[B]) * k / T(k)
Using the h_lib upper bound minimises T(k), so delta(k) is conservative.
The binding row is max(delta(portable unrolled -O2), liboqs bB + 3 se). Rolled-reference
and OpenSSL rows are reported, plus k_max = the slowest Keccak 1,468 WU absorbs.

Exit 0 iff all sanity checks pass; the verdict is printed either way.
0 consensus bytes. No new rule.
"""
RECEIPT_KIND = 'AUDIT_NO_RULE'

import os, sys, json, time, math, random, struct, subprocess, tempfile, shutil, statistics, hashlib
import importlib.util

T0 = time.time()


def log(*a):
    print('[rt-fndsa-h3 %6.2fs]' % (time.time() - T0), *a, file=sys.stderr, flush=True)


HERE = os.path.dirname(os.path.abspath(__file__))
H2_PATH = os.path.join(HERE, 'fn_dsa_512_h2_native_hash_to_point_block_cost_audit.py')


def load_h2():
    spec = importlib.util.spec_from_file_location('fn_dsa_h2_mod', H2_PATH)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


H2 = load_h2()
ALG = H2.ALG
RATE, NONCE = 136, 40
MSG_LENS = [32, 168, 304, 440, 576]
MMAX = 576
PER_LEN = int(os.environ.get('H3_PER_LEN', '48'))
REPS = int(os.environ.get('H3_REPS', '100'))
ROUNDS = int(os.environ.get('H3_ROUNDS', '9'))
H_LIB_BLOCKS_MAX = 12
C_NOW, C_FROZEN = 1446, 1468
H2_T2030 = {'t_v_ns': 34386.2, 't_blk_ns': 1719.0, 'delta': 0.07036, 'reprice_wu': 1547,
            'diff_b9_b8_ns': 35.5, 'se_ns': 15.7}
H1_T2027 = {'diff_b9_b8_ns': -6.1, 'se_ns': 13.7}

C_HEAD = r'''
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
static volatile uint64_t sink;
'''

C_MAIN = r'''
typedef void (*perm_t)(uint64_t *);
static void shake256_p(perm_t P, uint8_t *out, size_t outlen, const uint8_t *in, size_t inlen) {
  uint64_t st[25];
  uint8_t *sb = (uint8_t *)st;
  size_t i;
  memset(st, 0, sizeof st);
  while (inlen >= 136) {
    for (i = 0; i < 136; i++) sb[i] ^= in[i];
    P(st);
    in += 136;
    inlen -= 136;
  }
  for (i = 0; i < inlen; i++) sb[i] ^= in[i];
  sb[inlen] ^= 0x1F;
  sb[135] ^= 0x80;
  P(st);
  while (outlen) {
    size_t n = outlen < 136 ? outlen : 136;
    memcpy(out, sb, n);
    out += n;
    outlen -= n;
    if (outlen) P(st);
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
#define MMAX 576
int main(int argc, char **argv) {
  if (argc < 5) return 2;
  int reps = atoi(argv[2]), rounds = atoi(argv[3]);
  FILE *f = fopen(argv[1], "rb");
  if (!f) return 3;
  uint32_t hdr[3];
  if (fread(hdr, sizeof(uint32_t), 3, f) != 3) return 3;
  uint32_t n = hdr[0], pkl = hdr[1], sl = hdr[2];
  uint8_t *pk = (uint8_t *)malloc((size_t)n * pkl);
  uint8_t *m = (uint8_t *)malloc((size_t)n * MMAX);
  uint8_t *s = (uint8_t *)malloc((size_t)n * sl);
  uint32_t *ml = (uint32_t *)malloc(sizeof(uint32_t) * n);
  for (uint32_t i = 0; i < n; i++) {
    if (fread(ml + i, sizeof(uint32_t), 1, f) != 1) return 3;
    if (fread(pk + (size_t)i * pkl, 1, pkl, f) != pkl) return 3;
    if (fread(m + (size_t)i * MMAX, 1, MMAX, f) != MMAX) return 3;
    if (fread(s + (size_t)i * sl, 1, sl, f) != sl) return 3;
    if (ml[i] > MMAX) return 3;
  }
  fclose(f);
  OQS_SIG *sg = OQS_SIG_new(argv[4]);
  if (!sg) return 4;
  for (uint32_t i = 0; i < n; i++)
    if (OQS_SIG_verify(sg, m + (size_t)i * MMAX, ml[i], s + (size_t)i * sl, sl, pk + (size_t)i * pkl) != 0) {
      printf("BAD %u\n", i);
      return 5;
    }
  {
    uint8_t *tmp = (uint8_t *)malloc(sl);
    memcpy(tmp, s, sl);
    tmp[sl / 2] ^= 1;
    printf("NEG %d\n", OQS_SIG_verify(sg, m, ml[0], tmp, sl, pk) != 0);
    free(tmp);
  }
  double *t = (double *)malloc(sizeof(double) * (size_t)n * rounds);
  double *w = (double *)malloc(sizeof(double) * (size_t)(rounds + 8));
  for (int r = 0; r < rounds; r++)
    for (uint32_t j = 0; j < n; j++) {
      uint32_t i = (j + (uint32_t)r * 37u) % n;
      int acc = 0;
      uint64_t a = now_ns();
      for (int k = 0; k < reps; k++)
        acc += OQS_SIG_verify(sg, m + (size_t)i * MMAX, ml[i], s + (size_t)i * sl, sl, pk + (size_t)i * pkl);
      uint64_t b = now_ns();
      sink += (uint64_t)acc;
      t[(size_t)i * rounds + r] = (double)(b - a) / reps;
    }
  for (uint32_t i = 0; i < n; i++) {
    memcpy(w, t + (size_t)i * rounds, sizeof(double) * rounds);
    printf("V %u %.3f\n", i, med(w, rounds));
  }
  {
    uint8_t in[72], out[136 * 11];
    for (int i = 0; i < 72; i++) in[i] = (uint8_t)i;
    shake256_p(keccakf, out, 136 * 11, in, 72);
    printf("R ");
    for (int i = 0; i < 136 * 11; i++) printf("%02x", out[i]);
    printf("\n");
    memset(out, 0, sizeof out);
    shake256_p(keccakf_unrolled, out, 136 * 11, in, 72);
    printf("U ");
    for (int i = 0; i < 136 * 11; i++) printf("%02x", out[i]);
    printf("\n");
  }
  {
    uint64_t st[25];
    memset(st, 0, sizeof st);
    st[0] = 1;
    int kr = reps * 200;
    double *wr = (double *)malloc(sizeof(double) * rounds);
    double *wu = (double *)malloc(sizeof(double) * rounds);
    for (int r = 0; r < rounds; r++) {
      uint64_t a = now_ns();
      for (int k = 0; k < kr; k++) keccakf(st);
      uint64_t b = now_ns();
      wr[r] = (double)(b - a) / kr;
      a = now_ns();
      for (int k = 0; k < kr; k++) keccakf_unrolled(st);
      b = now_ns();
      wu[r] = (double)(b - a) / kr;
    }
    sink += st[0];
    printf("KR %.3f\n", med(wr, rounds));
    printf("KU %.3f\n", med(wu, rounds));
  }
  OQS_SIG_free(sg);
  return 0;
}
'''


def rolled_src():
    s = H2.C_SRC
    a = s.index('static const uint64_t RC[24]')
    b = s.index('static void shake256_ref')
    return s[a:b]


def gen_unrolled():
    rot = [[0] * 5 for _ in range(5)]
    x, y = 1, 0
    for t in range(24):
        rot[x][y] = ((t + 1) * (t + 2) // 2) % 64
        x, y = y, (2 * x + 3 * y) % 5
    L = ['static void keccakf_unrolled(uint64_t s[25]) {',
         '  uint64_t ' + ', '.join('a%d = s[%d]' % (i, i) for i in range(25)) + ';',
         '  uint64_t c0, c1, c2, c3, c4, d0, d1, d2, d3, d4, ' + ', '.join('b%d' % i for i in range(25)) + ';',
         '  for (int r = 0; r < 24; r++) {']
    for xx in range(5):
        L.append('    c%d = a%d ^ a%d ^ a%d ^ a%d ^ a%d;' % (xx, xx, xx + 5, xx + 10, xx + 15, xx + 20))
    for xx in range(5):
        L.append('    d%d = c%d ^ ROTL64(c%d, 1);' % (xx, (xx + 4) % 5, (xx + 1) % 5))
    for xx in range(5):
        for yy in range(5):
            src = 'a%d ^ d%d' % (xx + 5 * yy, xx)
            dst = yy + 5 * ((2 * xx + 3 * yy) % 5)
            r = rot[xx][yy]
            if r == 0:
                L.append('    b%d = %s;' % (dst, src))
            else:
                L.append('    b%d = ROTL64((%s), %d);' % (dst, src, r))
    for yy in range(5):
        for xx in range(5):
            L.append('    a%d = b%d ^ (~b%d & b%d);' % (xx + 5 * yy, xx + 5 * yy, (xx + 1) % 5 + 5 * yy,
                                                    (xx + 2) % 5 + 5 * yy))
    L.append('    a0 ^= RC[r];')
    L.append('  }')
    L.append('  ' + ' '.join('s[%d] = a%d;' % (i, i) for i in range(25)))
    L.append('}')
    return '\n'.join(L) + '\n'


def gen_records():
    import oqs
    rng = random.Random(20261207)
    signers = [oqs.Signature(ALG) for _ in range(4)]
    pks = [bytes(s.generate_keypair()) for s in signers]
    rows, ok = [], True
    for L in MSG_LENS:
        for j in range(PER_LEN):
            k = j % 4
            msg = bytes(rng.getrandbits(8) for _ in range(L))
            sig = bytes(signers[k].sign(msg))
            if len(sig) != H2.SIG_LEN or sig[0] != 0x39 or len(pks[k]) != H2.PK_LEN:
                ok = False
                continue
            rows.append({'L': L, 'A': (NONCE + L) // RATE, 'B': H2.h2p_blocks(sig[1:41], msg),
                         'pk': pks[k], 'msg': msg, 'sig': sig})
    return rows, ok


def build_and_run(lib, rows):
    tmp = tempfile.mkdtemp(prefix='fndsa_h3_')
    rec = os.path.join(tmp, 'recs.bin')
    with open(rec, 'wb') as f:
        f.write(struct.pack('<3I', len(rows), H2.PK_LEN, H2.SIG_LEN))
        for r in rows:
            f.write(struct.pack('<I', r['L']) + r['pk'] + r['msg'].ljust(MMAX, b'\0') + r['sig'])
    src, exe = os.path.join(tmp, 'h3.c'), os.path.join(tmp, 'h3')
    with open(src, 'w') as f:
        f.write(C_HEAD + rolled_src() + gen_unrolled() + C_MAIN)
    cc = next((shutil.which(x) for x in ('gcc', 'cc', 'clang') if shutil.which(x)), None)
    if cc is None:
        return {'ok': False, 'err': 'no C compiler'}
    exe_ok, extra_used, last_err = False, None, ''
    for extra in H2.LINK_VARIANTS:
        cmd = [cc, '-O2', '-o', exe, src, lib, '-Wl,-rpath,' + os.path.dirname(lib)] + extra
        cp = subprocess.run(cmd, capture_output=True, text=True)
        if cp.returncode == 0:
            exe_ok, extra_used = True, extra
            break
        last_err = cp.stderr[-400:]
    if not exe_ok:
        return {'ok': False, 'err': 'compile failed: ' + last_err}
    log('harness built with', cc, '-O2 extra', extra_used)
    env = dict(os.environ)
    env['LD_LIBRARY_PATH'] = os.path.dirname(lib) + (':' + env['LD_LIBRARY_PATH'] if env.get('LD_LIBRARY_PATH') else '')
    t = time.time()
    pr = subprocess.run([exe, rec, str(REPS), str(ROUNDS), ALG], capture_output=True, text=True, timeout=1800, env=env)
    res = {'ok': pr.returncode == 0, 'rc': pr.returncode, 'secs': round(time.time() - t, 2), 'cc': cc,
           'link_extra': extra_used, 'V': {}, 'R': None, 'U': None, 'KR': None, 'KU': None, 'NEG': None,
           'BAD': [], 'err': pr.stderr[-400:]}
    for line in pr.stdout.splitlines():
        p = line.split()
        if not p:
            continue
        if p[0] == 'V':
            res['V'][int(p[1])] = float(p[2])
        elif p[0] in ('R', 'U'):
            res[p[0]] = p[1]
        elif p[0] in ('KR', 'KU'):
            res[p[0]] = float(p[1])
        elif p[0] == 'NEG':
            res['NEG'] = int(p[1])
        elif p[0] == 'BAD':
            res['BAD'].append(int(p[1]))
    return res


def ossl_slope():
    data = bytes(range(72))
    ns = [16, 64, 256, 1024]
    meds = []
    for n in ns:
        reps = max(5, 8192 // n)
        ts = []
        for _ in range(15):
            t = time.perf_counter_ns()
            for _ in range(reps):
                hashlib.shake_256(data).digest(RATE * n)
            ts.append((time.perf_counter_ns() - t) / reps)
        meds.append(statistics.median(ts))
    return H2.linfit(ns, meds)


def ols(rows, V):
    import numpy as np
    X = np.array([[1.0, r['A'], r['B']] for r in rows])
    y = np.array([V[i] for i in range(len(rows))])
    beta, *_ = np.linalg.lstsq(X, y, rcond=None)
    res = y - X @ beta
    dof = len(rows) - 3
    s2 = float(res @ res) / dof
    cov = s2 * np.linalg.inv(X.T @ X)
    se = [math.sqrt(max(0.0, float(cov[i, i]))) for i in range(3)]
    yc = y - y.mean()
    r2 = 1 - float(res @ res) / float(yc @ yc) if float(yc @ yc) > 0 else 0.0
    return [float(b) for b in beta], se, r2, math.sqrt(s2)


def main():
    checks = {}
    out = {'audit': 'FN-DSA-H3 consistent vartime HashToPoint model', 'receipt_kind': RECEIPT_KIND,
           'note': '0 consensus bytes. No new rule.', 'h2_t2030': H2_T2030, 'h1_t2027': H1_T2027}
    cd, pmf, e_b, tail10, tail11 = H2.exact_dist()
    E = float(e_b)
    p8 = float(pmf[8])
    l10 = H2.flog2(tail10)
    b_max = 10 if l10 >= H2.GRIND_LOG2_FEASIBLE else 9
    checks['C1_exact_matches_h2'] = abs(p8 - H2.P8_H1) < 1e-12 and round(l10, 2) == H2.H1_LOG2_TAIL10
    log('E[B] %.9f log2P(B>=10) %.3f b_max %d' % (E, l10, b_max))

    rows, fmt_ok = gen_records()
    out['records'] = {'n': len(rows), 'per_len': PER_LEN, 'msg_lens': MSG_LENS, 'format_ok': fmt_ok,
                      'A_counts': {str(a): sum(1 for r in rows if r['A'] == a) for a in range(5)},
                      'B_counts': {str(b): sum(1 for r in rows if r['B'] == b) for b in (8, 9, 10)}}
    log('records', out['records'])

    lib, _ = H2.find_lib()
    if lib is None:
        out['verdict'] = 'H3_NO_NATIVE_MEASUREMENT'
        print(json.dumps(out, indent=1, default=str))
        print('FAIL: FN-DSA-H3 | liboqs not found')
        return 1
    res = build_and_run(lib, rows)
    out['harness'] = {k: res.get(k) for k in ('ok', 'rc', 'secs', 'cc', 'link_extra', 'NEG', 'BAD', 'KR', 'KU', 'err')}
    if not res.get('ok'):
        out['verdict'] = 'H3_NO_NATIVE_MEASUREMENT'
        print(json.dumps(out, indent=1, default=str))
        print('FAIL: FN-DSA-H3 | harness failed: %s' % res.get('err'))
        return 1
    V = res['V']
    checks['C2_native_verify_all_neg'] = fmt_ok and not res['BAD'] and res['NEG'] == 1 and len(V) == len(rows)
    ref = hashlib.shake_256(bytes(range(72))).digest(RATE * 11).hex()
    checks['C3_impls_match_hashlib'] = res['R'] == ref and res['U'] == ref
    KR, KU = res['KR'] or 0.0, res['KU'] or 0.0

    beta, se, r2, sres = ols(rows, V)
    k_abs, se_abs = beta[1], se[1]
    k_sq, se_sq = beta[2], se[2]
    t_v = beta[0] + k_sq * E
    log('OLS b0 %.1f bA %.2f (se %.2f) bB %.2f (se %.2f) R2 %.4f resid sd %.1f | t_v(32B) %.1f'
        % (beta[0], k_abs, se_abs, k_sq, se_sq, r2, sres, t_v))
    checks['C4_absorb_slope_resolved'] = k_abs > 0 and k_abs > 5 * se_abs
    checks['C5_fit_r2'] = r2 >= 0.5

    k_ossl, _, r2_ossl = ossl_slope()
    checks['C6_hashlib_linear'] = r2_ossl >= 0.99 and k_ossl > 0
    log('keccak ns/perm: liboqs-in-verify %.1f | openssl %.1f (R2 %.5f) | unrolled-O2 %.1f | rolled-O2(H2) %.1f'
        % (k_abs, k_ossl, r2_ossl, KU, KR))

    xe = b_max - E
    h_max = H_LIB_BLOCKS_MAX * k_abs
    base = t_v - h_max
    s1446, s1468 = H2.slack_at(C_NOW), H2.slack_at(C_FROZEN)

    def delta(k):
        return xe * k / (base + E * k)

    den1468, den1446 = xe - s1468 * E, xe - s1446 * E
    checks['C7_model_well_posed'] = base > 0 and den1468 > 0 and den1446 > 0
    k_max_1468 = s1468 * base / den1468 if den1468 > 0 else None
    k_max_1446 = s1446 * base / den1446 if den1446 > 0 else None
    delta_lib_ub = max(0.0, k_sq + 3 * se_sq) * xe / t_v
    lib_block_indep = (k_sq + 3 * se_sq) < 0.5 * k_abs

    impl = {}
    for name, k in [('liboqs_keccak_vartime_h2p', k_abs), ('openssl_shake', k_ossl),
                    ('portable_unrolled_O2_core_style', KU), ('rolled_reference_O2_h2', KR)]:
        d = delta(k)
        impl[name] = {'k_ns': round(k, 2), 'honest_T_ns': round(base + E * k, 1), 'delta': d,
                      'covers_1446': d <= s1446, 'covers_1468': d <= s1468, 'reprice_wu': H2.reprice(d)}
    h2_formula_today = xe * KR / t_v
    binding = max(impl['portable_unrolled_O2_core_style']['delta'], delta_lib_ub)
    c_bind = H2.reprice(binding)
    covers = binding <= s1468
    d_rolled = impl['rolled_reference_O2_h2']['delta']
    z = {'Z1_binding_breach_at_1468': H2.z3_breach(C_FROZEN, binding),
         'Z2_binding_breach_at_reprice_%d' % c_bind: H2.z3_breach(c_bind, binding),
         'Z3_rolled_breach_at_1468': H2.z3_breach(C_FROZEN, d_rolled)}
    checks['C8_z3_agrees'] = ((z['Z1_binding_breach_at_1468'] == 'unsat') == covers
                              and z['Z2_binding_breach_at_reprice_%d' % c_bind] == 'unsat'
                              and (z['Z3_rolled_breach_at_1468'] == 'unsat') == (d_rolled <= s1468))

    if covers:
        verdict = 'H3_1468_COVERS_PORTABLE_KECCAK_H2_1547_WITHDRAWN'
        if d_rolled > s1468:
            verdict += '_ROLLED_KECCAK_EXCEEDS_KMAX'
    else:
        verdict = 'H3_REPRICE_FALCON_TO_%d_WU' % c_bind

    out['native'] = {'ols': {'b0': beta[0], 'bA_keccak_in_verify_ns': k_abs, 'se_bA': se_abs,
                             'bB_squeeze_marginal_ns': k_sq, 'se_bB': se_sq, 'r2': r2, 'resid_sd_ns': sres},
                     't_v_32B_ns': t_v, 'liboqs_h2p_block_independent': lib_block_indep,
                     'keccak_ns': {'liboqs_in_verify': k_abs, 'openssl': k_ossl, 'openssl_r2': r2_ossl,
                                   'unrolled_O2': KU, 'rolled_O2_h2': KR}}
    out['model'] = {'b_max': b_max, 'E_B': E, 'extra_blocks': xe, 'h_lib_max_ns': h_max,
                    'h_lib_blocks_max': H_LIB_BLOCKS_MAX, 'base_ns': base,
                    'slack_1446': s1446, 'slack_1468': s1468,
                    'k_max_ns_1468': k_max_1468, 'k_max_ns_1446': k_max_1446,
                    'delta_liboqs_ub_3se': delta_lib_ub, 'impl_rows': impl,
                    'h2_inconsistent_formula_today': h2_formula_today,
                    'binding_delta': binding, 'binding_reprice_wu': c_bind, 'frozen_1468_covers': covers}
    out['z3'] = z
    out['verdict'] = verdict
    out['scope'] = ['x86-64 server core only; ARM64 not timed',
                    'binding row = portable unrolled -O2 Keccak (Core builds generic -O2) or liboqs bB+3se',
                    'h_lib bounded by 12 liboqs permutations (ct HashToPoint squeezes 11 blocks)',
                    'rolled-loop and other slow Keccaks above k_max are reported, not priced',
                    'B=10 grindable at per-sig prob >= 2^-64 (H1 threat model)']
    fails = [k for k, v in checks.items() if not v]
    out['checks'] = checks
    out['fails'] = fails
    out['runtime_s'] = round(time.time() - T0, 2)
    print(json.dumps(out, indent=1, default=str))
    print('%s: FN-DSA-H3 | %s | t_v %.0f ns | keccak liboqs %.0f ossl %.0f unrolled %.0f rolled %.0f ns | '
          'bB %+.1f se %.1f | delta unrolled %.4f%% rolled %.4f%% lib_ub %.4f%% | slack1468 %.4f%% k_max %.0f ns | '
          'H2 formula %.4f%% | reprice %d | failed %s'
          % ('PASS' if not fails else 'FAIL', verdict, t_v, k_abs, k_ossl, KU, KR, k_sq, se_sq,
             100 * impl['portable_unrolled_O2_core_style']['delta'], 100 * d_rolled, 100 * delta_lib_ub,
             100 * s1468, k_max_1468 or -1, 100 * h2_formula_today, c_bind, fails))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())
