#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0002 R6.29 (Turn 1567): ML-DSA-44 key-reference charge.

R6.29 lowers an ML-DSA-44 key-reference check from 3,256 WU to max(2,658, ceil(3,256*rho))
because a validator that caches ExpandA(rho) and tr for the rest of a transaction skips that
work. Its rho comes from OpenSSL SHAKE timings multiplied by an unmeasured sigma = 0.25 and
divided by the fastest stock verify. Nobody has built a verifier that reuses the expansion.

Findings tested here
  R629-F1  The denominator is T_min, the fastest verify. A smaller T gives a smaller rho, so
           this choice lowers the charge and is not conservative.
  R629-F2  sigma is a guess. When the build exposes liboqs's own ML-DSA-44 ExpandA routine,
           this audit times it, checks its output against FIPS 204 rejection sampling done in
           hashlib, and reports the measured share of a stock verify.
  R629-F3  At 2,658 WU per reference, a block holds 1,504 reference checks. A validator
           using OQS_SIG_verify, the only public liboqs verify call, cannot reuse the
           expansion and does 1,504 / 1,228.5 = 1.224x the R6.5 cap (Z3).
  R629-F4  The 2,658 WU floor holds only while the skipped work is at least 18.32% of a verify
           at block packing. Faster Keccak (ARMv8.2 SHA3, wider SIMD) shrinks that share. The
           audit reports the Keccak speed-up k at which the floor fails, given the measured share.
'''
import glob
import hashlib
import importlib.util
import json
import math
import os
import statistics
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
R629 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_29_mldsa_reference_expansion_charge.py'
C_STOCK = 3256
REF_WEIGHT = 2658
BLOCK = 4_000_000
Q = 8380417
NFIX = 256
T0 = time.time()

C_SRC = r'''
#define _GNU_SOURCE
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <sched.h>
typedef struct OQS_SIG OQS_SIG;
extern void OQS_init(void);
extern OQS_SIG *OQS_SIG_new(const char *);
extern void OQS_SIG_free(OQS_SIG *);
extern int OQS_SIG_keypair(const OQS_SIG *, uint8_t *, uint8_t *);
extern int OQS_SIG_sign(const OQS_SIG *, uint8_t *, size_t *, const uint8_t *, size_t, const uint8_t *);
extern int OQS_SIG_verify(const OQS_SIG *, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *);
extern void OQS_randombytes(uint8_t *, size_t);
extern void EXPAND_SYM(void *, const uint8_t *);
#ifdef HAVE_SHAKE256
extern void OQS_SHA3_shake256(uint8_t *, size_t, const uint8_t *, size_t);
#endif
#define NFIX 256
#define ROUNDS 15
#define PK 1312
#define SIG 2420
#define MATB (1 << 20)
static uint8_t pks[NFIX][PK], sigs[NFIX][SIG], msgs[NFIX][32], tr[64];
static volatile uint32_t sink;
static uint64_t vs[ROUNDS], es[ROUNDS], hs[ROUNDS];
static void die(const char *w) { fprintf(stderr, "%s", w); fputc(10, stderr); exit(1); }
static uint64_t tns(void) {
    struct timespec t; clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
    return (uint64_t)t.tv_sec * 1000000000ull + (uint64_t)t.tv_nsec;
}
static void row(const char *tag, const uint64_t *x) {
    printf("%s", tag);
    for (int r = 0; r < ROUNDS; ++r) printf(" %llu", (unsigned long long)x[r]);
    fputc(10, stdout);
}
int main(int argc, char **argv) {
    if (argc < 2) die("usage");
    cpu_set_t a; CPU_ZERO(&a);
    if (sched_getaffinity(0, sizeof a, &a) != 0) die("affinity");
    int core = 0; while (core < CPU_SETSIZE && !CPU_ISSET(core, &a)) ++core;
    CPU_ZERO(&a); CPU_SET(core, &a);
    if (sched_setaffinity(0, sizeof a, &a) != 0) die("pin");
    OQS_init();
    OQS_SIG *s = OQS_SIG_new("ML-DSA-44"); if (!s) die("alg");
    uint8_t *mat = aligned_alloc(64, MATB); if (!mat) die("alloc");
    memset(mat, 0, MATB);
    static uint8_t sk[8192];
    for (int f = 0; f < NFIX; ++f) {
        if (OQS_SIG_keypair(s, pks[f], sk) != 0) die("keygen");
        OQS_randombytes(msgs[f], 32);
        size_t len = 0;
        if (OQS_SIG_sign(s, sigs[f], &len, msgs[f], 32, sk) != 0 || len != SIG) die("sign");
    }
    memset(sk, 0, sizeof sk);
    EXPAND_SYM(mat, pks[0]);
    FILE *fp = fopen(argv[1], "wb"); if (!fp) die("dump");
    fwrite(pks[0], 1, PK, fp); fwrite(mat, 1, 16 * 1024, fp); fclose(fp);
    for (int f = 0; f < NFIX; ++f) {
        if (OQS_SIG_verify(s, msgs[f], 32, sigs[f], SIG, pks[f]) != 0) die("warm");
        EXPAND_SYM(mat, pks[f]);
    }
    for (int r = 0; r < ROUNDS; ++r)
        for (int k = 0; k < 3; ++k) {
            int m = (r + k) % 3;
            uint64_t t0 = tns();
            if (m == 0) {
                int ok = 0;
                for (int f = 0; f < NFIX; ++f) ok += OQS_SIG_verify(s, msgs[f], 32, sigs[f], SIG, pks[f]) == 0;
                if (ok != NFIX) die("verify");
            } else if (m == 1) {
                for (int f = 0; f < NFIX; ++f) { EXPAND_SYM(mat, pks[f]); sink ^= mat[16 * 1024 - 1]; }
            } else {
#ifdef HAVE_SHAKE256
                for (int f = 0; f < NFIX; ++f) { OQS_SHA3_shake256(tr, 64, pks[f], PK); sink ^= tr[63]; }
#endif
            }
            uint64_t dt = tns() - t0;
            if (m == 0) vs[r] = dt; else if (m == 1) es[r] = dt; else hs[r] = dt;
        }
    printf("CORE %d", core); fputc(10, stdout);
    row("V", vs); row("E", es); row("H", hs);
#ifdef HAVE_SHAKE256
    printf("HAVE_TR 1");
#else
    printf("HAVE_TR 0");
#endif
    fputc(10, stdout);
    OQS_SIG_free(s); free(mat);
    return 0;
}
'''


def log(msg):
    print(f'[rt-r629 {time.time() - T0:6.2f}s] {msg}', file=sys.stderr, flush=True)


def load_r629():
    spec = importlib.util.spec_from_file_location('r629_draft', str(R629))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def nm_symbols(path, dynamic):
    cmd = ['nm', '--defined-only'] + (['-D'] if dynamic else []) + [path]
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
    except (FileNotFoundError, subprocess.TimeoutExpired) as exc:
        return None, str(exc)
    names = set()
    for line in r.stdout.splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[1] in ('T', 'W'):
            names.add(parts[2])
    return names, ''


def is_expand_44(name):
    low = name.lower()
    if 'row' in low:
        return False
    if 'matrix_expand' not in low and 'expand_mat' not in low:
        return False
    return any(t in low for t in ('ml_dsa_44', 'mldsa44', 'mldsa_44', 'ml_dsa44', 'dilithium2'))


def find_candidates():
    libs = []
    statics = sorted(set(glob.glob('/usr/local/lib*/liboqs.a') + glob.glob('/usr/local/lib/*/liboqs.a')
                         + glob.glob('/usr/lib/*/liboqs.a')))
    for p in statics:
        libs.append((p, 'static'))
    for p in ['/usr/local/lib/liboqs.so'] + sorted(glob.glob('/usr/lib/*/liboqs.so')):
        if os.path.exists(p):
            libs.append((p, 'dynamic'))
            break
    scanned, cands = [], []
    for path, kind in libs:
        names, err = nm_symbols(path, kind == 'dynamic')
        if names is None:
            scanned.append({'lib': path, 'kind': kind, 'error': err})
            continue
        hits = sorted(n for n in names if is_expand_44(n))
        has_shake = 'OQS_SHA3_shake256' in names
        scanned.append({'lib': path, 'kind': kind, 'defined_symbols': len(names),
                        'expand44_symbols': hits, 'shake256_exported': has_shake})
        for h in hits:
            cands.append({'lib': path, 'kind': kind, 'sym': h, 'shake256': has_shake})
    return scanned, cands


def ref_poly(rho, e):
    seed = rho + bytes([e & 3, e >> 2])
    n = 840
    while True:
        buf = hashlib.shake_128(seed).digest(n)
        out = []
        for i in range(0, n - 2, 3):
            t = buf[i] | (buf[i + 1] << 8) | ((buf[i + 2] & 0x7F) << 16)
            if t < Q:
                out.append(t)
                if len(out) == 256:
                    return out
        n *= 2


def check_dump(blob):
    if len(blob) < 1312 + 16384:
        return False, False
    rho = blob[:32]
    mat = blob[1312:1312 + 16384]
    per_ok = True
    got_all, ref_all = [], []
    for e in range(16):
        chunk = mat[1024 * e:1024 * (e + 1)]
        poly = [int.from_bytes(chunk[4 * i:4 * i + 4], 'little', signed=True) for i in range(256)]
        ref = ref_poly(rho, e)
        got_all += poly
        ref_all += ref
        if sorted(poly) != sorted(ref):
            per_ok = False
    return per_ok, sorted(got_all) == sorted(ref_all)


def run_candidate(tmp, idx, c):
    src = tmp / 'hoist.c'
    src.write_text(C_SRC)
    exe = tmp / f'hoist{idx}'
    defs = ['-DEXPAND_SYM=' + c['sym']] + (['-DHAVE_SHAKE256'] if c['shake256'] else [])
    base = ['gcc', '-O2', '-std=c11', *defs, str(src), '-I/usr/local/include']
    libdir = str(Path(c['lib']).parent)
    if c['kind'] == 'static':
        tries = [base + [c['lib'], '-lcrypto', '-lpthread', '-ldl', '-lm', '-o', str(exe)],
                 base + [c['lib'], '-lpthread', '-ldl', '-lm', '-o', str(exe)]]
    else:
        tries = [base + ['-L' + libdir, '-Wl,-rpath,' + libdir, '-loqs', '-lpthread', '-o', str(exe)]]
    built, err = False, ''
    for cmd in tries:
        r = subprocess.run(cmd, capture_output=True, text=True)
        if r.returncode == 0:
            built = True
            break
        err = r.stderr[-400:]
    if not built:
        return {'build_error': err}
    dump = tmp / f'hoist{idx}.bin'
    try:
        r = subprocess.run([str(exe), str(dump)], capture_output=True, text=True, timeout=600)
    except subprocess.TimeoutExpired:
        return {'run_error': 'timeout'}
    if r.returncode != 0:
        return {'run_error': f'rc={r.returncode} ' + r.stderr[-300:]}
    rows = {}
    for line in r.stdout.splitlines():
        p = line.split()
        if p:
            rows[p[0]] = [int(x) for x in p[1:]]
    per_ok, set_ok = check_dump(dump.read_bytes())
    return {'rows': rows, 'per_entry_match': per_ok, 'matrix_multiset_match': set_ok}


def analyse_runs(runs, avx2):
    valid = []
    for r in runs:
        rows = r.get('rows')
        if not rows or not (r.get('per_entry_match') or r.get('matrix_multiset_match')):
            continue
        V = [x / NFIX for x in rows.get('V', [])]
        E = [x / NFIX for x in rows.get('E', [])]
        H = [x / NFIX for x in rows.get('H', [])]
        if not V or not E or not (0 < min(E) < min(V)):
            continue
        rec = {'sym': r['sym'], 'lib': r['lib'], 'kind': r['kind'],
               'verify_ns': {'min': round(min(V), 1), 'median': round(statistics.median(V), 1),
                             'max': round(max(V), 1)},
               'expandA_ns': {'min': round(min(E), 1), 'median': round(statistics.median(E), 1)},
               'f_lower': min(E) / max(V),
               'f_median': statistics.median(E) / statistics.median(V)}
        if rows.get('HAVE_TR', [0])[0] == 1 and H:
            rec['tr_ns_median'] = round(statistics.median(H), 1)
            rec['f_with_tr_median'] = (statistics.median(E) + statistics.median(H)) / statistics.median(V)
        valid.append(rec)
    if not valid:
        return None, valid
    pref = [x for x in valid if ('avx2' in x['sym'].lower()) == avx2]
    return (pref or valid)[0], valid


def main():
    sha = hashlib.sha256(R629.read_bytes()).hexdigest()
    log(f'R6.29 draft sha256 {sha}')
    mod = load_r629()
    try:
        avx2 = 'avx2' in Path('/proc/cpuinfo').read_text()
    except OSError:
        avx2 = False
    with tempfile.TemporaryDirectory(prefix='sitoshi-rt629-') as td:
        tmp = Path(td)
        out, _data, err = mod.build_and_run(tmp, [])
        if out is None:
            print(json.dumps({'status': 'FAIL', 'reason': 'R6.29 harness did not run', 'error': err}, indent=1))
            sys.exit(1)
        log('F1: reran the R6.29 harness (OpenSSL backend)')
        scanned, cands = find_candidates()
        log(f'F2: {len(cands)} liboqs ML-DSA-44 ExpandA symbols found')
        runs = []
        for i, c in enumerate(cands[:8]):
            res = run_candidate(tmp, i, c)
            res.update(c)
            runs.append(res)
            name = c['sym']
            ok = 'ok' if 'rows' in res else 'error'
            log(f'F2: candidate {name} -> {ok}')

    v = [x / NFIX for x in out['verify_batch_ns']]
    e_ossl = [x / NFIX for x in out['backends'][0]['batch_ns']]
    S = 0.25 * min(e_ossl)
    T = {'min': min(v), 'median': statistics.median(v), 'max': max(v)}
    rho_at = {k: 1 - S / t for k, t in T.items()}
    f1 = {'S_openssl_min_ns': round(min(e_ossl), 1), 'sigma': 0.25,
          'verify_ns': {k: round(t, 1) for k, t in T.items()},
          'rho_by_denominator': {k: round(r, 4) for k, r in rho_at.items()},
          'c_ref_by_denominator_WU': {k: math.ceil(C_STOCK * r) for k, r in rho_at.items()},
          'assumed_saving_share': round(S / T['min'], 4),
          'r629_denominator': 'min', 'conservative_denominator': 'max'}

    fstar = 1 - REF_WEIGHT / C_STOCK
    max_refs = BLOCK // REF_WEIGHT
    f_pack = 1 - Fraction(BLOCK, C_STOCK * max_refs)
    excess = Fraction(max_refs * C_STOCK, BLOCK)

    disp, valid = analyse_runs(runs, avx2)
    rho4 = None
    if disp is None:
        status2 = 'MEASURED_INVALID' if runs else 'UNMEASURED'
        f2 = {'status': status2}
    else:
        status2 = 'MEASURED_VALID'
        fl = disp['f_lower']
        rho4 = math.ceil((1 - fl) * 10000)
        c_ref = math.ceil(C_STOCK * rho4 / 10000)
        k_break = (fl * (1 - fstar)) / (fstar * (1 - fl)) if fl > fstar else 1.0
        f2 = {'status': status2, 'dispatch_symbol': disp['sym'], 'f_lower': round(fl, 4),
              'f_median': round(disp['f_median'], 4), 'rho_upper_measured': rho4 / 10000,
              'c_ref_measured_WU': c_ref, 'floor_2658_holds_here': c_ref <= REF_WEIGHT,
              'keccak_speedup_that_breaks_floor': round(k_break, 3),
              'r629_assumed_share': f1['assumed_saving_share']}
        if 'f_with_tr_median' in disp:
            f2['f_with_tr_median'] = round(disp['f_with_tr_median'], 4)
    for rec in valid:
        for key in ('f_lower', 'f_median', 'f_with_tr_median'):
            if key in rec:
                rec[key] = round(rec[key], 4)
    log(f'F2: status {status2}')

    from z3 import Int, Real, RealVal, Solver, get_version_string

    def uncached(charge):
        a = Int('a')
        s = Solver()
        s.add(a >= 0, a * charge <= BLOCK, a * C_STOCK > BLOCK)
        return str(s.check())

    def pack_over(fr):
        a = Int('a')
        f = Real('f')
        s = Solver()
        s.add(f == RealVal(fr.numerator) / RealVal(fr.denominator), a >= 0, a * REF_WEIGHT <= BLOCK,
              (1 - f) * C_STOCK * a > BLOCK)
        return str(s.check())

    z = {'uncached_ref_2658_over_cap': uncached(REF_WEIGHT),
         'uncached_ref_3256_over_cap': uncached(C_STOCK),
         'cached_at_f_pack_over_cap': pack_over(f_pack),
         'cached_below_f_pack_over_cap': pack_over(f_pack - Fraction(1, 10 ** 6))}
    zexp = {'uncached_ref_2658_over_cap': 'sat', 'uncached_ref_3256_over_cap': 'unsat',
            'cached_at_f_pack_over_cap': 'unsat', 'cached_below_f_pack_over_cap': 'sat'}
    if rho4 is not None:
        a = Int('a')
        s = Solver()
        s.add(a >= 0, a * REF_WEIGHT <= BLOCK, a * rho4 * C_STOCK > BLOCK * 10000)
        z['measured_cached_over_cap'] = str(s.check())
        zexp['measured_cached_over_cap'] = 'sat' if max_refs * rho4 * C_STOCK > BLOCK * 10000 else 'unsat'
    log('Z3 lemmas done')

    blockers = ['R629-F3: a validator using stock OQS_SIG_verify cannot reuse ExpandA/tr and does '
                f'{float(excess):.6f}x the R6.5 cap ({max_refs} refs vs 1228.5), about '
                f'{1.2 * float(excess):.3f}x honest work; no reference verifier with expansion reuse exists']
    if status2 != 'MEASURED_VALID':
        blockers.append('R629-F2: the saving share rests on an unmeasured sigma; no direct liboqs ExpandA timing was obtained')
    elif not f2['floor_2658_holds_here']:
        blockers.append('R629-F2: measured liboqs ExpandA share is below the share the 2,658 WU floor needs')
    blockers.append('R629-F4: x86-only evidence; ARM64 NEON with and without FEAT_SHA3 and portable builds unmeasured')

    checks = {
        'r629_harness_reran': True,
        'f1_min_denominator_gives_lowest_rho': rho_at['min'] <= rho_at['median'] <= rho_at['max'],
        'f3_max_refs_1504': max_refs == 1504,
        'f3_excess_ratio_1_224256': abs(float(excess) - 1.224256) < 1e-6,
        'f2_status_reported': status2 in ('MEASURED_VALID', 'MEASURED_INVALID', 'UNMEASURED'),
        'z3_as_expected': z == zexp,
    }
    status = 'PASS' if all(checks.values()) else 'FAIL'
    res = {
        'audit': 'Red-Team R6.29-F1..F4 hoisted ML-DSA-44 expansion charge',
        'r629_sha256': sha,
        'cpu_avx2': avx2,
        'F1_denominator': f1,
        'F2_direct_expandA': f2,
        'F2_symbol_scan': scanned,
        'F2_valid_candidates': valid,
        'F2_failed_candidates': [{k: r[k] for k in r if k in ('sym', 'lib', 'kind', 'build_error', 'run_error',
                                                             'per_entry_match', 'matrix_multiset_match')}
                                 for r in runs if 'rows' not in r or not (r.get('per_entry_match') or r.get('matrix_multiset_match'))],
        'F3_block': {'max_ref_checks_at_2658': max_refs, 'max_ref_checks_at_3256': BLOCK / C_STOCK,
                     'uncached_work_over_cap': round(float(excess), 6),
                     'uncached_work_over_honest': round(1.2 * float(excess), 4)},
        'F4_floor': {'share_needed_rate': round(fstar, 5), 'share_needed_block_packing': round(float(f_pack), 5)},
        'z3': z, 'z3_expected': zexp, 'z3_version': get_version_string(),
        'blockers': blockers,
        'required_fixes_R6_29a': {
            'R-H1': 'ship a reference ML-DSA-44 verifier that caches ExpandA and tr per transaction; accept/reject must match stock liboqs on the R6.28.1 byte-sweep corpus',
            'R-H2': 'price from that verifier itself: rho = T_reuse / T_stock using the slowest reuse run over the fastest stock run, not sigma-scaled SHAKE timings',
            'R-H3': 'measure on x86-64 AVX2, x86-64 portable, ARM64 NEON with and without FEAT_SHA3; register the worst rho',
            'R-H4': 'rule text must state that a validator without expansion reuse exceeds the block budget by 22.4%, so Core must ship the reuse path as consensus-critical code; otherwise keep 3,256 WU',
            'R-H5': 'use T_max or p90 as the denominator, not T_min',
        },
        'scope': 'single RunPod x86 liboqs build; direct ExpandA timing only if the build exposes the internal symbol; tr and t1 NTT savings excluded from the verdict share (conservative); a reuse table may be cache-cold, which is not modeled',
        'checks': checks,
        'status': status,
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(res, indent=1))
    rho_txt = ' / '.join(str(f1['rho_by_denominator'][k]) for k in ('min', 'median', 'max'))
    f2_txt = status2 if disp is None else status2 + ' f_lower ' + str(f2['f_lower']) + ' k_break ' + str(f2['keccak_speedup_that_breaks_floor'])
    print(f'{status}: F1 rho(min/med/max T) {rho_txt}; F2 {f2_txt}; F3 uncached {float(excess):.6f}x cap; floor needs {float(f_pack):.5f}')
    sys.exit(0 if status == 'PASS' else 1)


if __name__ == '__main__':
    main()
