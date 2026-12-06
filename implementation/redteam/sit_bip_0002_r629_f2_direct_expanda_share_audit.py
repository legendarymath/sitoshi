#!/usr/bin/env python3
# Red-Team R6.29-F2 (Turn 1580): direct ML-DSA-44 ExpandA + tr share of one liboqs verify.
#
# Turn 1575 left R629-F2 UNMEASURED. liboqs exports no ExpandA symbol, and R6.29's
# 39.8% saving came from OpenSSL SHAKE timings scaled by an unmeasured sigma = 0.25.
# This audit rebuilds FIPS 204 ExpandA (RejNTTPoly over rho||s||r) and tr = H(pk, 64).
# Keccak comes from liboqs's OQS_SHA3_shake128_x4 / shake128 / shake256 when the
# installed liboqs exports them. They are bound as weak symbols, because current liboqs
# installs no oqs/sha3.h and may not export every OQS_SHA3_* call. Any missing primitive
# falls back to OpenSSL EVP SHAKE, and the provider used is reported and raised as a
# blocker. Every matrix byte and tr is checked against hashlib, and the result is timed
# against OQS_SIG_verify on the same pinned core. The skippable share is compared with the
# 18.318% that 1,504 refs at 2,658 WU need to stay within the 1,228.5 stock-verify cap.
# Conservative share = p10(skip) / p90(verify), per R-H5.
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from math import ceil
from pathlib import Path

import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/sit_bip_0002_r6_29_mldsa_reference_expansion_charge.py'
BLOCK = 4_000_000
FLOOR_STOCK = 3256
FLOOR_REF = 2658
CAP_UNITS = Fraction(BLOCK, FLOOR_STOCK)
N_REFS = BLOCK // FLOOR_REF
S_MIN = 1 - CAP_UNITS / N_REFS
Q = 8380417
KEYS = 256
ROUNDS = 31
PROVIDERS = {0: 'none', 1: 'liboqs', 2: 'openssl'}

C_SRC = r'''
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <oqs/oqs.h>
#ifdef USE_OPENSSL
#include <openssl/evp.h>
#include <openssl/opensslv.h>
#endif

/* liboqs no longer installs oqs/sha3.h and need not export every OQS_SHA3_* call.
   Weak references link either way; a NULL address means the symbol is absent. */
extern void OQS_SHA3_shake128(uint8_t *out, size_t outlen, const uint8_t *in, size_t inlen) __attribute__((weak));
extern void OQS_SHA3_shake256(uint8_t *out, size_t outlen, const uint8_t *in, size_t inlen) __attribute__((weak));
extern void OQS_SHA3_shake128_x4(uint8_t *o0, uint8_t *o1, uint8_t *o2, uint8_t *o3, size_t outlen, const uint8_t *i0, const uint8_t *i1, const uint8_t *i2, const uint8_t *i3, size_t inlen) __attribute__((weak));

#ifdef USE_OPENSSL
#define HAVE_OSSL 1
static EVP_MD_CTX *xctx;
static const EVP_MD *md128, *md256;
static void ossl_init(void) {
#if defined(OPENSSL_VERSION_MAJOR) && OPENSSL_VERSION_MAJOR >= 3
    md128 = EVP_MD_fetch(NULL, "SHAKE128", NULL);
    md256 = EVP_MD_fetch(NULL, "SHAKE256", NULL);
#else
    md128 = EVP_shake128();
    md256 = EVP_shake256();
#endif
    xctx = EVP_MD_CTX_new();
    if (!md128 || !md256 || !xctx) abort();
}
static void ossl_xof(const EVP_MD *md, uint8_t *out, size_t outlen, const uint8_t *in, size_t inlen) {
    if (EVP_DigestInit_ex(xctx, md, NULL) != 1 || EVP_DigestUpdate(xctx, in, inlen) != 1 || EVP_DigestFinalXOF(xctx, out, outlen) != 1) abort();
}
#else
#define HAVE_OSSL 0
#endif

static int prov(int have_oqs) { return have_oqs ? 1 : (HAVE_OSSL ? 2 : 0); }

static void sh128(uint8_t *out, size_t outlen, const uint8_t *in, size_t inlen) {
    if (OQS_SHA3_shake128) { OQS_SHA3_shake128(out, outlen, in, inlen); return; }
#ifdef USE_OPENSSL
    ossl_xof(md128, out, outlen, in, inlen); return;
#endif
    abort();
}

static void sh256(uint8_t *out, size_t outlen, const uint8_t *in, size_t inlen) {
    if (OQS_SHA3_shake256) { OQS_SHA3_shake256(out, outlen, in, inlen); return; }
#ifdef USE_OPENSSL
    ossl_xof(md256, out, outlen, in, inlen); return;
#endif
    abort();
}

#define QQ 8380417
typedef int32_t mat[4][4][256];
static mat A1, A2;
static int have_x4;

static uint64_t tns(void) {
    struct timespec t;
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
    return (uint64_t)t.tv_sec * 1000000000ull + (uint64_t)t.tv_nsec;
}

static int rej(int32_t *a, const uint8_t *b, size_t len) {
    int c = 0;
    size_t p = 0;
    while (c < 256 && p + 3 <= len) {
        uint32_t t = (uint32_t)b[p] | ((uint32_t)b[p + 1] << 8) | ((uint32_t)b[p + 2] << 16);
        t &= 0x7FFFFF;
        p += 3;
        if (t < QQ) a[c++] = (int32_t)t;
    }
    return c;
}

static void one(int32_t *a, const uint8_t *seed) {
    uint8_t b[1680];
    sh128(b, 840, seed, 34);
    if (rej(a, b, 840) < 256) {
        sh128(b, 1680, seed, 34);
        if (rej(a, b, 1680) < 256) abort();
    }
}

static void expand_scalar(const uint8_t *rho, mat A) {
    uint8_t seed[34];
    memcpy(seed, rho, 32);
    for (int r = 0; r < 4; r++)
        for (int s = 0; s < 4; s++) {
            seed[32] = (uint8_t)s;
            seed[33] = (uint8_t)r;
            one(A[r][s], seed);
        }
}

static void expand_x4(const uint8_t *rho, mat A) {
    if (!have_x4) { expand_scalar(rho, A); return; }
    uint8_t sd[4][34];
    uint8_t b[4][840];
    for (int s = 0; s < 4; s++) memcpy(sd[s], rho, 32);
    for (int r = 0; r < 4; r++) {
        for (int s = 0; s < 4; s++) {
            sd[s][32] = (uint8_t)s;
            sd[s][33] = (uint8_t)r;
        }
        OQS_SHA3_shake128_x4(b[0], b[1], b[2], b[3], 840, sd[0], sd[1], sd[2], sd[3], 34);
        for (int s = 0; s < 4; s++)
            if (rej(A[r][s], b[s], 840) < 256) one(A[r][s], sd[s]);
    }
}

static void hex(const uint8_t *p, size_t n) {
    static const char *h = "0123456789abcdef";
    for (size_t i = 0; i < n; i++) {
        putchar(h[p[i] >> 4]);
        putchar(h[p[i] & 15]);
    }
}

int main(int argc, char **argv) {
    if (argc < 3) return 1;
#ifdef USE_OPENSSL
    ossl_init();
#endif
    int p128 = prov(OQS_SHA3_shake128 != 0), p256 = prov(OQS_SHA3_shake256 != 0);
    have_x4 = OQS_SHA3_shake128_x4 != 0;
    if (p128 == 0 || p256 == 0) {
        fprintf(stderr, "no SHAKE provider: shake128 %d shake256 %d", p128, p256);
        return 5;
    }
    int K = atoi(argv[1]), R = atoi(argv[2]);
    OQS_SIG *sg = OQS_SIG_new(OQS_SIG_alg_ml_dsa_44);
    if (!sg) return 2;
    size_t PK = sg->length_public_key, SG = sg->length_signature, SK = sg->length_secret_key;
    uint8_t *pk = malloc(K * PK), *sk = malloc(SK), *sig = malloc(K * SG), *bad = malloc(SG);
    size_t *sl = malloc(K * sizeof(size_t));
    uint8_t msg[32];
    memset(msg, 0x5a, sizeof msg);
    for (int k = 0; k < K; k++) {
        msg[0] = (uint8_t)k; msg[1] = (uint8_t)(k >> 8);
        if (OQS_SIG_keypair(sg, pk + k * PK, sk) != OQS_SUCCESS) return 3;
        if (OQS_SIG_sign(sg, sig + k * SG, &sl[k], msg, 32, sk) != OQS_SUCCESS) return 4;
    }
    int ok = 0;
    for (int k = 0; k < K; k++) {
        msg[0] = (uint8_t)k; msg[1] = (uint8_t)(k >> 8);
        ok += OQS_SIG_verify(sg, msg, 32, sig + k * SG, sl[k], pk + k * PK) == OQS_SUCCESS;
    }
    msg[0] = 0; msg[1] = 0;
    memcpy(bad, sig, SG);
    bad[100] ^= 1;
    int tamper = OQS_SIG_verify(sg, msg, 32, bad, sl[0], pk) != OQS_SUCCESS;
    int mism = 0;
    for (int k = 0; k < K; k++) {
        expand_scalar(pk + k * PK, A1);
        expand_x4(pk + k * PK, A2);
        mism += memcmp(A1, A2, sizeof(mat)) != 0;
    }
    printf("SETUP %zu %zu %d %d %d %d %d %d %d", PK, SG, K, ok, tamper, have_x4, mism, p128, p256);
    putchar(10);
    for (int k = 0; k < 2; k++) {
        uint8_t tr[64], le[4];
        expand_scalar(pk + k * PK, A1);
        sh256(tr, 64, pk + k * PK, PK);
        printf("DUMP %d ", k);
        hex(pk + k * PK, PK); putchar(32);
        hex(tr, 64); putchar(32);
        for (int r = 0; r < 4; r++)
            for (int s = 0; s < 4; s++)
                for (int i = 0; i < 256; i++) {
                    uint32_t v = (uint32_t)A1[r][s][i];
                    le[0] = v & 255; le[1] = (v >> 8) & 255; le[2] = (v >> 16) & 255; le[3] = v >> 24;
                    hex(le, 4);
                }
        putchar(10);
    }
    volatile uint32_t sink = 0;
    for (int rd = 0; rd < R; rd++) {
        uint64_t t[4] = {0, 0, 0, 0};
        for (int ph = 0; ph < 4; ph++) {
            int op = (ph + rd) % 4;
            uint64_t a = tns();
            for (int k = 0; k < K; k++) {
                if (op == 0) {
                    msg[0] = (uint8_t)k; msg[1] = (uint8_t)(k >> 8);
                    sink += (uint32_t)OQS_SIG_verify(sg, msg, 32, sig + k * SG, sl[k], pk + k * PK);
                } else if (op == 1) {
                    expand_x4(pk + k * PK, A2); sink += (uint32_t)A2[3][3][255];
                } else if (op == 2) {
                    expand_scalar(pk + k * PK, A1); sink += (uint32_t)A1[3][3][255];
                } else {
                    uint8_t tr[64];
                    sh256(tr, 64, pk + k * PK, PK); sink += tr[0];
                }
            }
            t[op] = tns() - a;
        }
        printf("ROUND %d %llu %llu %llu %llu", rd, (unsigned long long)t[0], (unsigned long long)t[1], (unsigned long long)t[2], (unsigned long long)t[3]);
        putchar(10);
    }
    fprintf(stderr, "sink %u", (unsigned)sink);
    OQS_SIG_free(sg);
    return 0;
}
'''

# (name, cflags, extra link libs). Weak OQS_SHA3_* references link whether or not the
# installed liboqs exports them; the OpenSSL variant covers primitives liboqs hides.
VARIANTS = [
    ('weak_oqs_openssl_fallback', ['-DUSE_OPENSSL'], ['-lcrypto']),
    ('weak_oqs_only', [], []),
]


def log(msg):
    print(f'[rt-r629f2 {time.time() - T0:5.2f}s] {msg}', file=sys.stderr, flush=True)


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def build(tmp):
    src = tmp / 'expa.c'
    src.write_text(C_SRC)
    errors = {}
    for name, cflags, libs in VARIANTS:
        binary = tmp / f'expa_{name}'
        cmd = ['gcc', '-O3', '-std=gnu11', *cflags, str(src), '-o', str(binary),
               '-Wl,-rpath,/usr/local/lib', '-loqs', *libs, '-pthread']
        proc = subprocess.run(cmd, capture_output=True, text=True)
        if proc.returncode == 0:
            return name, binary, errors
        errors[name] = proc.stderr.strip().splitlines()[-4:]
    raise RuntimeError(f'no build variant linked: {json.dumps(errors)}')


def ref_expand(rho):
    out = bytearray()
    for r in range(4):
        for s in range(4):
            seed = rho + bytes([s, r])
            coeffs = []
            for n in (840, 1680):
                buf = hashlib.shake_128(seed).digest(n)
                coeffs = []
                for p in range(0, n - 2, 3):
                    t = (buf[p] | buf[p + 1] << 8 | buf[p + 2] << 16) & 0x7FFFFF
                    if t < Q:
                        coeffs.append(t)
                        if len(coeffs) == 256:
                            break
                if len(coeffs) == 256:
                    break
            require(len(coeffs) == 256, 'reference rejection sampling short')
            for c in coeffs:
                out += c.to_bytes(4, 'little')
    return bytes(out)


def pct(values, q):
    v = sorted(values)
    return v[int(round(q * (len(v) - 1)))]


def z3_over_cap(share):
    s = z3.Real('s')
    solver = z3.Solver()
    solver.add(s == z3.RealVal(f'{share.numerator}/{share.denominator}'))
    cap = z3.RealVal(f'{CAP_UNITS.numerator}/{CAP_UNITS.denominator}')
    solver.add(N_REFS * (1 - s) > cap)
    return str(solver.check())


def main():
    cpus = sorted(os.sched_getaffinity(0))
    core = cpus[-1]
    os.sched_setaffinity(0, {core})
    draft_sha = hashlib.sha256(DRAFT.read_bytes()).hexdigest() if DRAFT.exists() else None
    log(f'R6.29 draft sha256 {draft_sha}')
    flags = ''
    try:
        flags = next((l for l in Path('/proc/cpuinfo').read_text().splitlines() if l.startswith('flags')), '')
    except OSError:
        pass
    avx2 = ' avx2' in flags
    with tempfile.TemporaryDirectory() as td:
        variant, binary, build_errors = build(Path(td))
        log(f'built variant {variant}')
        proc = subprocess.run([str(binary), str(KEYS), str(ROUNDS)], capture_output=True, text=True, timeout=600)
        require(proc.returncode == 0, f'probe exit {proc.returncode}: {proc.stdout[-300:]} {proc.stderr[-300:]}')
    setup = None
    dumps = []
    rounds = []
    setup_keys = ['pk_B', 'sig_B', 'keys', 'verify_ok', 'tamper_rejected', 'x4', 'scalar_x4_mismatch',
                  'prov_shake128', 'prov_shake256']
    for line in proc.stdout.splitlines():
        parts = line.split()
        if not parts:
            continue
        if parts[0] == 'SETUP':
            require(len(parts) == 1 + len(setup_keys), f'malformed SETUP line: {line[:200]}')
            setup = dict(zip(setup_keys, map(int, parts[1:])))
        elif parts[0] == 'DUMP':
            dumps.append((int(parts[1]), bytes.fromhex(parts[2]), bytes.fromhex(parts[3]), bytes.fromhex(parts[4])))
        elif parts[0] == 'ROUND':
            rounds.append([int(x) for x in parts[2:6]])
    require(setup is not None and len(rounds) == ROUNDS and len(dumps) == 2, 'probe output incomplete')
    log(f'setup {setup}')
    providers = {
        'shake128': PROVIDERS.get(setup['prov_shake128'], 'unknown'),
        'shake256': PROVIDERS.get(setup['prov_shake256'], 'unknown'),
        'shake128_x4': 'liboqs' if setup['x4'] else 'none (scalar fallback)',
    }
    log(f'keccak providers {providers}')
    dump_ok = all(ref_expand(pk[:32]) == a for _, pk, _, a in dumps)
    tr_ok = all(hashlib.shake_256(pk).digest(64) == tr for _, pk, tr, _ in dumps)
    log(f'hashlib match: A {dump_ok}, tr {tr_ok}')

    ver = [r[0] for r in rounds]
    ex4 = [r[1] for r in rounds]
    exs = [r[2] for r in rounds]
    trn = [r[3] for r in rounds]
    skip4 = [a + b for a, b in zip(ex4, trn)]
    skips = [a + b for a, b in zip(exs, trn)]

    def per_key(v):
        return round(pct(v, 0.5) / KEYS, 1)

    share_med = pct([Fraction(a, b) for a, b in zip(skip4, ver)], 0.5)
    share_cons = Fraction(pct(skip4, 0.1), pct(ver, 0.9))
    share_high = Fraction(pct(skip4, 0.9), pct(ver, 0.1))
    share_scalar_med = pct([Fraction(a, b) for a, b in zip(skips, ver)], 0.5)
    expand_only_med = pct([Fraction(a, b) for a, b in zip(ex4, ver)], 0.5)
    meets = share_cons >= S_MIN
    implied_floor = ceil(FLOOR_STOCK * (1 - share_cons))
    z3_res = {
        'conservative_share_refs_over_cap': z3_over_cap(share_cons),
        'median_share_refs_over_cap': z3_over_cap(share_med),
        's_min_refs_over_cap': z3_over_cap(S_MIN),
    }
    log(f'z3 {z3_res}')
    checks = {
        'all_stock_verifies_pass': setup['verify_ok'] == KEYS,
        'tampered_signature_rejected': setup['tamper_rejected'] == 1,
        'scalar_equals_x4': setup['scalar_x4_mismatch'] == 0,
        'expand_matches_hashlib_fips204': dump_ok,
        'tr_matches_hashlib': tr_ok,
        'pk_is_1312_B': setup['pk_B'] == 1312,
        'keccak_providers_known': setup['prov_shake128'] in (1, 2) and setup['prov_shake256'] in (1, 2),
        'x4_only_with_liboqs_symbol': setup['x4'] in (0, 1),
        'z3_conservative_consistent': z3_res['conservative_share_refs_over_cap'] == ('unsat' if meets else 'sat'),
        'z3_median_consistent': z3_res['median_share_refs_over_cap'] == ('unsat' if share_med >= S_MIN else 'sat'),
        'z3_s_min_boundary_unsat': z3_res['s_min_refs_over_cap'] == 'unsat',
    }
    blockers = [
        'R-H1: no ML-DSA-44 verifier that reuses ExpandA/tr per transaction exists; accept/reject parity with stock liboqs on the R6.28.1 byte-sweep corpus is unshown',
        'R-H3: x86 only; ARM64 NEON with and without FEAT_SHA3 still open (bounty T-R629-ARM64)',
        'R-H4: rule text must state that a validator without reuse exceeds the R6.5 cap by 22.4%',
    ]
    non_oqs = [k for k in ('shake128', 'shake256') if providers[k] != 'liboqs']
    if non_oqs:
        blockers.insert(0, 'R629-F2 scope: installed liboqs does not export OQS_SHA3_' + '/'.join(non_oqs)
                        + '; those primitives were timed on OpenSSL EVP, whose per-call overhead can inflate the skippable share (non-conservative)')
    if not meets:
        blockers.insert(0, f'R629-F2: conservative skippable share {float(share_cons):.4f} < {float(S_MIN):.5f}; 2,658 WU is under-priced on this build (linear floor {implied_floor} WU)')
    status = 'PASS' if all(checks.values()) else 'FAIL'
    report = {
        'audit': 'R6.29-F2 direct ExpandA + tr share',
        'turn': 1580,
        'draft_sha256': draft_sha,
        'build_variant': variant,
        'build_errors_before_success': build_errors,
        'x4_available': bool(setup['x4']),
        'keccak_providers': providers,
        'pinned_core': core,
        'cpu_avx2': avx2,
        'setup': setup,
        'per_key_median_ns': {
            'stock_verify': per_key(ver),
            'expandA_x4': per_key(ex4),
            'expandA_scalar': per_key(exs),
            'tr_shake256': per_key(trn),
        },
        'skippable_share': {
            'median_x4': round(float(share_med), 5),
            'conservative_p10_over_p90': round(float(share_cons), 5),
            'optimistic_p90_over_p10': round(float(share_high), 5),
            'median_scalar_keccak': round(float(share_scalar_med), 5),
            'median_expandA_only': round(float(expand_only_med), 5),
            'required_for_2658_WU': round(float(S_MIN), 6),
            'r629_assumed': 0.398,
        },
        'floor': {
            'refs_per_block_at_2658': N_REFS,
            'stock_cap_units': float(CAP_UNITS),
            'conservative_share_meets_2658': meets,
            'linear_floor_from_conservative_share_WU': implied_floor,
        },
        'z3': z3_res,
        'z3_version': z3.get_version_string(),
        'checks': checks,
        'blockers': blockers,
        'scope': 'single RunPod x86 liboqs build; ExpandA rebuilt on exported Keccak (liboqs when exported, else OpenSSL EVP); t1 NTT and other verify savings excluded (conservative); cache-cold reuse tables not modeled',
        'status': status,
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(report, indent=1))
    print(f'{status}: share cons {float(share_cons):.4f} / med {float(share_med):.4f} vs need {float(S_MIN):.5f}; '
          f'meets 2658 WU: {meets}; keccak {providers["shake128"]}/{providers["shake256"]}, x4 {bool(setup["x4"])}')
    sys.exit(0 if status == 'PASS' else 1)


if __name__ == '__main__':
    main()
