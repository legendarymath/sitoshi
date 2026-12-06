#!/usr/bin/env python3
"""SIT-BIP-0002 R6.29 -- ML-DSA-44 key-reference checks are charged without key expansion.

Problem
-------
R6.5/R6.8 charge every ML-DSA-44 check C = 3,256 WU, including R6.8 key-reference
checks whose key was already disclosed and checked earlier in the same transaction.
A reference input weighs 2,658 WU (Turn 58 framing), so each one pays 598 WU for CPU.
Part of that CPU is FIPS 204 key expansion: ExpandA(rho) (16 SHAKE128 streams) and
tr = SHAKE256(pk, 64). Both depend only on pk, so a verifier that keeps them for the
rest of the transaction never recomputes them.

Turn 1562 measured reuse at 0.50x re-expansion, but in custom scalar code that runs
2.54x slower than liboqs. That ratio cannot price a check against the liboqs-based
C = 3,256. This script derives a conservative bound from liboqs itself.

Rule text (R6.29, 0 consensus bytes, pricing only)
------------------------------------------------
1. An R6.8 key-reference check whose referenced key is ML-DSA-44 is charged
   C_ref = ceil(C * rho_ref) instead of C. Charged weight stays max(actual, charge).
2. rho_ref = 1 - sigma * S / T, where T is the fastest measured stock liboqs verify,
   S is the fastest measured time to compute the exact ExpandA + tr Keccak streams,
   and sigma = 0.75 (liboqs Keccak) or 0.25 (OpenSSL Keccak only). Rejection-sampling
   arithmetic and the t1 NTT savings are ignored (conservative).
3. Implementations MUST compute ExpandA and tr at most once per distinct key per
   transaction: either a pre-expansion pass before parallel script dispatch (table
   <= 20,544 B per repeated key) or key-grouped processing (one 20,544 B object).
4. Falcon and SLH-DSA rows are unchanged. First-use checks are unchanged.
5. The charge is fixed at activation. Lowering it after activation would loosen
   consensus, so R6.29 must be settled before SIT-BIP-0002 deploys.
"""
import ctypes
import glob
import hashlib
import json
import math
import os
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

C_STOCK = 3256        # SIT-BIP-0002 R6.5 ML-DSA-44 charge
REF_WEIGHT = 2658     # Turn 58: ML-DSA-44 reference input weight
FIRST_USE_WU = 3973   # Turn 1561: first-use input raw WU (stock framing)
BLOCK = 4_000_000
EXPANDED_B = 16 * 256 * 4 + 4 * 256 * 4 + 64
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
#include <openssl/evp.h>

typedef struct OQS_SIG OQS_SIG;
extern void OQS_init(void);
extern OQS_SIG *OQS_SIG_new(const char *);
extern void OQS_SIG_free(OQS_SIG *);
extern int OQS_SIG_keypair(const OQS_SIG *, uint8_t *, uint8_t *);
extern int OQS_SIG_sign(const OQS_SIG *, uint8_t *, size_t *, const uint8_t *, size_t, const uint8_t *);
extern int OQS_SIG_verify(const OQS_SIG *, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *);
extern void OQS_randombytes(uint8_t *, size_t);
#ifdef HAVE_OQS_X1
extern void OQS_SHA3_shake128(uint8_t *, size_t, const uint8_t *, size_t);
extern void OQS_SHA3_shake256(uint8_t *, size_t, const uint8_t *, size_t);
#endif
#ifdef HAVE_OQS_X4
extern void OQS_SHA3_shake128_x4(uint8_t *, uint8_t *, uint8_t *, uint8_t *, size_t,
    const uint8_t *, const uint8_t *, const uint8_t *, const uint8_t *, size_t);
#endif

#define NFIX 256
#define ROUNDS 15
#define PK 1312
#define SIG 2420
#define STREAM 840

static uint8_t pks[NFIX][PK], sigs[NFIX][SIG], msgs[NFIX][32];
static uint8_t streams[16][STREAM], tr[64];
static volatile uint8_t sink;
static EVP_MD_CTX *ctx;

static void die(const char *w) { fprintf(stderr, "%s\n", w); exit(1); }
static uint64_t tns(void) {
    struct timespec t; clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
    return (uint64_t)t.tv_sec * 1000000000ull + (uint64_t)t.tv_nsec;
}
static void ossl_xof(const EVP_MD *md, const uint8_t *in, size_t inlen, uint8_t *out, size_t outlen) {
    if (EVP_DigestInit_ex(ctx, md, NULL) != 1 || EVP_DigestUpdate(ctx, in, inlen) != 1 ||
        EVP_DigestFinalXOF(ctx, out, outlen) != 1) die("xof");
}
/* entry e = 4*row + col; seed = rho || col || row (FIPS 204 ExpandA byte order) */
static void seed_of(const uint8_t *pk, int e, uint8_t s[34]) {
    memcpy(s, pk, 32); s[32] = (uint8_t)(e & 3); s[33] = (uint8_t)(e >> 2);
}
static void expand_ossl(const uint8_t *pk) {
    uint8_t s[34];
    for (int e = 0; e < 16; ++e) { seed_of(pk, e, s); ossl_xof(EVP_shake128(), s, 34, streams[e], STREAM); }
    ossl_xof(EVP_shake256(), pk, PK, tr, 64);
}
#ifdef HAVE_OQS_X1
static void expand_oqs1(const uint8_t *pk) {
    uint8_t s[34];
    for (int e = 0; e < 16; ++e) { seed_of(pk, e, s); OQS_SHA3_shake128(streams[e], STREAM, s, 34); }
    OQS_SHA3_shake256(tr, 64, pk, PK);
}
#endif
#ifdef HAVE_OQS_X4
static void expand_oqs4(const uint8_t *pk) {
    uint8_t s[4][34];
    for (int g = 0; g < 4; ++g) {
        for (int k = 0; k < 4; ++k) seed_of(pk, 4 * g + k, s[k]);
        OQS_SHA3_shake128_x4(streams[4*g], streams[4*g+1], streams[4*g+2], streams[4*g+3], STREAM,
                             s[0], s[1], s[2], s[3], 34);
    }
#ifdef HAVE_OQS_X1
    OQS_SHA3_shake256(tr, 64, pk, PK);
#else
    ossl_xof(EVP_shake256(), pk, PK, tr, 64);
#endif
}
#endif

typedef void (*expand_fn)(const uint8_t *);
struct backend { const char *name; expand_fn fn; };
static struct backend B[3];
static int NB = 0;

int main(int argc, char **argv) {
    if (argc < 2) die("usage: r629 dump");
    cpu_set_t a; CPU_ZERO(&a);
    if (sched_getaffinity(0, sizeof a, &a) != 0) die("affinity");
    int core = 0; while (core < CPU_SETSIZE && !CPU_ISSET(core, &a)) ++core;
    CPU_ZERO(&a); CPU_SET(core, &a);
    if (sched_setaffinity(0, sizeof a, &a) != 0) die("pin");
    OQS_init();
    ctx = EVP_MD_CTX_new(); if (!ctx) die("ctx");
    OQS_SIG *s = OQS_SIG_new("ML-DSA-44"); if (!s) die("ML-DSA-44");
    static uint8_t sk[8192];
    for (int f = 0; f < NFIX; ++f) {
        if (OQS_SIG_keypair(s, pks[f], sk) != 0) die("keygen");
        OQS_randombytes(msgs[f], 32);
        size_t len = 0;
        if (OQS_SIG_sign(s, sigs[f], &len, msgs[f], 32, sk) != 0 || len != SIG) die("sign");
    }
    memset(sk, 0, sizeof sk);
    B[NB].name = "openssl"; B[NB++].fn = expand_ossl;
#ifdef HAVE_OQS_X1
    B[NB].name = "oqs_x1"; B[NB++].fn = expand_oqs1;
#endif
#ifdef HAVE_OQS_X4
    B[NB].name = "oqs_x4"; B[NB++].fn = expand_oqs4;
#endif
    FILE *fp = fopen(argv[1], "wb"); if (!fp) die("dump");
    fwrite(pks[0], 1, PK, fp);
    for (int b = 0; b < NB; ++b) {
        memset(streams, 0, sizeof streams); memset(tr, 0, sizeof tr);
        B[b].fn(pks[0]);
        fwrite(tr, 1, sizeof tr, fp); fwrite(streams, 1, sizeof streams, fp);
    }
    fclose(fp);
    uint8_t m2[32]; memcpy(m2, msgs[0], 32); m2[0] ^= 1;
    int tampered = OQS_SIG_verify(s, m2, 32, sigs[0], SIG, pks[0]) != 0;
    int wrongkey = OQS_SIG_verify(s, msgs[0], 32, sigs[0], SIG, pks[1]) != 0;
    for (int f = 0; f < NFIX; ++f) {
        if (OQS_SIG_verify(s, msgs[f], 32, sigs[f], SIG, pks[f]) != 0) die("warm verify");
        for (int b = 0; b < NB; ++b) B[b].fn(pks[f]);
    }
    static uint64_t vs[ROUNDS], es[3][ROUNDS];
    for (int r = 0; r < ROUNDS; ++r)
        for (int k = 0; k <= NB; ++k) {
            int m = (r + k) % (NB + 1);
            uint64_t t0 = tns();
            if (m == 0) {
                int ok = 0;
                for (int f = 0; f < NFIX; ++f) ok += OQS_SIG_verify(s, msgs[f], 32, sigs[f], SIG, pks[f]) == 0;
                if (ok != NFIX) die("verify");
            } else {
                for (int f = 0; f < NFIX; ++f) { B[m-1].fn(pks[f]); sink ^= streams[15][STREAM-1] ^ tr[63]; }
            }
            uint64_t dt = tns() - t0;
            if (m == 0) vs[r] = dt; else es[m-1][r] = dt;
        }
    printf("{\"core\":%d,\"fixtures\":%d,\"rounds\":%d,\"tampered_msg_rejected\":%d,\"wrong_key_rejected\":%d,\"verify_batch_ns\":[",
           core, NFIX, ROUNDS, tampered, wrongkey);
    for (int r = 0; r < ROUNDS; ++r) printf("%s%llu", r ? "," : "", (unsigned long long)vs[r]);
    printf("],\"backends\":[");
    for (int b = 0; b < NB; ++b) {
        printf("%s{\"name\":\"%s\",\"batch_ns\":[", b ? "," : "", B[b].name);
        for (int r = 0; r < ROUNDS; ++r) printf("%s%llu", r ? "," : "", (unsigned long long)es[b][r]);
        printf("]}");
    }
    printf("]}\n");
    OQS_SIG_free(s); EVP_MD_CTX_free(ctx);
    return 0;
}
'''


def log(msg):
    print(f"[r6.29 {time.time() - T0:6.2f}s] {msg}", file=sys.stderr, flush=True)


def find_liboqs():
    cands = ['/usr/local/lib/liboqs.so'] + sorted(glob.glob('/usr/local/lib/liboqs.so*')) + \
        sorted(glob.glob('/usr/lib/*/liboqs.so*'))
    for p in cands:
        if os.path.exists(p):
            return p
    return None


def build_and_run(tmp, defs):
    src = tmp / 'r629.c'
    src.write_text(C_SRC)
    exe = tmp / ('r629' + ''.join(d.replace('-D', '_') for d in defs))
    cmd = ['gcc', '-O2', '-std=c11', *defs, str(src), '-I/usr/local/include', '-L/usr/local/lib',
           '-Wl,-rpath,/usr/local/lib', '-loqs', '-lcrypto', '-pthread', '-o', str(exe)]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        return None, None, 'build: ' + r.stderr[-600:]
    dump = tmp / (exe.name + '.bin')
    r = subprocess.run([str(exe), str(dump)], capture_output=True, text=True, timeout=600)
    if r.returncode != 0:
        return None, None, f'run rc={r.returncode}: ' + r.stderr[-600:]
    return json.loads(r.stdout.strip().splitlines()[-1]), dump.read_bytes(), ''


def check_streams(out, data):
    pk = data[:1312]
    off = 1312
    ok = {}
    want_tr = hashlib.shake_256(pk).digest(64)
    want = [hashlib.shake_128(pk[:32] + bytes([e & 3, e >> 2])).digest(840) for e in range(16)]
    for b in out['backends']:
        tr = data[off:off + 64]
        off += 64
        good = tr == want_tr
        for e in range(16):
            good &= data[off:off + 840] == want[e]
            off += 840
        ok[b['name']] = bool(good)
    return ok


def z3_lemmas(charged_ref, c_ref, rho4):
    from z3 import Int, Real, Solver, get_version_string

    def block_over_cap(charge, cost4):
        a, b = Int('a'), Int('b')
        s = Solver()
        s.add(a >= 0, b >= 0, a * C_STOCK + b * charge <= BLOCK,
              C_STOCK * (a * 10000 + b * cost4) > BLOCK * 10000)
        return str(s.check())

    def rate_over_cap(charge, cost4):
        b = Real('b')
        s = Solver()
        s.add(b > 0, b * charge <= BLOCK, C_STOCK * b * cost4 > BLOCK * 10000)
        return str(s.check())

    got = {
        'r629_mixed_block_over_cap': block_over_cap(charged_ref, rho4),
        'r629_rate_at_c_ref_over_cap': rate_over_cap(c_ref, rho4),
        'r629_rate_at_c_ref_minus_1_over_cap': rate_over_cap(c_ref - 1, rho4),
        'uncached_node_block_over_cap': block_over_cap(charged_ref, 10000),
        'stock_block_over_cap': block_over_cap(C_STOCK, 10000),
    }
    exp = {
        'r629_mixed_block_over_cap': 'unsat',
        'r629_rate_at_c_ref_over_cap': 'unsat',
        'r629_rate_at_c_ref_minus_1_over_cap': 'sat',
        'uncached_node_block_over_cap': 'sat' if charged_ref < C_STOCK else 'unsat',
        'stock_block_over_cap': 'unsat',
    }
    return got, exp, get_version_string()


def main():
    lib = find_liboqs()
    syms = {}
    if lib:
        h = ctypes.CDLL(lib)
        for n in ('OQS_SHA3_shake128', 'OQS_SHA3_shake256', 'OQS_SHA3_shake128_x4'):
            syms[n] = hasattr(h, n)
    log(f'liboqs {lib}; exported Keccak symbols {syms}')
    defs = []
    if syms.get('OQS_SHA3_shake128') and syms.get('OQS_SHA3_shake256'):
        defs.append('-DHAVE_OQS_X1')
    if syms.get('OQS_SHA3_shake128_x4'):
        defs.append('-DHAVE_OQS_X4')
    attempts = []
    with tempfile.TemporaryDirectory(prefix='sitoshi-r629-') as td:
        tmp = Path(td)
        out, data, err = build_and_run(tmp, defs)
        attempts.append({'defs': defs, 'error': err})
        if out is None and defs:
            log(f'liboqs Keccak build failed ({err[:120]}); retrying OpenSSL-only')
            out, data, err = build_and_run(tmp, [])
            attempts.append({'defs': [], 'error': err})
        if out is None:
            print(json.dumps({'status': 'FAIL', 'attempts': attempts}, indent=1))
            sys.exit(1)
        log(f"timed {out['fixtures']} fixtures x {out['rounds']} rounds on core {out['core']}")
        stream_ok = check_streams(out, data)
    log(f'hashlib stream check {stream_ok}')

    v = [x / NFIX for x in out['verify_batch_ns']]
    T_min, T_med = min(v), statistics.median(v)
    per = {}
    for b in out['backends']:
        e = [x / NFIX for x in b['batch_ns']]
        per[b['name']] = {'min_ns': round(min(e), 1), 'median_ns': round(statistics.median(e), 1),
                          'stream_match': stream_ok[b['name']]}
    valid = {k: d for k, d in per.items() if d['stream_match']}
    if 'openssl' not in valid:
        print(json.dumps({'status': 'FAIL', 'reason': 'openssl streams mismatch', 'per': per}, indent=1))
        sys.exit(1)
    best = min(valid, key=lambda k: valid[k]['min_ns'])
    sigma = 0.75 if any(k.startswith('oqs') for k in valid) else 0.25
    S_raw = valid[best]['min_ns']
    S = sigma * S_raw
    rho = 1 - S / T_min
    rho4 = math.ceil(rho * 10000)
    c_ref = math.ceil(C_STOCK * rho4 / 10000)
    charged_ref = max(REF_WEIGHT, c_ref)
    saving = C_STOCK - charged_ref
    log(f'T_min {T_min:.0f} ns, S_raw {S_raw:.0f} ns ({best}), sigma {sigma}, rho_up {rho4/1e4}, C_ref {c_ref}')

    z_got, z_exp, z_ver = z3_lemmas(charged_ref, c_ref, rho4)
    log('z3 lemmas done')

    sweeps = {}
    for n in (2, 8, 32, 128):
        stock = FIRST_USE_WU + (n - 1) * C_STOCK
        new = FIRST_USE_WU + (n - 1) * charged_ref
        sweeps[str(n)] = {'stock_charged_WU': stock, 'r629_charged_WU': new,
                          'saving_WU': stock - new, 'saving_pct': round(100 * (stock - new) / stock, 2)}
    max_keys = BLOCK // (FIRST_USE_WU + charged_ref)

    checks = {
        'tampered_msg_rejected': out['tampered_msg_rejected'] == 1,
        'wrong_key_rejected': out['wrong_key_rejected'] == 1,
        'all_streams_or_dropped_backend_reported': all(isinstance(x, bool) for x in stream_ok.values()),
        'openssl_streams_match_hashlib': stream_ok['openssl'],
        'expansion_lt_verify': 0 < S < T_min,
        'rho_in_0_1': 0 < rho4 < 10000,
        'z3_as_expected': z_got == z_exp,
    }
    status = 'PASS' if all(checks.values()) else 'FAIL'
    res = {
        'rule': 'SIT-BIP-0002 R6.29',
        'consensus_wire_bytes_added': 0,
        'liboqs': lib, 'exported_keccak_symbols': syms, 'build_attempts': attempts,
        'fixtures': out['fixtures'], 'rounds': out['rounds'], 'core': out['core'],
        'stock_verify_ns': {'min': round(T_min, 1), 'median': round(T_med, 1)},
        'expansion_keccak_ns': per,
        'best_backend': best, 'sigma': sigma,
        'expansion_share_median': round(valid[best]['median_ns'] / T_med, 4),
        'rho_ref_upper': rho4 / 10000,
        'charge_WU': {'stock': C_STOCK, 'c_ref': c_ref, 'ref_weight': REF_WEIGHT,
                      'charged_ref': charged_ref, 'saving_per_ref_input': saving,
                      'rho_needed_for_full_weight_floor': round(REF_WEIGHT / C_STOCK, 4)},
        'register_r629_row': charged_ref < C_STOCK,
        'single_key_sweeps': sweeps,
        'cache_memory': {'expanded_key_B': EXPANDED_B,
                         'max_repeated_keys_per_block': max_keys,
                         'pre_expansion_table_max_B': max_keys * EXPANDED_B,
                         'key_grouped_B': EXPANDED_B},
        'turn1562_context': {'custom_reuse_over_reexpand_8_keys': 0.500952,
                             'custom_reuse_over_liboqs_stock_8_keys': 2.53985,
                             'used_for_pricing': False},
        'z3': z_got, 'z3_expected': z_exp, 'z3_version': z_ver,
        'checks': checks,
        'scope': 'single x86 liboqs build, 1 pinned core; S counts only the FIPS 204 ExpandA (16x SHAKE128 to 840 B) and tr SHAKE256 Keccak work, discounted by sigma; rejection sampling and t1 NTT savings ignored; no hoisted-expansion verifier was built; non-caching nodes exceed the cap (control)',
        'status': status,
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(res, indent=1))
    print(f"{status}: R6.29 T_min {T_min:.0f} ns, S {S_raw:.0f} ns ({best}) x{sigma}; rho_ref {rho4/1e4}; "
          f"C_ref {c_ref} WU, charged {charged_ref} WU, saving {saving} WU/ref; "
          f"128-input sweep -{sweeps['128']['saving_pct']}%; z3 {'ok' if checks['z3_as_expected'] else 'MISMATCH'}")
    sys.exit(0 if status == 'PASS' else 1)


if __name__ == '__main__':
    main()
