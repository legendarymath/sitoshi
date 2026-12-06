"""Release check for public-only ML-DSA-44 seed restoration on the Linux Core pod.

Run with --archive to incorporate the verified result into the working Typst draft.
The C fixture uses public test seeds. Its timing covers the scan and context switch.
"""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
TITLE = 'Public-only ML-DSA-44 seed restoration'
C_SOURCE = r'''
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <ucontext.h>
#include <unistd.h>

enum { Q = 8380417, N = 256, PK = 1312, SK = 2560, SIG = 2420, GUARD = 8192 };
static uint8_t fixture_seed[32], exported_pk[PK];
static size_t seed_used;
static ucontext_t driver_ctx, scan_ctx;

static void require(int ok, const char *msg) {
    if (!ok) { fprintf(stderr, "%s\n", msg); exit(1); }
}

/* SHAKE. Explicit little-endian lane access keeps the byte stream portable. */
typedef struct { uint64_t lane[25]; unsigned pos, rate; } Sponge;
static uint64_t rot(uint64_t v, unsigned n) {
    return n ? (v << n) | (v >> (64 - n)) : v;
}
static void permute(uint64_t a[25]) {
    static const uint64_t rc[24] = {
        0x1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,
        0x808bULL,0x80000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
        0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,
        0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
        0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,
        0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL
    };
    static const unsigned r[25] = {0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
    for (unsigned t = 0; t < 24; ++t) {
        uint64_t c[5], b[25];
        for (unsigned x = 0; x < 5; ++x)
            c[x] = a[x] ^ a[x+5] ^ a[x+10] ^ a[x+15] ^ a[x+20];
        for (unsigned y = 0; y < 5; ++y) for (unsigned x = 0; x < 5; ++x) {
            unsigned i = 5*y + x;
            uint64_t v = a[i] ^ c[(x+4)%5] ^ rot(c[(x+1)%5], 1);
            b[y + 5*((2*x+3*y)%5)] = rot(v, r[i]);
        }
        for (unsigned y = 0; y < 5; ++y) for (unsigned x = 0; x < 5; ++x)
            a[5*y+x] = b[5*y+x] ^ (~b[5*y+(x+1)%5] & b[5*y+(x+2)%5]);
        a[0] ^= rc[t];
    }
}
static void xor_byte(Sponge *s, unsigned i, uint8_t b) {
    s->lane[i/8] ^= (uint64_t)b << (8*(i%8));
}
/* All absorbed strings here contain at most 66 bytes, less than either rate. */
static void stream(Sponge *s, unsigned rate, const uint8_t *seed, size_t n, unsigned suffix) {
    memset(s, 0, sizeof(*s));
    s->rate = rate;
    for (size_t i = 0; i < n; ++i) xor_byte(s, (unsigned)i, seed[i]);
    xor_byte(s, (unsigned)n, (uint8_t)suffix);
    xor_byte(s, (unsigned)n+1, (uint8_t)(suffix >> 8));
    xor_byte(s, (unsigned)n+2, 0x1f);
    xor_byte(s, rate-1, 0x80);
    permute(s->lane);
}
static uint8_t take(Sponge *s) {
    if (s->pos == s->rate) { permute(s->lane); s->pos = 0; }
    unsigned i = s->pos++;
    return (uint8_t)(s->lane[i/8] >> (8*(i%8)));
}
static uint32_t field_sample(Sponge *s) {
    for (;;) {
        uint32_t v = take(s);
        v |= (uint32_t)take(s) << 8;
        v |= (uint32_t)(take(s) & 127) << 16;
        if (v < Q) return v;
    }
}
static void small_poly(uint32_t out[N], const uint8_t rho_prime[64], unsigned nonce) {
    Sponge s;
    stream(&s, 136, rho_prime, 64, nonce);
    unsigned i = 0;
    while (i < N) {
        unsigned pair = take(&s);
        for (unsigned shift = 0; shift <= 4 && i < N; shift += 4) {
            unsigned digit = (pair >> shift) & 15;
            if (digit < 15) out[i++] = (Q + 2 - digit%5) % Q;
        }
    }
}
static uint32_t mul(uint32_t a, uint32_t b) { return (uint64_t)a*b % Q; }
static uint32_t power(uint32_t a, unsigned exponent) {
    uint32_t result = 1;
    while (exponent) {
        if (exponent & 1) result = mul(result, a);
        a = mul(a, a);
        exponent >>= 1;
    }
    return result;
}
static uint32_t twiddle(unsigned k) {
    unsigned reversed = 0;
    for (unsigned i = 0; i < 8; ++i) { reversed = 2*reversed + (k & 1); k >>= 1; }
    return power(1753, reversed);
}
static void forward(uint32_t a[N]) {
    unsigned k = 0;
    for (unsigned len = N/2; len; len >>= 1) {
        for (unsigned start = 0; start < N; start += 2*len) {
            uint32_t z = twiddle(++k);
            for (unsigned j = start; j < start+len; ++j) {
                uint32_t u = a[j], v = mul(z, a[j+len]);
                a[j] = (u+v)%Q;
                a[j+len] = (u+Q-v)%Q;
            }
        }
    }
}
static void inverse(uint32_t a[N]) {
    unsigned k = N;
    for (unsigned len = 1; len < N; len <<= 1) {
        for (unsigned start = 0; start < N; start += 2*len) {
            uint32_t z = Q-twiddle(--k);
            for (unsigned j = start; j < start+len; ++j) {
                uint32_t u = a[j], v = a[j+len];
                a[j] = (u+v)%Q;
                a[j+len] = mul(z, (u+Q-v)%Q);
            }
        }
    }
    uint32_t scale = power(N, Q-2);
    for (unsigned j = 0; j < N; ++j) a[j] = mul(a[j], scale);
}
static void scan(void) {
    uint8_t seed[32], pk[PK], rho_prime[64];
    uint32_t acc[N], work[N];
    Sponge s;
    memcpy(seed, fixture_seed, sizeof(seed));
    stream(&s, 136, seed, sizeof(seed), 0x0404);
    for (unsigned i = 0; i < 32; ++i) pk[i] = take(&s);
    for (unsigned i = 0; i < 64; ++i) rho_prime[i] = take(&s);
    for (unsigned row = 0; row < 4; ++row) {
        memset(acc, 0, sizeof(acc));
        for (unsigned col = 0; col < 4; ++col) {
            small_poly(work, rho_prime, col);
            forward(work);
            stream(&s, 168, pk, 32, 256*row+col);
            for (unsigned j = 0; j < N; ++j)
                acc[j] = (acc[j] + mul(field_sample(&s), work[j])) % Q;
        }
        inverse(acc);
        small_poly(work, rho_prime, 4+row);
        for (unsigned group = 0; group < 64; ++group) {
            uint64_t packed = 0;
            for (unsigned i = 0; i < 4; ++i) {
                unsigned j = 4*group+i;
                uint32_t t = (acc[j]+work[j])%Q;
                packed |= (uint64_t)((t+4095)>>13) << (10*i);
            }
            for (unsigned b = 0; b < 5; ++b)
                pk[32+320*row+5*group+b] = (uint8_t)(packed >> (8*b));
        }
    }
    memcpy(exported_pk, pk, PK);
}
static void fixture_rng(uint8_t *out, size_t n) {
    require(n <= sizeof(fixture_seed)-seed_used, "unexpected keygen entropy request");
    memcpy(out, fixture_seed+seed_used, n);
    seed_used += n;
}
static uint64_t cpu_ns(void) {
    struct timespec ts;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts) == 0, "thread clock");
    return (uint64_t)ts.tv_sec*1000000000 + (uint64_t)ts.tv_nsec;
}
static void run_scan(void *stack) {
    require(getcontext(&scan_ctx) == 0, "getcontext");
    scan_ctx.uc_stack.ss_sp = stack;
    scan_ctx.uc_stack.ss_size = GUARD;
    scan_ctx.uc_stack.ss_flags = 0;
    scan_ctx.uc_link = &driver_ctx;
    makecontext(&scan_ctx, scan, 0);
    require(swapcontext(&driver_ctx, &scan_ctx) == 0, "swapcontext");
}
int main(void) {
    long page = sysconf(_SC_PAGESIZE);
    require(page > 0 && GUARD%(size_t)page == 0, "guard incompatible with host pages");
    size_t total = GUARD+2*(size_t)page;
    uint8_t *map = mmap(NULL, total, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    require(map != MAP_FAILED, "mmap");
    uint8_t *stack = map+page;
    require(mprotect(stack, GUARD, PROT_READ|PROT_WRITE) == 0, "mprotect");
    OQS_init();
    OQS_SIG *alg = OQS_SIG_new("ML-DSA-44");
    require(alg && alg->length_public_key == PK && alg->length_secret_key == SK && alg->length_signature == SIG, "ML-DSA-44 profile");
    uint64_t elapsed = 0;
    for (unsigned f = 0; f < 32; ++f) {
        uint8_t pk[PK], sk[SK], sig[SIG], digest[32];
        size_t sig_len = 0;
        for (unsigned i = 0; i < 32; ++i) {
            fixture_seed[i] = f == 0 ? 0 : f == 1 ? 255 : (uint8_t)(33*f+71*i+i*f);
            digest[i] = (uint8_t)(17*i+f);
        }
        OQS_randombytes_custom_algorithm(fixture_rng);
        seed_used = 0;
        require(OQS_SIG_keypair(alg, pk, sk) == OQS_SUCCESS && seed_used == 32, "seeded oracle keygen");
        require(OQS_randombytes_switch_algorithm("system") == OQS_SUCCESS, "restore system RNG");
        memset(exported_pk, 0xa5, PK);
        uint64_t start = cpu_ns();
        run_scan(stack);
        elapsed += cpu_ns()-start;
        require(memcmp(exported_pk, pk, PK) == 0, "encoded public key differs from liboqs");
        require(OQS_SIG_sign(alg, sig, &sig_len, digest, sizeof(digest), sk) == OQS_SUCCESS && sig_len == SIG, "oracle sign");
        require(OQS_SIG_verify(alg, digest, sizeof(digest), sig, sig_len, exported_pk) == OQS_SUCCESS, "scan key rejected signature");
        digest[0] ^= 1;
        require(OQS_SIG_verify(alg, digest, sizeof(digest), sig, sig_len, exported_pk) != OQS_SUCCESS, "changed digest accepted");
    }
    printf("{\"fixtures\":32,\"public_key_B\":1312,\"guarded_stack_B\":8192,\"polynomial_buffers_B\":%zu,\"valid_checks\":32,\"changed_digest_rejections\":32,\"scan_total_thread_ns\":%" PRIu64 ",\"liboqs\":\"%s\"}\n", 2*N*sizeof(uint32_t), elapsed, OQS_version());
    OQS_SIG_free(alg);
    OQS_destroy();
    require(munmap(map, total) == 0, "munmap");
    return 0;
}
'''


def proof(name, expected, *constraints):
    solver = z3.Solver()
    solver.add(*constraints)
    result = solver.check()
    if result != expected:
        raise RuntimeError(f'{name}: expected {expected}, got {result}')
    return str(result)


def formal():
    row, group, byte, t, count = z3.Ints('row group byte t count')
    offset = 32 + 320*row + 5*group + byte
    bounds = [row >= 0, row < 4, group >= 0, group < 64, byte >= 0, byte < 5]
    high = (t + 4095) / 8192
    charge = 3973 + (count-1)*3907
    return {
        'public_field_outside_encoding': proof('address', z3.unsat, *bounds, z3.Or(offset < 32, offset >= 1312)),
        'last_public_byte_reachable': proof('last byte', z3.sat, *bounds, offset == 1311),
        'rounded_coefficient_outside_10_bits': proof('rounding', z3.unsat, t >= 0, t < 8380417, z3.Or(high < 0, high > 1023)),
        'SIT0002_charge_only_1023': proof('charge endpoint', z3.sat, count == 1023, charge <= 4000000),
        'SIT0002_charge_only_1024_or_more': proof('charge overflow', z3.unsat, count >= 1024, charge <= 4000000),
    }


def native(tmp):
    source = tmp / 'public_scan.c'
    binary = tmp / 'public_scan'
    source.write_text(C_SOURCE, encoding='utf-8')
    flags = ['-loqs', '-lcrypto', '-lm', '-ldl']
    if shutil.which('pkg-config'):
        probe = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'], capture_output=True, text=True)
        if probe.returncode == 0:
            flags = shlex.split(probe.stdout)
    subprocess.run(['cc', '-std=c11', '-O2', '-fstack-clash-protection', '-Wl,-z,now', str(source), '-o', str(binary), *flags, '-pthread'], check=True)
    run = subprocess.run([str(binary)], cwd=tmp, stdout=subprocess.PIPE, text=True, check=True)
    return json.loads(run.stdout)


def archive(tmp):
    path = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    marker = '// release_mldsa44_public_only_restore_z3: verified scan'
    entry = '\n'.join([
        marker, '= ' + TITLE,
        'Turn 2289 restored the 1,312-byte public key and 2,560-byte secret key from each of 16 test seeds on a 16,384-byte guarded host stack. Public-key recognition has a smaller working set. The release replay streams each matrix entry from SHAKE128 and regenerates one secret polynomial for each matrix column in each row. It uses two 256-coefficient buffers totaling 2,048 bytes.',
        'On the tested Linux host, the scan returned the exact liboqs public key for all 32 public seed fixtures inside an 8,192-byte stack bounded by inaccessible pages. The driver checked 32 signatures with the regenerated keys and rejected all 32 changed digests. The stack bound covers the scan. The liboqs oracle, signature checks and context-switch driver run separately. Device RAM, leakage, HD seed derivation and end-to-end signing remain open.',
        'Turn 2282 separately exercised signing on a 32,768-byte guarded host stack. Turn 2284 exercised public signature self-check on 12,288 bytes with a maximum observed written span of 7,984 bytes. Wallet implementations must account for live buffers when composing these stages.',
        'SIT-BIP-0002 retains the frozen 3,973 WU disclosure and 3,907 WU reference in this replay. With one disclosure, the charge alone permits 1,023 checks and excludes 1,024. Transaction and block overhead must also fit. Native block-shaped verification pricing remains under the RT-Q3D veto.',
    ]) + '\n'
    with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as handle:
        candidate = Path(handle.name)
    try:
        directory = os.open(path.parent, os.O_RDONLY)
        try:
            fcntl.flock(directory, fcntl.LOCK_EX)
            old = path.read_bytes()
            addition = entry.encode('utf-8')
            present = marker.encode() in old
            if present and (old.count(marker.encode()) != 1 or addition not in old):
                raise RuntimeError('existing archive entry differs; reconcile before replacing')
            candidate.write_bytes(old if present else old + b'\n\n' + addition)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(tmp / 'draft-check.pdf')], cwd=ROOT, check=True)
            if path.read_bytes() != old:
                raise RuntimeError('draft changed during compilation; rerun against new text')
            if not present:
                shutil.copymode(path, candidate)
                os.replace(candidate, path)
            return 'already present' if present else 'updated'
        finally:
            os.close(directory)
    finally:
        candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
    digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
    if digest != PUBLIC_HASH:
        raise RuntimeError('v1.3 PDF digest differs from the public receipt')
    with tempfile.TemporaryDirectory() as name:
        tmp = Path(name)
        proofs = formal()
        scan = native(tmp)
        if (scan['fixtures'], scan['valid_checks'], scan['changed_digest_rejections'], scan['guarded_stack_B'], scan['polynomial_buffers_B']) != (32, 32, 32, 8192, 2048):
            raise RuntimeError('native fixture receipt incomplete')
        draft = archive(tmp) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'scan': scan, 'proofs': proofs, 'z3': z3.get_version_string(), 'public_v1.3_sha256': digest, 'draft': draft}, sort_keys=True))


if __name__ == '__main__':
    main()
