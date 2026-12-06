#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <ucontext.h>
#include <unistd.h>

/* Host research harness using public fixtures. The two derivations implement
 * the public-key portion of FIPS 204 ML-DSA.KeyGen_internal. Neither calls
 * liboqs. The native oracle and all signature operations run outside the guard.
 * The seed and short polynomials are secret in a wallet. This timing test
 * makes no side-channel or secure-erasure claim. */
enum { N = 256, Q = 8380417, DIM = 4, PK = 1312, FIXTURES = 16 };
typedef uint32_t Poly[N];
#define NOINLINE __attribute__((noinline))

static void require(int ok, const char *reason) {
    if (!ok) { fprintf(stderr, "%s\n", reason); exit(1); }
}

/* FIPS 202 byte absorption and squeezing, independent of host endianness. */
typedef struct { uint64_t a[25]; unsigned pos, rate; } Xof;
static uint64_t rol(uint64_t v, unsigned k) { return (v << k) | (v >> (64 - k)); }
static void permute(uint64_t a[25]) {
    static const uint64_t rc[24] = {
        0x1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,
        0x808bULL,0x80000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
        0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,
        0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
        0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,
        0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL
    };
    static const unsigned rot[24] = {1,3,6,10,15,21,28,36,45,55,2,14,27,41,56,8,25,43,62,18,39,61,20,44};
    static const unsigned dst[24] = {10,7,11,17,18,3,5,16,8,21,24,4,15,23,19,13,12,2,20,14,22,9,6,1};
    uint64_t col[5];
    for (unsigned r = 0; r < 24; ++r) {
        for (unsigned x = 0; x < 5; ++x) col[x] = a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20];
        for (unsigned x = 0; x < 5; ++x) {
            uint64_t d = col[(x+4)%5] ^ rol(col[(x+1)%5], 1);
            for (unsigned y = 0; y < 25; y += 5) a[y+x] ^= d;
        }
        uint64_t carry = a[1];
        for (unsigned j = 0; j < 24; ++j) {
            uint64_t old = a[dst[j]];
            a[dst[j]] = rol(carry, rot[j]); carry = old;
        }
        for (unsigned y = 0; y < 25; y += 5) {
            memcpy(col, a+y, sizeof col);
            for (unsigned x = 0; x < 5; ++x) a[y+x] = col[x] ^ (~col[(x+1)%5] & col[(x+2)%5]);
        }
        a[0] ^= rc[r];
    }
}
static void inject(Xof *s, unsigned pos, uint8_t b) {
    s->a[pos/8] ^= (uint64_t)b << (8*(pos%8));
}
static void absorb(Xof *s, uint8_t b) {
    inject(s, s->pos++, b);
    if (s->pos == s->rate) { permute(s->a); s->pos = 0; }
}
static void start(Xof *s, unsigned rate, const uint8_t *seed, size_t len, uint8_t lo, uint8_t hi) {
    memset(s, 0, sizeof *s); s->rate = rate;
    for (size_t i = 0; i < len; ++i) absorb(s, seed[i]);
    absorb(s, lo); absorb(s, hi);
    inject(s, s->pos, 0x1f); inject(s, rate-1, 0x80);
    permute(s->a); s->pos = 0;
}
static uint8_t next_byte(Xof *s) {
    if (s->pos == s->rate) { permute(s->a); s->pos = 0; }
    unsigned i = s->pos++;
    return (uint8_t)(s->a[i/8] >> (8*(i%8)));
}

static uint32_t addq(uint32_t a, uint32_t b) { uint32_t t = a+b; return t >= Q ? t-Q : t; }
static uint32_t subq(uint32_t a, uint32_t b) { return a >= b ? a-b : a+Q-b; }
static uint32_t mulq(uint32_t a, uint32_t b) { return (uint32_t)((uint64_t)a*b % Q); }
static void roots(Poly z) {
    uint32_t power = 1;
    for (unsigned i = 0; i < N; ++i) {
        unsigned reverse = 0;
        for (unsigned j = 0; j < 8; ++j) reverse = 2*reverse + ((i >> j) & 1);
        z[reverse] = power; power = mulq(power, 1753);
    }
}
static void forward(Poly a, const Poly z) {
    unsigned m = 0;
    for (unsigned len = 128; len; len /= 2) {
        for (unsigned base = 0; base < N; base += 2*len) {
            uint32_t root = z[++m];
            for (unsigned j = base; j < base+len; ++j) {
                uint32_t u = a[j], v = mulq(root, a[j+len]);
                a[j] = addq(u,v); a[j+len] = subq(u,v);
            }
        }
    }
}
static void inverse(Poly a, const Poly z) {
    unsigned m = N;
    for (unsigned len = 1; len < N; len *= 2) {
        for (unsigned base = 0; base < N; base += 2*len) {
            uint32_t root = Q-z[--m];
            for (unsigned j = base; j < base+len; ++j) {
                uint32_t u = a[j], v = a[j+len];
                a[j] = addq(u,v); a[j+len] = mulq(root, subq(u,v));
            }
        }
    }
    for (unsigned j = 0; j < N; ++j) a[j] = mulq(a[j], Q-(Q-1)/N);
}

typedef struct { Xof x; uint8_t high; unsigned pending; } Noise;
static void noise_start(Noise *n, const uint8_t seed[64], uint8_t nonce) {
    start(&n->x, 136, seed, 64, nonce, 0); n->pending = 0;
}
static uint32_t eta2(Noise *n) {
    for (;;) {
        unsigned t;
        if (n->pending) { t = n->high; n->pending = 0; }
        else {
            uint8_t b = next_byte(&n->x);
            t = b & 15; n->high = b >> 4; n->pending = 1;
        }
        if (t < 15) return subq(2, t%5);
    }
}
static void transformed_secret(Poly out, const uint8_t seed[64], unsigned col, const Poly z) {
    Noise n; noise_start(&n, seed, (uint8_t)col);
    for (unsigned j = 0; j < N; ++j) out[j] = eta2(&n);
    forward(out, z);
}
static void accumulate(Poly row, const Poly secret, const uint8_t rho[32], unsigned r, unsigned c) {
    Xof x; start(&x, 168, rho, 32, (uint8_t)c, (uint8_t)r);
    for (unsigned j = 0; j < N;) {
        uint32_t v = next_byte(&x);
        v |= (uint32_t)next_byte(&x) << 8;
        v |= (uint32_t)(next_byte(&x) & 127) << 16;
        if (v < Q) { row[j] = addq(row[j], mulq(v, secret[j])); ++j; }
    }
}
static void encode_row(uint8_t out[320], const Poly row, const uint8_t seed[64], unsigned r) {
    Noise n; noise_start(&n, seed, (uint8_t)(DIM+r));
    uint32_t bits = 0; unsigned used = 0, pos = 0;
    for (unsigned j = 0; j < N; ++j) {
        uint32_t t = addq(row[j], eta2(&n));
        bits |= ((t+4095) >> 13) << used;
        used += 10;
        while (used >= 8) { out[pos++] = (uint8_t)bits; bits >>= 8; used -= 8; }
    }
}
static NOINLINE void derive(const uint8_t seed[32], uint8_t pk[PK], Poly *buf, int cached) {
    uint8_t expanded[96]; Poly z, row;
    Xof h; start(&h, 136, seed, 32, DIM, DIM);
    for (unsigned i = 0; i < sizeof expanded; ++i) expanded[i] = next_byte(&h);
    memcpy(pk, expanded, 32); roots(z);
    if (cached) for (unsigned c = 0; c < DIM; ++c) transformed_secret(buf[c], expanded+32, c, z);
    for (unsigned r = 0; r < DIM; ++r) {
        memset(row, 0, sizeof row);
        for (unsigned c = 0; c < DIM; ++c) {
            if (!cached) transformed_secret(buf[0], expanded+32, c, z);
            accumulate(row, buf[cached ? c : 0], expanded, r, c);
        }
        inverse(row, z); encode_row(pk+32+320*r, row, expanded+32, r);
    }
}
static NOINLINE void streamed(const uint8_t seed[32], uint8_t pk[PK]) {
    Poly buf[1]; derive(seed, pk, buf, 0);
}
static NOINLINE void retained(const uint8_t seed[32], uint8_t pk[PK]) {
    Poly buf[DIM]; derive(seed, pk, buf, 1);
}

static uint8_t fixture[32], observed[PK];
static int mode;
static uintptr_t stack_low, stack_high;
static ucontext_t caller, worker;
static int inside(const void *ptr, size_t size) {
    uintptr_t p = (uintptr_t)ptr;
    return p >= stack_low && p <= stack_high && size <= stack_high-p;
}
static void entry(void) {
    uint8_t seed[32], pk[PK];
    if (!inside(seed, sizeof seed) || !inside(pk, sizeof pk)) _exit(2);
    memcpy(seed, fixture, sizeof seed);
    if (mode) retained(seed, pk); else streamed(seed, pk);
    memcpy(observed, pk, sizeof pk);
}
static uint64_t cpu_ns(void) {
    struct timespec t; require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "clock_gettime");
    return (uint64_t)t.tv_sec * 1000000000ULL + t.tv_nsec;
}
static uint64_t run_guard(int cached, size_t cap, size_t page) {
    require(cap % page == 0, "guard capacity must be an exact page multiple");
    size_t len = cap + 2*page;
    uint8_t *map = mmap(NULL, len, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    require(map != MAP_FAILED, "mmap");
    uint8_t *base = map+page;
    require(mprotect(base, cap, PROT_READ|PROT_WRITE) == 0, "mprotect");
    memset(base, 0xa5, cap);
    stack_low = (uintptr_t)base; stack_high = stack_low+cap; mode = cached;
    require(getcontext(&worker) == 0, "getcontext");
    worker.uc_stack.ss_sp = base; worker.uc_stack.ss_size = cap;
    worker.uc_stack.ss_flags = 0; worker.uc_link = &caller;
    makecontext(&worker, entry, 0);
    uint64_t before = cpu_ns();
    require(swapcontext(&caller, &worker) == 0, "swapcontext");
    uint64_t elapsed = cpu_ns()-before;
    require(munmap(map, len) == 0, "munmap");
    return elapsed;
}

/* Inject exactly the public fixture into native keygen. Restore the system
 * RNG before signing. A backend taking a different entropy path fails closed. */
static size_t consumed;
static void fixture_random(uint8_t *out, size_t n) {
    require(n <= sizeof fixture-consumed, "native keygen requested extra entropy");
    memcpy(out, fixture+consumed, n); consumed += n;
}
static void select_fixture(unsigned i) {
    memset(fixture, 0, sizeof fixture);
    if (i == 1) memset(fixture, 255, sizeof fixture);
    if (i >= 2 && i < 10) fixture[(i-2)*4] = (uint8_t)(1u << (i-2));
    if (i >= 10) for (unsigned j = 0; j < sizeof fixture; ++j) fixture[j] = (uint8_t)(17*i+29*j);
}
int main(void) {
    cpu_set_t allowed, one; CPU_ZERO(&allowed);
    require(sched_getaffinity(0, sizeof allowed, &allowed) == 0, "getaffinity");
    int cpu = 0; while (cpu < CPU_SETSIZE && !CPU_ISSET(cpu, &allowed)) ++cpu;
    require(cpu < CPU_SETSIZE, "no allowed CPU"); CPU_ZERO(&one); CPU_SET(cpu, &one);
    require(sched_setaffinity(0, sizeof one, &one) == 0, "setaffinity");
    long page = sysconf(_SC_PAGESIZE); require(page > 0, "page size");
    OQS_init(); OQS_SIG *alg = OQS_SIG_new("ML-DSA-44");
    require(alg && alg->length_public_key == PK && alg->length_secret_key == 2560 && alg->length_signature == 2420, "ML-DSA-44 profile");
    uint8_t oracle[PK], previous[PK], sk[2560], sig[2420], msg[32] = {0};
    uint64_t total[2] = {0,0};
    for (unsigned i = 0; i < FIXTURES; ++i) {
        select_fixture(i); consumed = 0;
        OQS_randombytes_custom_algorithm(fixture_random);
        require(OQS_SIG_keypair(alg, oracle, sk) == OQS_SUCCESS && consumed == 32, "native seeded keypair");
        require(OQS_randombytes_switch_algorithm("system") == OQS_SUCCESS, "restore system RNG");
        msg[0] = (uint8_t)i; size_t siglen = 0;
        require(OQS_SIG_sign(alg, sig, &siglen, msg, sizeof msg, sk) == OQS_SUCCESS && siglen == sizeof sig, "native signing");
        uint64_t times[2];
        for (unsigned k = 0; k < 2; ++k) {
            unsigned cached = (i+k)&1;
            memset(observed, 0, sizeof observed);
            times[cached] = run_guard((int)cached, cached ? 16384 : 8192, (size_t)page);
            require(memcmp(oracle, observed, PK) == 0, "restored public key differs from native oracle");
            require(OQS_SIG_verify(alg, msg, sizeof msg, sig, siglen, observed) == OQS_SUCCESS, "restored key failed signature check");
            total[cached] += times[cached];
        }
        if (i) require(OQS_SIG_verify(alg, msg, sizeof msg, sig, siglen, previous) != OQS_SUCCESS, "previous fixture key accepted");
        memcpy(previous, observed, PK);
        printf("{\"fixture\":%u,\"stream_cpu_ns\":%llu,\"cache_cpu_ns\":%llu}\n", i, (unsigned long long)times[0], (unsigned long long)times[1]);
    }
    require(total[0] && total[1], "empty CPU timing");
    printf("{\"status\":\"PASS\",\"liboqs\":\"%s\",\"cpu\":%d,\"fixtures\":%u,\"full_key_comparisons\":%u,\"native_valid_checks\":%u,\"other_key_rejections\":%u,\"stream_stack_cap_B\":8192,\"cache_stack_cap_B\":16384,\"stream_to_cache_total_cpu_ratio\":%.6f,\"scope\":\"seed to public key on a guarded Linux host stack, including seed and output copies and context switches in timing\"}\n", OQS_version(), cpu, (unsigned)FIXTURES, 2u*FIXTURES, 2u*FIXTURES, (unsigned)FIXTURES-1, (double)total[0]/(double)total[1]);
    OQS_MEM_cleanse(sk, sizeof sk); OQS_SIG_free(alg); OQS_destroy(); return 0;
}
