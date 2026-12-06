/* ML-DSA-44 wallet restore experiment. Public fixtures only. The portable
 * core has no allocator, mutable global state, or dependency on liboqs.
 * This is measurement code. Device leakage and secure erasure are untested.
 * SITOSHI_PORTABLE_ONLY builds just the expansion and fixture functions. */
#define _GNU_SOURCE
#include <stdint.h>
#include <stddef.h>
#include <string.h>

#define Q 8380417
#define N 256
#define PK_BYTES 1312
#define SK_BYTES 2560
#define ETA_BYTES 96

typedef struct {
    uint64_t lane[25];
    unsigned rate, pos;
} Sponge;

static uint64_t rotate64(uint64_t x, unsigned n) {
    return (x << n) | (x >> (64 - n));
}

static void permute(uint64_t a[25]) {
    static const uint64_t rc[24] = {
        0x1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,
        0x808bULL,0x80000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,
        0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,0x8000808bULL,
        0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,
        0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,
        0x800000008000000aULL,0x8000000080008081ULL,0x8000000000008080ULL,
        0x80000001ULL,0x8000000080008008ULL
    };
    static const unsigned dest[24] = {10,7,11,17,18,3,5,16,8,21,24,4,15,23,19,13,12,2,20,14,22,9,6,1};
    static const unsigned rot[24] = {1,3,6,10,15,21,28,36,45,55,2,14,27,41,56,8,25,43,62,18,39,61,20,44};
    uint64_t v[5];
    for (unsigned round = 0; round < 24; ++round) {
        for (unsigned x = 0; x < 5; ++x)
            v[x] = a[x] ^ a[x+5] ^ a[x+10] ^ a[x+15] ^ a[x+20];
        for (unsigned x = 0; x < 5; ++x) {
            uint64_t d = v[(x+4)%5] ^ rotate64(v[(x+1)%5], 1);
            for (unsigned i = x; i < 25; i += 5) a[i] ^= d;
        }
        uint64_t carry = a[1];
        for (unsigned i = 0; i < 24; ++i) {
            uint64_t next = a[dest[i]];
            a[dest[i]] = rotate64(carry, rot[i]);
            carry = next;
        }
        for (unsigned row = 0; row < 25; row += 5) {
            memcpy(v, a + row, sizeof(v));
            for (unsigned x = 0; x < 5; ++x)
                a[row+x] = v[x] ^ ((~v[(x+1)%5]) & v[(x+2)%5]);
        }
        a[0] ^= rc[round];
    }
}

static void sponge_init(Sponge *s, unsigned rate) {
    memset(s, 0, sizeof(*s));
    s->rate = rate;
}

static void xor_byte(Sponge *s, unsigned pos, uint8_t x) {
    s->lane[pos/8] ^= (uint64_t)x << (8*(pos%8));
}

static void absorb(Sponge *s, const uint8_t *p, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        xor_byte(s, s->pos++, p[i]);
        if (s->pos == s->rate) {
            permute(s->lane);
            s->pos = 0;
        }
    }
}

static void finish(Sponge *s) {
    xor_byte(s, s->pos, 0x1f);
    xor_byte(s, s->rate-1, 0x80);
    permute(s->lane);
    s->pos = 0;
}

static uint8_t next_byte(Sponge *s) {
    if (s->pos == s->rate) {
        permute(s->lane);
        s->pos = 0;
    }
    unsigned p = s->pos++;
    return (uint8_t)(s->lane[p/8] >> (8*(p%8)));
}

static void shake_parts(uint8_t *out, size_t len, const uint8_t *a, size_t na,
                        const uint8_t *b, size_t nb) {
    Sponge s;
    sponge_init(&s, 136);
    absorb(&s, a, na);
    absorb(&s, b, nb);
    finish(&s);
    for (size_t i = 0; i < len; ++i) out[i] = next_byte(&s);
}

typedef struct {
    uint8_t *out;
    uint32_t bits;
    unsigned used;
} Packer;

static void pack(Packer *w, unsigned value, unsigned width) {
    w->bits |= (uint32_t)value << w->used;
    w->used += width;
    while (w->used >= 8) {
        *w->out++ = (uint8_t)w->bits;
        w->bits >>= 8;
        w->used -= 8;
    }
}

static void sample_eta(uint8_t out[ETA_BYTES], const uint8_t seed[64], unsigned nonce) {
    const uint8_t suffix[2] = {(uint8_t)nonce, (uint8_t)(nonce >> 8)};
    Sponge s;
    Packer w = {out, 0, 0};
    sponge_init(&s, 136);
    absorb(&s, seed, 64);
    absorb(&s, suffix, 2);
    finish(&s);
    unsigned count = 0;
    while (count < N) {
        unsigned byte = next_byte(&s);
        for (unsigned shift = 0; shift < 8 && count < N; shift += 4) {
            unsigned nibble = (byte >> shift) & 15;
            if (nibble < 15) {
                pack(&w, nibble % 5, 3);
                ++count;
            }
        }
    }
}

static int unpack_eta(const uint8_t *p, unsigned i) {
    unsigned offset = 3*i, byte = offset/8, shift = offset%8;
    unsigned value = p[byte] >> shift;
    if (shift > 5) value |= (unsigned)p[byte+1] << (8-shift);
    return 2 - (int)(value & 7);
}

static int32_t mulq(int32_t a, int32_t b) {
    return (int32_t)((int64_t)a*b % Q);
}

static int32_t addq(int32_t a, int32_t b) {
    int32_t c = a+b;
    return c >= Q ? c-Q : c;
}

static int32_t subq(int32_t a, int32_t b) {
    int32_t c = a-b;
    return c < 0 ? c+Q : c;
}

static void make_roots(int32_t roots[N]) {
    int32_t power = 1;
    for (unsigned j = 0; j < N; ++j) {
        unsigned reversed = 0;
        for (unsigned bit = 0; bit < 8; ++bit)
            reversed = (reversed << 1) | ((j >> bit) & 1);
        roots[reversed] = power;
        power = mulq(power, 1753);
    }
}

static void forward(int32_t a[N], const int32_t roots[N]) {
    unsigned index = 0;
    for (unsigned len = N/2; len; len /= 2) {
        for (unsigned start = 0; start < N; start += 2*len) {
            int32_t root = roots[++index];
            for (unsigned j = start; j < start+len; ++j) {
                int32_t u = a[j], v = mulq(root, a[j+len]);
                a[j] = addq(u, v);
                a[j+len] = subq(u, v);
            }
        }
    }
}

static void inverse(int32_t a[N], const int32_t roots[N]) {
    unsigned index = N;
    for (unsigned len = 1; len < N; len *= 2) {
        for (unsigned start = 0; start < N; start += 2*len) {
            int32_t root = Q-roots[--index];
            for (unsigned j = start; j < start+len; ++j) {
                int32_t u = a[j], v = a[j+len];
                a[j] = addq(u, v);
                a[j+len] = mulq(root, subq(u, v));
            }
        }
    }
    for (unsigned j = 0; j < N; ++j) a[j] = mulq(a[j], Q-(Q-1)/N);
}

static void accumulate_entry(int32_t sum[N], const int32_t secret[N],
                             const uint8_t rho[32], unsigned row, unsigned col) {
    const uint8_t suffix[2] = {(uint8_t)col, (uint8_t)row};
    Sponge s;
    sponge_init(&s, 168);
    absorb(&s, rho, 32);
    absorb(&s, suffix, 2);
    finish(&s);
    for (unsigned j = 0; j < N; ) {
        unsigned v = next_byte(&s);
        v |= (unsigned)next_byte(&s) << 8;
        v |= ((unsigned)next_byte(&s) & 127) << 16;
        if (v < Q) {
            sum[j] = addq(sum[j], mulq((int32_t)v, secret[j]));
            ++j;
        }
    }
}

void sitoshi_mldsa44_expand(const uint8_t seed[32], uint8_t pk[PK_BYTES], uint8_t sk[SK_BYTES]) {
    uint8_t expanded[128];
    const uint8_t dimensions[2] = {4, 4};
    int32_t roots[N], sum[N], secret[N];
    shake_parts(expanded, sizeof(expanded), seed, 32, dimensions, 2);
    memcpy(pk, expanded, 32);
    memcpy(sk, expanded, 32);
    memcpy(sk+32, expanded+96, 32);
    uint8_t *eta = sk+128;
    for (unsigned i = 0; i < 8; ++i)
        sample_eta(eta+i*ETA_BYTES, expanded+32, i);
    make_roots(roots);
    for (unsigned row = 0; row < 4; ++row) {
        memset(sum, 0, sizeof(sum));
        for (unsigned col = 0; col < 4; ++col) {
            for (unsigned j = 0; j < N; ++j) {
                int32_t s = unpack_eta(eta+col*ETA_BYTES, j);
                secret[j] = s < 0 ? s+Q : s;
            }
            forward(secret, roots);
            accumulate_entry(sum, secret, expanded, row, col);
        }
        inverse(sum, roots);
        Packer high = {pk+32+row*320, 0, 0};
        Packer low = {eta+8*ETA_BYTES+row*416, 0, 0};
        for (unsigned j = 0; j < N; ++j) {
            int32_t t = sum[j]+unpack_eta(eta+(4+row)*ETA_BYTES, j);
            if (t < 0) t += Q;
            if (t >= Q) t -= Q;
            int32_t hi = (t+4095) >> 13;
            int32_t lo = t-(hi << 13);
            pack(&high, (unsigned)hi, 10);
            pack(&low, (unsigned)(4096-lo), 13);
        }
    }
    shake_parts(sk+64, 64, pk, PK_BYTES, NULL, 0);
}

void sitoshi_restore_fixture(unsigned index, uint8_t seed[32]) {
    for (unsigned j = 0; j < 32; ++j)
        seed[j] = index == 0 ? 0 : (uint8_t)(index*29 + j*(2*index+1));
}

#ifndef SITOSHI_PORTABLE_ONLY
#include <oqs/oqs.h>
#include <pthread.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <sys/mman.h>
#include <unistd.h>

#define CAP 16384
#define REQUIRE(x) do { if (!(x)) { fprintf(stderr, "failed at line %d: %s\n", __LINE__, #x); exit(1); } } while (0)

typedef struct {
    unsigned index;
    uint8_t pk[PK_BYTES], sk[SK_BYTES];
    uint64_t elapsed;
} Result;

static uint64_t cpu_ns(void) {
    struct timespec t;
    REQUIRE(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0);
    return (uint64_t)t.tv_sec*1000000000ULL+(uint64_t)t.tv_nsec;
}

static void *restore_worker(void *arg) {
    Result *r = arg;
    uint8_t seed[32], pk[PK_BYTES], sk[SK_BYTES];
    sitoshi_restore_fixture(r->index, seed);
    uint64_t start = cpu_ns();
    sitoshi_mldsa44_expand(seed, pk, sk);
    r->elapsed = cpu_ns()-start;
    memcpy(r->pk, pk, sizeof(pk));
    memcpy(r->sk, sk, sizeof(sk));
    return NULL;
}

/* The native oracle must consume precisely the fixture as its keygen coins.
 * Install the process-wide callback only while the driver is single-threaded. */
static uint8_t oracle_seed[32];
static size_t consumed;
static void fixture_rng(uint8_t *out, size_t n) {
    REQUIRE(n <= sizeof(oracle_seed)-consumed);
    memcpy(out, oracle_seed+consumed, n);
    consumed += n;
}

static uint64_t native_keypair(OQS_SIG *alg, unsigned index, uint8_t *pk, uint8_t *sk) {
    sitoshi_restore_fixture(index, oracle_seed);
    consumed = 0;
    OQS_randombytes_custom_algorithm(fixture_rng);
    uint64_t start = cpu_ns();
    OQS_STATUS status = OQS_SIG_keypair(alg, pk, sk);
    uint64_t elapsed = cpu_ns()-start;
    REQUIRE(OQS_randombytes_switch_algorithm("system") == OQS_SUCCESS);
    REQUIRE(status == OQS_SUCCESS && consumed == sizeof(oracle_seed));
    return elapsed;
}

static void run_guarded(Result *r, size_t page) {
    size_t region = CAP+2*page;
    uint8_t *base = mmap(NULL, region, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    REQUIRE(base != MAP_FAILED);
    REQUIRE(mprotect(base+page, CAP, PROT_READ|PROT_WRITE) == 0);
    pthread_attr_t attr;
    pthread_t worker;
    REQUIRE(pthread_attr_init(&attr) == 0);
    REQUIRE(pthread_attr_setstack(&attr, base+page, CAP) == 0);
    REQUIRE(pthread_create(&worker, &attr, restore_worker, r) == 0);
    REQUIRE(pthread_join(worker, NULL) == 0);
    REQUIRE(pthread_attr_destroy(&attr) == 0);
    REQUIRE(munmap(base, region) == 0);
}

int main(void) {
    OQS_init();
    OQS_SIG *alg = OQS_SIG_new("ML-DSA-44");
    REQUIRE(alg && alg->length_public_key == PK_BYTES && alg->length_secret_key == SK_BYTES);
    REQUIRE(alg->length_signature == 2420);
    long page = sysconf(_SC_PAGESIZE);
    REQUIRE(page > 0 && CAP % page == 0);
    int cpu = sched_getcpu();
    REQUIRE(cpu >= 0 && cpu < CPU_SETSIZE);
    cpu_set_t affinity;
    CPU_ZERO(&affinity);
    CPU_SET(cpu, &affinity);
    REQUIRE(sched_setaffinity(0, sizeof(affinity), &affinity) == 0);
    uint64_t restore_total = 0, native_total = 0;
    for (unsigned i = 0; i < 16; ++i) {
        Result r = {.index = i};
        uint8_t pk[PK_BYTES], sk[SK_BYTES], sig[2420], msg[32] = {0}, fingerprint[32];
        uint64_t native;
        if (i % 2 == 0) run_guarded(&r, (size_t)page);
        native = native_keypair(alg, i, pk, sk);
        if (i % 2 != 0) run_guarded(&r, (size_t)page);
        REQUIRE(memcmp(pk, r.pk, sizeof(pk)) == 0);
        REQUIRE(memcmp(sk, r.sk, sizeof(sk)) == 0);
        size_t sig_len = 0;
        msg[0] = (uint8_t)i;
        REQUIRE(OQS_SIG_sign(alg, sig, &sig_len, msg, sizeof(msg), r.sk) == OQS_SUCCESS);
        REQUIRE(sig_len == sizeof(sig));
        REQUIRE(OQS_SIG_verify(alg, msg, sizeof(msg), sig, sig_len, r.pk) == OQS_SUCCESS);
        msg[31] ^= 1;
        REQUIRE(OQS_SIG_verify(alg, msg, sizeof(msg), sig, sig_len, r.pk) != OQS_SUCCESS);
        shake_parts(fingerprint, sizeof(fingerprint), pk, sizeof(pk), sk, sizeof(sk));
        printf("{\"public_fixture\":%u,\"restore_cpu_ns\":%llu,\"native_keygen_cpu_ns\":%llu,\"pk_sk_shake256_32\":\"", i, (unsigned long long)r.elapsed, (unsigned long long)native);
        for (size_t j = 0; j < sizeof(fingerprint); ++j) printf("%02x", (unsigned)fingerprint[j]);
        puts("\"}");
        restore_total += r.elapsed;
        native_total += native;
    }
    REQUIRE(native_total > 0 && restore_total > 0);
    printf("{\"status\":\"PASS\",\"liboqs\":\"%s\",\"cpu\":%d,\"public_fixtures\":16,\"guarded_stack_B\":%d,\"seed_B\":32,\"pk_B\":%d,\"sk_B\":%d,\"restore_to_native_total_cpu_ratio\":%.6f,\"scope\":\"ML-DSA key seed to encoded keys on one host. HD derivation, signing, oracle, driver and device leakage outside guard.\"}\n", OQS_version(), cpu, CAP, PK_BYTES, SK_BYTES, (double)restore_total/(double)native_total);
    OQS_SIG_free(alg);
    OQS_destroy();
    return 0;
}
#endif
