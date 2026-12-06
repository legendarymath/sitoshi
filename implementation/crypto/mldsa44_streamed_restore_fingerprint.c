/* RunPod/Linux research fixture. All seeds are public test data. */
#define _GNU_SOURCE
#define OPENSSL_SUPPRESS_DEPRECATED
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <ucontext.h>
#include <unistd.h>

enum { N = 256, Q = 8380417, STACK_CAP = 8192, FIXTURES = 8 };
static uint8_t fixture_seed[32], measured_pin[32];
static size_t requested_entropy;
static ucontext_t caller, worker;

static void check(int ok, const char *what) {
    if (!ok) { fprintf(stderr, "FAIL: %s\n", what); exit(1); }
}

/* A short-input SHAKE reader. Both rates and every input length are fixed by
   ML-DSA-44. Lane byte access is explicitly little endian. */
typedef struct { uint64_t lane[25]; unsigned rate, pos; } Reader;
static uint64_t rol(uint64_t a, unsigned n) {
    return (a << n) | (a >> ((64 - n) & 63));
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
    for (unsigned r = 0; r < 24; ++r) {
        uint64_t c[5];
        for (unsigned x = 0; x < 5; ++x)
            c[x] = a[x] ^ a[x+5] ^ a[x+10] ^ a[x+15] ^ a[x+20];
        for (unsigned x = 0; x < 5; ++x) {
            uint64_t d = c[(x+4)%5] ^ rol(c[(x+1)%5], 1);
            for (unsigned y = 0; y < 5; ++y) a[x+5*y] ^= d;
        }
        unsigned x = 1, y = 0;
        uint64_t carried = a[1];
        for (unsigned t = 0; t < 24; ++t) {
            unsigned nx = y, ny = (2*x + 3*y)%5;
            uint64_t next = a[nx+5*ny];
            a[nx+5*ny] = rol(carried, ((t+1)*(t+2)/2)&63);
            carried = next; x = nx; y = ny;
        }
        for (y = 0; y < 5; ++y) {
            for (x = 0; x < 5; ++x) c[x] = a[x+5*y];
            for (x = 0; x < 5; ++x) a[x+5*y] = c[x] ^ (~c[(x+1)%5] & c[(x+2)%5]);
        }
        a[0] ^= rc[r];
    }
}
static void xor_byte(Reader *s, unsigned i, uint8_t b) {
    s->lane[i/8] ^= (uint64_t)b << (8*(i%8));
}
static void start(Reader *s, unsigned rate, const uint8_t *src, unsigned len) {
    memset(s, 0, sizeof(*s));
    s->rate = rate;
    for (unsigned i = 0; i < len; ++i) xor_byte(s, i, src[i]);
    xor_byte(s, len, 0x1f); xor_byte(s, rate-1, 0x80);
    permute(s->lane);
}
static unsigned take(Reader *s) {
    if (s->pos == s->rate) { permute(s->lane); s->pos = 0; }
    unsigned i = s->pos++;
    return (unsigned)(s->lane[i/8] >> (8*(i%8))) & 255;
}
static int addq(int a, int b) { int s = a+b; return s >= Q ? s-Q : s; }
static int subq(int a, int b) { return a >= b ? a-b : a+Q-b; }
static int mulq(int a, int b) { return (int)((int64_t)a*b % Q); }
static int root(unsigned index) {
    /* 1753 raised to the eight-bit reversal of the public butterfly index. */
    int v = 1;
    for (unsigned bit = 0; bit < 8; ++bit) {
        v = mulq(v, v);
        if ((index >> bit) & 1) v = mulq(v, 1753);
    }
    return v;
}
static void forward(int a[N]) {
    unsigned k = 0;
    for (unsigned len = N/2; len; len /= 2)
        for (unsigned base = 0; base < N; base += 2*len) {
            int z = root(++k);
            for (unsigned j = base; j < base+len; ++j) {
                int u = a[j], v = mulq(z, a[j+len]);
                a[j] = addq(u,v); a[j+len] = subq(u,v);
            }
        }
}
static void inverse(int a[N]) {
    unsigned k = N;
    for (unsigned len = 1; len < N; len *= 2)
        for (unsigned base = 0; base < N; base += 2*len) {
            int z = Q-root(--k);
            for (unsigned j = base; j < base+len; ++j) {
                int u = a[j], v = a[j+len];
                a[j] = addq(u,v); a[j+len] = mulq(z, subq(u,v));
            }
        }
    for (unsigned j = 0; j < N; ++j) a[j] = mulq(a[j], Q-(Q-1)/N);
}
static void small_poly(int a[N], const uint8_t secret_seed[64], unsigned nonce) {
    uint8_t in[66]; Reader reader;
    memcpy(in, secret_seed, 64); in[64] = nonce & 255; in[65] = nonce >> 8;
    start(&reader, 136, in, sizeof(in));
    unsigned n = 0;
    while (n < N) {
        unsigned b = take(&reader);
        for (unsigned shift = 0; shift <= 4 && n < N; shift += 4) {
            unsigned h = (b >> shift) & 15;
            if (h < 15) {
                int v = 2-(int)(h%5);
                a[n++] = v < 0 ? v+Q : v;
            }
        }
    }
}
static void accumulate(int acc[N], const int secret_ntt[N], const uint8_t rho[32], unsigned row, unsigned col) {
    uint8_t in[34]; Reader reader;
    memcpy(in, rho, 32); in[32] = col; in[33] = row;
    start(&reader, 168, in, sizeof(in));
    for (unsigned j = 0; j < N;) {
        unsigned lo = take(&reader);
        unsigned mid = take(&reader);
        unsigned hi = take(&reader);
        unsigned v = lo | (mid << 8) | ((hi & 127) << 16);
        if (v < Q) { acc[j] = addq(acc[j], mulq((int)v, secret_ntt[j])); ++j; }
    }
}
static void fingerprint(const uint8_t seed[32], uint8_t pin[32]) {
    uint8_t input[34], expanded[96]; Reader reader;
    memcpy(input, seed, 32); input[32] = 4; input[33] = 4;
    start(&reader, 136, input, sizeof(input));
    /* Only rho and rho-prime are needed to reconstruct the public key. */
    for (size_t i = 0; i < sizeof(expanded); ++i) expanded[i] = take(&reader);
    SHA256_CTX hash;
    SHA256_Init(&hash); SHA256_Update(&hash, expanded, 32);
    for (unsigned row = 0; row < 4; ++row) {
        int acc[N] = {0}, poly[N];
        for (unsigned col = 0; col < 4; ++col) {
            small_poly(poly, expanded+32, col); forward(poly);
            accumulate(acc, poly, expanded, row, col);
        }
        inverse(acc); small_poly(poly, expanded+32, 4+row);
        for (unsigned j = 0; j < N; j += 4) {
            uint64_t packed = 0;
            for (unsigned i = 0; i < 4; ++i) {
                unsigned t1 = (unsigned)(addq(acc[j+i], poly[j+i])+4095) >> 13;
                packed |= (uint64_t)t1 << (10*i);
            }
            uint8_t bytes[5];
            for (unsigned i = 0; i < 5; ++i) bytes[i] = (uint8_t)(packed >> (8*i));
            SHA256_Update(&hash, bytes, sizeof(bytes));
        }
    }
    SHA256_Final(pin, &hash);
}
static void on_guarded_stack(void) { fingerprint(fixture_seed, measured_pin); }
static void reference_entropy(uint8_t *out, size_t n) {
    check(n <= sizeof(fixture_seed)-requested_entropy, "unexpected liboqs keygen entropy request");
    memcpy(out, fixture_seed+requested_entropy, n); requested_entropy += n;
}
static long long thread_ns(void) {
    struct timespec t;
    check(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return 1000000000LL*t.tv_sec + t.tv_nsec;
}
static void measure(uint8_t *stack, uint8_t fill, size_t *touched, long long *ns) {
    memset(stack, fill, STACK_CAP);
    check(getcontext(&worker) == 0, "getcontext");
    worker.uc_stack.ss_sp = stack; worker.uc_stack.ss_size = STACK_CAP;
    worker.uc_stack.ss_flags = 0; worker.uc_link = &caller;
    makecontext(&worker, on_guarded_stack, 0);
    long long begin = thread_ns();
    check(swapcontext(&caller, &worker) == 0, "swapcontext");
    *ns = thread_ns()-begin;
    size_t first = 0;
    while (first < STACK_CAP && stack[first] == fill) ++first;
    *touched = STACK_CAP-first;
}
int main(void) {
    cpu_set_t allowed, one; CPU_ZERO(&allowed);
    check(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "read CPU affinity");
    int cpu = 0; while (cpu < CPU_SETSIZE && !CPU_ISSET(cpu, &allowed)) ++cpu;
    check(cpu < CPU_SETSIZE, "empty affinity");
    CPU_ZERO(&one); CPU_SET(cpu, &one);
    check(sched_setaffinity(0, sizeof(one), &one) == 0, "pin CPU");
    long page = sysconf(_SC_PAGESIZE);
    check(page > 0 && STACK_CAP % page == 0, "8 KiB stack requires compatible host page size");
    size_t span = STACK_CAP+2*(size_t)page;
    uint8_t *mapping = mmap(NULL, span, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    check(mapping != MAP_FAILED, "guard mapping");
    uint8_t *stack = mapping+page;
    check(mprotect(stack, STACK_CAP, PROT_READ|PROT_WRITE) == 0, "enable stack");
    OQS_SIG *alg = OQS_SIG_new("ML-DSA-44");
    check(alg && alg->length_public_key == 1312, "ML-DSA-44 oracle");
    uint8_t *pk = malloc(alg->length_public_key), *sk = malloc(alg->length_secret_key);
    check(pk && sk, "oracle buffers");
    uint8_t expected[FIXTURES][32]; size_t marks[FIXTURES][2]; long long times[FIXTURES][2];
    OQS_randombytes_custom_algorithm(reference_entropy);
    for (unsigned f = 0; f < FIXTURES; ++f) {
        for (unsigned j = 0; j < 32; ++j) fixture_seed[j] = (uint8_t)(31*j+17*f);
        requested_entropy = 0;
        check(OQS_SIG_keypair(alg, pk, sk) == OQS_SUCCESS && requested_entropy == 32, "reference keypair");
        check(SHA256(pk, alg->length_public_key, expected[f]) != NULL, "reference digest");
        for (unsigned r = 0; r < 2; ++r) {
            memset(measured_pin, 0, sizeof(measured_pin));
            measure(stack, r ? 0x5a : 0xa5, &marks[f][r], &times[f][r]);
            check(memcmp(expected[f], measured_pin, 32) == 0, "streamed fingerprint differs from liboqs");
            for (unsigned prior = 0; prior < f; ++prior)
                check(memcmp(expected[prior], measured_pin, 32) != 0, "wrong fixture pin matched");
        }
    }
    check(OQS_randombytes_switch_algorithm("system") == OQS_SUCCESS, "restore RNG");
    printf("{\"status\":\"PASS\",\"algorithm\":\"ML-DSA-44\",\"liboqs\":\"%s\",\"cpu\":%d,\"guarded_stack_B\":%d,\"caller_seed_and_pin_B\":64,\"rows\":[", OQS_version(), cpu, STACK_CAP);
    for (unsigned f = 0; f < FIXTURES; ++f)
        printf("%s{\"fixture\":%u,\"touched_stack_lower_bound_B\":[%zu,%zu],\"thread_ns_including_switch\":[%lld,%lld]}", f ? "," : "", f, marks[f][0], marks[f][1], times[f][0], times[f][1]);
    puts("],\"scope\":\"Host public-key reconstruction only. Watermarks include context setup and measure changed bytes. Guard pages enforce stack capacity. Oracle, caller, code and library memory are outside that stack. Requires an independently authenticated expected fingerprint.\"}");
    OQS_MEM_secure_free(sk, alg->length_secret_key); free(pk); OQS_SIG_free(alg);
    check(munmap(mapping, span) == 0, "unmap");
    return 0;
}
