/* Resolved Falcon references on x86. Run the verify_cmd from the repository root.
 * Each payment has a fresh key. The stock and NTT paths read matching shuffled
 * physical slots. A flush applies once before the batch, allowing normal prefetch.
 * The trial excludes disclosure, reference parsing, key insertion and signature
 * generation. A slow or fast ratio is a result; either can pass the self-test.
 */
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <openssl/evp.h>
#include <cpuid.h>
#include <emmintrin.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define N 512u
#define Q 12289u
#define KEYS 1024u
#define PASSES 16u
#define PK 897u
#define SIG 666u
#define MSG 32u
#define ALIGN64 _Alignas(64)

typedef struct { ALIGN64 uint8_t bytes[PK]; } EncodedKey;
typedef struct { ALIGN64 uint16_t values[N]; } EvaluationKey;
typedef struct { uint8_t message[MSG], signature[SIG]; } Payment;
static EncodedKey encoded[KEYS];
static EvaluationKey evaluations[KEYS];
static Payment payments[KEYS];
static unsigned slots[KEYS], reverse_bits[N];
static uint16_t roots[2][N], twists[N], inverse_scale[N];
static volatile uint8_t touch_sink;
static OQS_SIG *algorithm;

static void require(int condition, const char *reason) {
    if (!condition) { fprintf(stderr, "FAIL %s\n", reason); exit(1); }
}

static unsigned power(unsigned base, unsigned exponent) {
    unsigned result = 1;
    while (exponent) {
        if (exponent & 1u) result = result * base % Q;
        base = base * base % Q;
        exponent >>= 1;
    }
    return result;
}

static void make_transform(void) {
    unsigned psi = power(11, (Q - 1) / (2 * N));
    require(power(psi, N) == Q - 1, "negacyclic root order");
    unsigned omega = psi * psi % Q, inv_n = power(N, Q - 2);
    for (unsigned i = 0; i < N; ++i) {
        unsigned reversed = 0;
        for (unsigned bit = 0; bit < 9; ++bit) reversed = 2 * reversed + ((i >> bit) & 1u);
        reverse_bits[i] = reversed;
        twists[i] = power(psi, i);
        inverse_scale[i] = inv_n * power(twists[i], Q - 2) % Q;
    }
    for (unsigned half = 1; half < N; half *= 2) {
        unsigned step = power(omega, N / (2 * half));
        for (unsigned j = 0; j < half; ++j) {
            roots[0][half + j] = power(step, j);
            roots[1][half + j] = power(roots[0][half + j], Q - 2);
        }
    }
}

static void transform(uint16_t a[N], int inverse) {
    if (!inverse) for (unsigned i = 0; i < N; ++i) a[i] = (unsigned)a[i] * twists[i] % Q;
    for (unsigned i = 0; i < N; ++i) {
        unsigned j = reverse_bits[i];
        if (i < j) { uint16_t tmp = a[i]; a[i] = a[j]; a[j] = tmp; }
    }
    for (unsigned half = 1; half < N; half *= 2) {
        for (unsigned start = 0; start < N; start += 2 * half) {
            for (unsigned j = 0; j < half; ++j) {
                unsigned u = a[start + j];
                unsigned v = (unsigned)a[start + j + half] * roots[inverse][half + j] % Q;
                a[start + j] = u + v >= Q ? u + v - Q : u + v;
                a[start + j + half] = u >= v ? u - v : u + Q - v;
            }
        }
    }
    if (inverse) for (unsigned i = 0; i < N; ++i) a[i] = (unsigned)a[i] * inverse_scale[i] % Q;
}

/* MSB-first fields. All caller widths are at most 14 bits. */
typedef struct { const uint8_t *p, *end; uint32_t bits; unsigned left; } Reader;
static int take(Reader *r, unsigned width) {
    while (r->left < width) {
        if (r->p == r->end) return -1;
        r->bits = (r->bits << 8) | *r->p++;
        r->left += 8;
    }
    r->left -= width;
    return (int)((r->bits >> r->left) & ((1u << width) - 1));
}

static void insert(unsigned slot) {
    const uint8_t *key = encoded[slot].bytes;
    require(key[0] == 9, "Falcon-512 public-key tag");
    Reader r = {key + 1, key + PK, 0, 0};
    for (unsigned i = 0; i < N; ++i) {
        int value = take(&r, 14);
        require(value >= 0 && value < (int)Q, "public-key coefficient");
        evaluations[slot].values[i] = (uint16_t)value;
    }
    require(r.p == r.end && r.left == 0, "public-key extent");
    transform(evaluations[slot].values, 0);
}

static int decode_signature(const uint8_t signature[SIG], uint16_t s2[N], uint64_t *norm) {
    if (signature[0] != 0x39) return 0;
    Reader r = {signature + 41, signature + SIG, 0, 0};
    for (unsigned i = 0; i < N; ++i) {
        int first = take(&r, 8);
        if (first < 0) return 0;
        unsigned magnitude = (unsigned)first & 127u;
        int bit;
        while ((bit = take(&r, 1)) == 0) {
            magnitude += 128;
            if (magnitude > 2047) return 0;
        }
        if (bit < 0 || ((first & 128) && !magnitude)) return 0;
        *norm += magnitude * magnitude;
        s2[i] = (first & 128) ? Q - magnitude : magnitude;
    }
    if (r.bits & ((1u << r.left) - 1)) return 0;
    while (r.p < r.end) if (*r.p++) return 0;
    return 1;
}

/* Generate the Falcon challenge from SHAKE256(nonce || message). In the rare
 * event of a short rejection-sampling prefix, regenerate a longer XOF prefix. */
static void challenge(const Payment *p, uint16_t c[N]) {
    uint8_t local[1344], *bytes = local;
    size_t length = sizeof local;
    for (;;) {
        EVP_MD_CTX *ctx = EVP_MD_CTX_new();
        require(ctx && EVP_DigestInit_ex(ctx, EVP_shake256(), NULL) == 1 &&
                EVP_DigestUpdate(ctx, p->signature + 1, 40) == 1 &&
                EVP_DigestUpdate(ctx, p->message, MSG) == 1 &&
                EVP_DigestFinalXOF(ctx, bytes, length) == 1, "SHAKE256");
        EVP_MD_CTX_free(ctx);
        unsigned count = 0;
        for (size_t i = 0; i + 1 < length && count < N; i += 2) {
            unsigned v = 256u * bytes[i] + bytes[i + 1];
            if (v < 5 * Q) c[count++] = v % Q;
        }
        if (bytes != local) free(bytes);
        if (count == N) return;
        require(length <= SIZE_MAX / 2, "XOF length overflow");
        length *= 2;
        bytes = malloc(length);
        require(bytes != NULL, "XOF prefix allocation");
    }
}

static int evaluation_verify(const Payment *p, unsigned slot) {
    uint16_t product[N], c[N];
    uint64_t norm = 0;
    if (!decode_signature(p->signature, product, &norm)) return 0;
    challenge(p, c);
    transform(product, 0);
    for (unsigned i = 0; i < N; ++i)
        product[i] = (unsigned)product[i] * evaluations[slot].values[i] % Q;
    transform(product, 1);
    for (unsigned i = 0; i < N; ++i) {
        int s1 = (int)c[i] - product[i];
        if (s1 > 6144) s1 -= (int)Q;
        if (s1 < -6144) s1 += (int)Q;
        norm += (unsigned)(s1 * s1);
    }
    return norm <= 34034726u;
}

static int stock_verify(const Payment *p, unsigned slot) {
    return OQS_SIG_verify(algorithm, p->message, MSG, p->signature, SIG,
                          encoded[slot].bytes) == OQS_SUCCESS;
}

static void agree(const Payment *p, unsigned slot, int expected) {
    require(stock_verify(p, slot) == expected, "stock decision");
    require(evaluation_verify(p, slot) == expected, "evaluation decision");
}

static void make_fixtures(void) {
    uint32_t seed = 0x03041180u;
    for (unsigned i = 0; i < KEYS; ++i) slots[i] = i;
    for (unsigned i = KEYS - 1; i > 0; --i) {
        seed ^= seed << 13; seed ^= seed >> 17; seed ^= seed << 5;
        unsigned j = seed % (i + 1), tmp = slots[i];
        slots[i] = slots[j]; slots[j] = tmp;
    }
    uint8_t *secret = malloc(algorithm->length_secret_key);
    require(secret != NULL, "secret buffer");
    for (unsigned i = 0; i < KEYS; ++i) {
        Payment *p = &payments[i];
        memcpy(p->message, "Sitoshi FE1 NTT panel", 21);
        p->message[30] = i >> 8; p->message[31] = i & 255u;
        unsigned slot = slots[i];
        require(OQS_SIG_keypair(algorithm, encoded[slot].bytes, secret) == OQS_SUCCESS, "keygen");
        size_t size = 0;
        require(OQS_SIG_sign(algorithm, p->signature, &size, p->message, MSG, secret) == OQS_SUCCESS &&
                size == SIG, "padded signature length");
        insert(slot);
    }
    OQS_MEM_secure_free(secret, algorithm->length_secret_key);
    for (unsigned i = 0; i < KEYS; ++i) {
        const Payment *p = &payments[i];
        agree(p, slots[i], 1);
        agree(p, slots[(i + 1) % KEYS], 0);
        Payment changed = *p;
        changed.message[0] ^= 1; agree(&changed, slots[i], 0);
        changed = *p; changed.signature[1] ^= 1; agree(&changed, slots[i], 0);
    }
}

static int pin_core(void) {
    unsigned a, b, c, d;
    require(__get_cpuid(1, &a, &b, &c, &d) && (d & (1u << 19)) &&
            ((b >> 8) & 255u) * 8u == 64, "requires x86 CLFLUSH with 64-byte lines");
    cpu_set_t allowed, single;
    require(sched_getaffinity(0, sizeof allowed, &allowed) == 0, "get affinity");
    int cpu = 0;
    while (cpu < CPU_SETSIZE && !CPU_ISSET(cpu, &allowed)) ++cpu;
    require(cpu < CPU_SETSIZE, "empty affinity");
    CPU_ZERO(&single); CPU_SET(cpu, &single);
    require(sched_setaffinity(0, sizeof single, &single) == 0, "set affinity");
    return cpu;
}

static void prepare_keys(unsigned n, int eval, int flush) {
    _mm_mfence();
    for (unsigned i = 0; i < n; ++i) {
        unsigned slot = slots[i];
        const uint8_t *p = eval ? (const uint8_t *)evaluations[slot].values : encoded[slot].bytes;
        size_t size = eval ? sizeof evaluations[slot].values : PK;
        for (size_t offset = 0; offset < size; offset += 64) {
            if (flush) _mm_clflush(p + offset);
            else touch_sink ^= *(volatile const uint8_t *)(p + offset);
        }
    }
    _mm_mfence();
}

static uint64_t cpu_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return (uint64_t)t.tv_sec * 1000000000u + (unsigned long)t.tv_nsec;
}

static uint64_t batch(unsigned n, unsigned mode) {
    int eval = mode >= 2;
    prepare_keys(n, eval, mode & 1u);
    uint64_t start = cpu_ns();
    unsigned accepted = 0;
    for (unsigned i = 0; i < n; ++i)
        accepted += eval ? evaluation_verify(&payments[i], slots[i]) : stock_verify(&payments[i], slots[i]);
    uint64_t elapsed = cpu_ns() - start;
    require(accepted == n && elapsed > 0, "timed batch");
    return elapsed;
}

static void profile(unsigned n) {
    static const unsigned order[4][4] = {{0,1,3,2},{1,2,0,3},{2,3,1,0},{3,0,2,1}};
    printf("{\"keys\":%u,\"paired_thread_ns\":[", n);
    double worst = 0;
    unsigned above = 0;
    for (unsigned pass = 0; pass < PASSES; ++pass) {
        uint64_t times[4];
        for (unsigned step = 0; step < 4; ++step) {
            unsigned mode = order[pass % 4][step];
            times[mode] = batch(n, mode);
        }
        double ratio = (double)times[3] / (double)times[0];
        if (ratio > worst) worst = ratio;
        above += 10 * times[3] > 11 * times[0];
        printf("%s[%llu,%llu,%llu,%llu]", pass ? "," : "", (unsigned long long)times[0],
               (unsigned long long)times[1], (unsigned long long)times[2], (unsigned long long)times[3]);
    }
    printf("],\"max_eval_flush_over_stock_touch\":%.9f,\"pairs_above_1p10\":%u}", worst, above);
    fprintf(stderr, "%u keys: flushed evaluations / pre-touched stock max %.6fx; %u/%u above 1.10x\n",
            n, worst, above, PASSES);
}

int main(void) {
    int cpu = pin_core();
    OQS_init();
    algorithm = OQS_SIG_new("Falcon-padded-512");
    require(algorithm && algorithm->length_public_key == PK && algorithm->length_signature == SIG,
            "Falcon-padded-512 dimensions");
    make_transform(); make_fixtures();
    printf("{\"schema\":1,\"status\":\"PASS\",\"architecture\":\"x86_64\",\"cpu\":%d,", cpu);
    printf("\"liboqs\":\"%s\",\"compiler\":\"%s\",\"build_flags\":\"-O3 -std=c11\",", OQS_version(), __VERSION__);
    printf("\"valid_controls_per_verifier\":%u,\"negative_controls_per_verifier\":%u,", KEYS, 3 * KEYS);
    printf("\"key_payload_bytes\":[%u,%zu],\"physical_key_stride_bytes\":[%zu,%zu],", PK,
           sizeof evaluations[0].values, sizeof encoded[0], sizeof evaluations[0]);
    printf("\"columns\":[\"stock_touch\",\"stock_flush\",\"eval_touch\",\"eval_flush\"],");
    printf("\"execution_order_indices\":[[0,1,3,2],[1,2,0,3],[2,3,1,0],[3,0,2,1]],");
    printf("\"scope\":\"Resolved references; independent scalar NTT verifier; key lines prepared once per batch; cache misses are not counted.\",\"profiles\":[");
    profile(32); putchar(','); profile(256); putchar(','); profile(1024); puts("]}");
    OQS_SIG_free(algorithm); OQS_destroy();
    return ferror(stdout) ? 1 : 0;
}
