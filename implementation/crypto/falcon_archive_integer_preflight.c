/* Offline Falcon-padded-512 archive experiment. All fixture keys are public.
 * The caller supplies the public key from an independent funding record.
 * This checks encoding and algebraic consistency. It does not certify sampler
 * quality, secret-key provenance, constant-time execution or device safety.
 */
#define _POSIX_C_SOURCE 200809L
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { N = 512, Q = 12289, PK = 897, SK = 1281, SIG = 666,
       SMALL_BYTES = 384, BIG_OFFSET = 1 + 2 * SMALL_BYTES,
       PANELS = 4, SAMPLES = 15 };
enum result { GOOD, BAD_LENGTH, BAD_ENCODING, NONUNIT, WRONG_FUNDING_KEY,
              BIG_G_RANGE, WRONG_DETERMINANT };
struct workspace {
    int8_t f[N], g[N], big_f[N], big_g[N];
    uint16_t h[N];
};

static void require(int condition, const char *reason) {
    if (!condition) { fprintf(stderr, "FAIL: %s\n", reason); exit(1); }
}

/* All three packed fields end exactly on byte boundaries. */
static unsigned read_bits(const uint8_t *s, unsigned index, unsigned width) {
    unsigned start = index * width, value = 0;
    for (unsigned j = start; j < start + width; ++j)
        value = 2 * value + ((s[j / 8] >> (7 - j % 8)) & 1u);
    return value;
}

static int signed_field(unsigned raw, unsigned width) {
    int modulus = 1 << width;
    return raw >= (unsigned)(modulus / 2) ? (int)raw - modulus : (int)raw;
}

static int mod_q(int32_t a) {
    int r = a % Q;
    return r < 0 ? r + Q : r;
}

static unsigned power_q(unsigned a, unsigned e) {
    unsigned b = 1;
    while (e) {
        if (e & 1u) b = b * a % Q;
        a = a * a % Q;
        e >>= 1;
    }
    return b;
}

/* root has order 1024, so its odd powers are all roots of X^512+1. */
static int is_unit(const int8_t f[N], unsigned root) {
    unsigned step = root * root % Q, x = root;
    for (unsigned k = 0; k < N; ++k, x = x * step % Q) {
        int value = 0;
        for (int i = N - 1; i >= 0; --i)
            value = mod_q(value * (int)x + f[i]);
        if (value == 0) return 0;
    }
    return 1;
}

static enum result inspect(const uint8_t *pk, size_t pk_len,
                           const uint8_t *sk, size_t sk_len,
                           struct workspace *w, unsigned root) {
    if (pk_len != PK || sk_len != SK) return BAD_LENGTH;
    if (pk[0] != 0x09 || sk[0] != 0x59) return BAD_ENCODING;
    for (unsigned i = 0; i < N; ++i) {
        unsigned h = read_bits(pk + 1, i, 14);
        int f = signed_field(read_bits(sk + 1, i, 6), 6);
        int g = signed_field(read_bits(sk + 1 + SMALL_BYTES, i, 6), 6);
        int big_f = signed_field(sk[BIG_OFFSET + i], 8);
        if (h >= Q || f == -32 || g == -32 || big_f == -128) return BAD_ENCODING;
        w->h[i] = (uint16_t)h;
        w->f[i] = (int8_t)f;
        w->g[i] = (int8_t)g;
        w->big_f[i] = (int8_t)big_f;
    }
    if (!is_unit(w->f, root)) return NONUNIT;
    /* Negacyclic products. The largest modular accumulator is bounded by
     * 512 * 127 * 12288, which fits int32_t before reduction. */
    for (int k = 0; k < N; ++k) {
        int32_t fh = 0, big_fh = 0;
        for (int i = 0; i < N; ++i) {
            int j = k - i;
            int h = j >= 0 ? (int)w->h[j] : -(int)w->h[j + N];
            fh += w->f[i] * h;
            big_fh += w->big_f[i] * h;
        }
        if (mod_q(fh) != mod_q(w->g[k])) return WRONG_FUNDING_KEY;
        int big_g = mod_q(big_fh);
        if (big_g > Q / 2) big_g -= Q;
        if (big_g < -127 || big_g > 127) return BIG_G_RANGE;
        w->big_g[k] = (int8_t)big_g;
    }
    /* This equality is over the integers modulo X^512+1. Reducing its
     * coefficients modulo q would discard the distinction between 0,+q,-q. */
    for (int k = 0; k < N; ++k) {
        int32_t determinant = 0;
        for (int i = 0; i < N; ++i) {
            int j = k - i, sign = 1;
            if (j < 0) { j += N; sign = -1; }
            determinant += sign * (w->f[i] * w->big_g[j] - w->g[i] * w->big_f[j]);
        }
        if (determinant != (k == 0 ? Q : 0)) return WRONG_DETERMINANT;
    }
    return GOOD;
}

/* Deterministic SHA-256 counter stream for public fixtures in this process. */
static uint8_t panel_id, rng_block[SHA256_DIGEST_LENGTH];
static unsigned rng_pos = SHA256_DIGEST_LENGTH;
static uint64_t rng_counter;
static void fixture_rng(uint8_t *out, size_t len) {
    while (len) {
        if (rng_pos == sizeof rng_block) {
            uint8_t input[32] = "Sitoshi Falcon archive";
            input[23] = panel_id;
            for (unsigned j = 0; j < 8; ++j)
                input[24 + j] = (uint8_t)(rng_counter >> (56 - 8 * j));
            require(SHA256(input, sizeof input, rng_block) != NULL, "fixture digest");
            ++rng_counter;
            rng_pos = 0;
        }
        size_t take = sizeof rng_block - rng_pos;
        if (take > len) take = len;
        memcpy(out, rng_block + rng_pos, take);
        out += take; len -= take; rng_pos += (unsigned)take;
    }
}

static uint64_t cpu_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread CPU clock");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static int order_ns(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

int main(void) {
    OQS_init();
    OQS_SIG *alg = OQS_SIG_new("Falcon-padded-512");
    require(alg && alg->length_public_key == PK && alg->length_secret_key == SK &&
            alg->length_signature == SIG, "Falcon-padded-512 framing");
    unsigned root = 2;
    while (root < Q && power_q(root, N) != Q - 1) ++root;
    require(root < Q, "primitive root of order 1024");
    OQS_randombytes_custom_algorithm(fixture_rng);
    uint8_t pk[PANELS][PK], sk[PANELS][SK];
    for (unsigned p = 0; p < PANELS; ++p) {
        panel_id = (uint8_t)p; rng_counter = 0; rng_pos = sizeof rng_block;
        require(OQS_SIG_keypair(alg, pk[p], sk[p]) == OQS_SUCCESS, "fixture keypair");
    }
    struct workspace w;
    enum result (*volatile timed_check)(const uint8_t *, size_t, const uint8_t *,
        size_t, struct workspace *, unsigned) = inspect;
    printf("{\"liboqs\":\"%s\",\"explicit_checker_workspace_bytes\":%zu,\"panels\":[",
           OQS_version(), sizeof w);
    for (unsigned p = 0; p < PANELS; ++p) {
        uint8_t copy[SK], sig[SIG], hash[SHA256_DIGEST_LENGTH];
        const uint8_t message[] = {0x53, 0x49, 0x54, (uint8_t)p};
        size_t sig_len = 0;
        require(OQS_SIG_sign(alg, sig, &sig_len, message, sizeof message, sk[p]) == OQS_SUCCESS &&
                sig_len == SIG && OQS_SIG_verify(alg, message, sizeof message, sig, sig_len, pk[p]) == OQS_SUCCESS,
                "fixture payment sign and verify");
        require(inspect(pk[p], PK, sk[p], SK, &w, root) == GOOD, "valid funded archive");
        require(inspect(pk[p], PK, sk[p], SK - 1, &w, root) == BAD_LENGTH, "truncated archive");
        require(inspect(pk[p], PK - 1, sk[p], SK, &w, root) == BAD_LENGTH, "truncated funding key");
        require(inspect(pk[(p + 1) % PANELS], PK, sk[p], SK, &w, root) == WRONG_FUNDING_KEY,
                "different valid funding key");
        memcpy(copy, sk[p], SK); copy[1] = (uint8_t)((copy[1] & 3u) | 0x80u);
        require(inspect(pk[p], PK, copy, SK, &w, root) == BAD_ENCODING, "forbidden small coefficient");
        memcpy(copy, sk[p], SK); memset(copy + 1, 0, SMALL_BYTES);
        require(inspect(pk[p], PK, copy, SK, &w, root) == NONUNIT, "singular denominator");
        memcpy(copy, sk[p], SK); memset(copy + BIG_OFFSET, 0, N);
        require(inspect(pk[p], PK, copy, SK, &w, root) == WRONG_DETERMINANT, "zero determinant");
        memcpy(copy, sk[p], SK);
        for (unsigned i = BIG_OFFSET; i < SK; ++i) copy[i] = (uint8_t)(0u - copy[i]);
        require(inspect(pk[p], PK, copy, SK, &w, root) == WRONG_DETERMINANT, "negative determinant");
        uint64_t samples[SAMPLES];
        for (unsigned j = 0; j < SAMPLES; ++j) {
            uint64_t start = cpu_ns();
            enum result result = timed_check(pk[p], PK, sk[p], SK, &w, root);
            samples[j] = cpu_ns() - start;
            require(result == GOOD, "timed restore check");
        }
        qsort(samples, SAMPLES, sizeof samples[0], order_ns);
        require(SHA256(pk[p], PK, hash) != NULL, "funding fingerprint");
        printf("%s{\"fixture\":%u,\"funding_sha256\":\"", p ? "," : "", p);
        for (unsigned i = 0; i < sizeof hash; ++i) printf("%02x", (unsigned)hash[i]);
        printf("\",\"median_thread_cpu_ns\":%llu}", (unsigned long long)samples[SAMPLES / 2]);
    }
    printf("],\"negative_controls_per_panel\":7,\"timing_samples_per_panel\":%d,\"status\":\"PASS\"}\n", SAMPLES);
    OQS_SIG_free(alg);
    OQS_destroy();
    return 0;
}
