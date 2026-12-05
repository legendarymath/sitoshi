/* Native liboqs benchmark for a single-threaded wallet's detached-signature release step.
   Link with -pthread because liboqs can use pthread_once internally. */
#define _POSIX_C_SOURCE 200809L
#include <oqs/oqs.h>
#include <ctype.h>
#include <fenv.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/utsname.h>
#include <time.h>

enum { SAMPLES = 9, DIGEST_BYTES = 32 };

struct transport {
    uint8_t *bytes;
    size_t calls;
};

struct report {
    const char *algorithm;
    size_t pk_bytes, sig_bytes;
    uint64_t sign_ns[SAMPLES], release_ns[SAMPLES], total_ns[SAMPLES];
    unsigned rejected[4];
};

static void fail(const char *reason)
{
    fprintf(stderr, "wallet release benchmark failed: %s\n", reason);
    exit(EXIT_FAILURE);
}

static uint64_t now_ns(void)
{
    struct timespec value;
    if (clock_gettime(CLOCK_MONOTONIC, &value) != 0) fail("monotonic clock");
    return (uint64_t)value.tv_sec * UINT64_C(1000000000) + (uint64_t)value.tv_nsec;
}

static void *allocate(size_t size)
{
    void *p = malloc(size);
    if (p == NULL) fail("buffer allocation");
    return p;
}

/* The enrolled algorithm, key and digest come from the approved request. The signer
   owns staged until this returns. The transport callback is represented by one copy. */
static int release_signature(const OQS_SIG *algorithm, const uint8_t *enrolled_key,
                             const uint8_t approved[DIGEST_BYTES], const uint8_t *staged,
                             size_t length, struct transport *output)
{
    if (length != algorithm->length_signature) return 0;
    if (OQS_SIG_verify(algorithm, approved, DIGEST_BYTES, staged, length, enrolled_key) != OQS_SUCCESS)
        return 0;
    memcpy(output->bytes, staged, length);
    output->calls++;
    return 1;
}

static void require_held(const OQS_SIG *algorithm, const uint8_t *pk, const uint8_t *digest,
                         const uint8_t *candidate, size_t length, struct transport *output,
                         const uint8_t *last_released, unsigned *count)
{
    size_t calls = output->calls;
    if (release_signature(algorithm, pk, digest, candidate, length, output)) fail("invalid release");
    if (output->calls != calls || memcmp(output->bytes, last_released, algorithm->length_signature) != 0)
        fail("rejected request touched transport");
    (*count)++;
}

static int is_pure_small_sha2(const char *name)
{
    char normalized[80];
    size_t used = 0;
    for (; *name; ++name) {
        unsigned char c = (unsigned char)*name;
        if (!isalnum(c)) continue;
        if (used + 1 >= sizeof(normalized)) return 0;
        normalized[used++] = (char)toupper(c);
    }
    normalized[used] = 0;
    return strcmp(normalized, "SLHDSAPURESHA2128S") == 0 || strcmp(normalized, "SLHDSASHA2128S") == 0;
}

static const char *slh_provider(void)
{
    for (int i = 0; i < OQS_SIG_alg_count(); ++i) {
        const char *name = OQS_SIG_alg_identifier((size_t)i);
        if (name && is_pure_small_sha2(name) && OQS_SIG_alg_is_enabled(name)) return name;
    }
    fail("pure SLH-DSA-SHA2-128s provider unavailable");
    return NULL;
}

static void measure(const char *name, size_t expected_pk, size_t expected_sig, struct report *r)
{
    OQS_SIG *alg = OQS_SIG_new(name);
    if (!alg) fail(name);
    if (alg->length_public_key != expected_pk || alg->length_signature != expected_sig)
        fail("provider profile length");
    r->algorithm = name;
    r->pk_bytes = alg->length_public_key;
    r->sig_bytes = alg->length_signature;
    uint8_t *pk = allocate(r->pk_bytes), *other_pk = allocate(r->pk_bytes);
    uint8_t *sk = allocate(alg->length_secret_key);
    uint8_t *staged = allocate(r->sig_bytes), *previous = allocate(r->sig_bytes);
    struct transport output = { allocate(r->sig_bytes), 0 };
    if (OQS_SIG_keypair(alg, other_pk, sk) != OQS_SUCCESS || OQS_SIG_keypair(alg, pk, sk) != OQS_SUCCESS)
        fail("key generation");
    if (memcmp(pk, other_pk, r->pk_bytes) == 0) fail("independent key control");

    /* Round zero warms the implementation and supplies the first genuine stale response. */
    for (unsigned round = 0; round <= SAMPLES; ++round) {
        uint8_t approved[DIGEST_BYTES] = {0}, other_digest[DIGEST_BYTES];
        approved[0] = 0x53;
        approved[DIGEST_BYTES - 1] = (uint8_t)round;
        memcpy(other_digest, approved, sizeof approved);
        other_digest[0] ^= 1;
        size_t length = 0, calls = output.calls;
        uint64_t start = now_ns();
        if (OQS_SIG_sign(alg, staged, &length, approved, sizeof approved, sk) != OQS_SUCCESS)
            fail("signing");
        uint64_t signed_at = now_ns();
        if (!release_signature(alg, pk, approved, staged, length, &output)) fail("valid signature withheld");
        uint64_t released_at = now_ns();
        if (output.calls != calls + 1 || memcmp(output.bytes, staged, r->sig_bytes) != 0)
            fail("released bytes differ from verified bytes");
        if (round > 0) {
            size_t row = round - 1;
            r->sign_ns[row] = signed_at - start;
            r->release_ns[row] = released_at - signed_at;
            r->total_ns[row] = released_at - start;
            if (r->sign_ns[row] == 0 || r->release_ns[row] == 0) fail("clock resolution");
            require_held(alg, pk, other_digest, staged, length, &output, staged, &r->rejected[0]);
            require_held(alg, other_pk, approved, staged, length, &output, staged, &r->rejected[1]);
            require_held(alg, pk, approved, staged, length - 1, &output, staged, &r->rejected[2]);
            require_held(alg, pk, approved, previous, r->sig_bytes, &output, staged, &r->rejected[3]);
        }
        memcpy(previous, staged, length);
    }
    OQS_MEM_secure_free(sk, alg->length_secret_key);
    free(pk);
    free(other_pk);
    free(staged);
    free(previous);
    free(output.bytes);
    OQS_SIG_free(alg);
}

static int compare_u64(const void *a, const void *b)
{
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static uint64_t median(const uint64_t times[SAMPLES])
{
    uint64_t sorted[SAMPLES];
    memcpy(sorted, times, sizeof sorted);
    qsort(sorted, SAMPLES, sizeof sorted[0], compare_u64);
    return sorted[SAMPLES / 2];
}

static void print_report(const struct report *r)
{
    printf("{\"algorithm\":\"%s\",\"pk_B\":%zu,\"signature_B\":%zu,", r->algorithm, r->pk_bytes, r->sig_bytes);
    printf("\"median_sign_ns\":%" PRIu64 ",\"median_verify_and_copy_ns\":%" PRIu64 ",\"median_total_ns\":%" PRIu64 ",",
           median(r->sign_ns), median(r->release_ns), median(r->total_ns));
    printf("\"withheld\":{\"wrong_digest\":%u,\"wrong_key\":%u,\"truncated\":%u,\"stale_response\":%u},",
           r->rejected[0], r->rejected[1], r->rejected[2], r->rejected[3]);
    printf("\"samples_ns\":[");
    for (unsigned i = 0; i < SAMPLES; ++i) {
        if (i) putchar(',');
        printf("[%" PRIu64 ",%" PRIu64 ",%" PRIu64 "]", r->sign_ns[i], r->release_ns[i], r->total_ns[i]);
    }
    printf("]}");
}

int main(void)
{
    struct utsname host;
    struct report reports[3] = {0};
    if (uname(&host) != 0) fail("host identification");
    if (fesetround(FE_TONEAREST) != 0 || fegetround() != FE_TONEAREST) fail("round-to-nearest setup");
    OQS_init();
    measure("Falcon-padded-512", 897, 666, &reports[0]);
    measure("ML-DSA-44", 1312, 2420, &reports[1]);
    measure(slh_provider(), 32, 7856, &reports[2]);
    if (fegetround() != FE_TONEAREST) fail("unexpected final rounding mode");
    printf("{\"schema\":\"sitoshi/pq-wallet-verified-release/1\",\"result\":\"PASS\",\"machine\":\"%s\",\"liboqs\":\"%s\",", host.machine, OQS_version());
    printf("\"sample_columns\":[\"sign\",\"verify_and_copy\",\"total\"],\"scope\":\"Native single-thread host, warm keys, fixed-length detached signatures, synthetic 32-byte approved digests, in-memory transport. Negative controls and key generation are outside the timed interval. Sign and verify use the same provider.\",\"algorithms\":[");
    for (unsigned i = 0; i < 3; ++i) {
        if (i) putchar(',');
        print_report(&reports[i]);
    }
    puts("]}");
    OQS_destroy();
    return EXIT_SUCCESS;
}
