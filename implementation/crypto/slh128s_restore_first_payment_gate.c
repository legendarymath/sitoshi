#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <inttypes.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Single-threaded Linux benchmark. All enrollment keys are ephemeral. */
enum { N = 16, PK = 32, SK = 64, ENTROPY = 48, SIG = 7856, FIXTURES = 4, ROUNDS = 4, PAIRS = FIXTURES * ROUNDS };
enum result { ACCEPT, DESCRIPTOR_MISMATCH, ROOT_MISMATCH, SIGNATURE_INVALID };
enum schedule { REBUILD_FIRST, VERIFY_FIRST_PAYMENT };
struct enrollment { uint8_t pk[PK], sk[SK]; };
struct delivery { size_t len; uint8_t bytes[SIG]; };
struct sample { int64_t eager, deferred, delta; };
static uint8_t keygen_entropy[ENTROPY];
static size_t entropy_used;

static void check(int condition, const char *message) {
    if (!condition) { fprintf(stderr, "FAIL: %s\n", message); exit(EXIT_FAILURE); }
}

static int pin_core(void) {
    cpu_set_t allowed, selected;
    check(sched_getaffinity(0, sizeof allowed, &allowed) == 0, "read CPU affinity");
    for (int i = 0; i < CPU_SETSIZE; ++i) {
        if (!CPU_ISSET(i, &allowed)) continue;
        CPU_ZERO(&selected);
        CPU_SET(i, &selected);
        check(sched_setaffinity(0, sizeof selected, &selected) == 0, "pin CPU");
        return i;
    }
    check(0, "empty CPU affinity");
    return -1;
}

static int64_t now_ns(void) {
    struct timespec t;
    check(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread CPU clock");
    return (int64_t)t.tv_sec * INT64_C(1000000000) + t.tv_nsec;
}

/* Feed the three saved key-generation fields to stock keygen. The callback
 * is confined to this test process and is removed before any signing call. */
static void replay_entropy(uint8_t *out, size_t count) {
    check(count <= ENTROPY - entropy_used, "stock keygen requested extra entropy");
    memcpy(out, keygen_entropy + entropy_used, count);
    entropy_used += count;
}

static void rebuild(const OQS_SIG *alg, const uint8_t seed[N], const uint8_t prf[N],
                    const uint8_t public_seed[N], struct enrollment *key) {
    memcpy(keygen_entropy, seed, N);
    memcpy(keygen_entropy + N, prf, N);
    memcpy(keygen_entropy + 2*N, public_seed, N);
    entropy_used = 0;
    OQS_randombytes_custom_algorithm(replay_entropy);
    OQS_STATUS rc = OQS_SIG_keypair(alg, key->pk, key->sk);
    check(OQS_randombytes_switch_algorithm("system") == OQS_SUCCESS, "restore system RNG");
    check(rc == OQS_SUCCESS && entropy_used == ENTROPY, "stock keygen replay profile");
    check(memcmp(key->sk, keygen_entropy, ENTROPY) == 0, "keygen entropy field order");
    check(memcmp(key->sk + 2*N, key->pk, PK) == 0, "stock public key layout");
    OQS_MEM_cleanse(keygen_entropy, sizeof keygen_entropy);
}

/* pinned_pk models a key authenticated at enrollment, independently of the
 * restore input. The caller receives signature bytes only after verification. */
static enum result restore_payment(const OQS_SIG *alg, enum schedule mode,
        const uint8_t seed[N], const uint8_t prf[N], const uint8_t descriptor[PK],
        const uint8_t pinned_pk[PK], const uint8_t payment[32], struct delivery *out) {
    out->len = 0;
    if (memcmp(descriptor, pinned_pk, PK) != 0) return DESCRIPTOR_MISMATCH;
    struct enrollment restored;
    uint8_t pending[SIG];
    size_t length = 0;
    enum result rc = ROOT_MISMATCH;
    if (mode == REBUILD_FIRST) {
        rebuild(alg, seed, prf, descriptor, &restored);
        if (memcmp(restored.pk, pinned_pk, PK) != 0) goto done;
    } else {
        memcpy(restored.sk, seed, N);
        memcpy(restored.sk + N, prf, N);
        memcpy(restored.sk + 2*N, descriptor, PK);
    }
    check(OQS_SIG_sign(alg, pending, &length, payment, 32, restored.sk) == OQS_SUCCESS,
          "stock signing failed");
    check(length == SIG, "unexpected signature size");
    rc = SIGNATURE_INVALID;
    if (OQS_SIG_verify(alg, payment, 32, pending, length, pinned_pk) != OQS_SUCCESS) goto done;
    memcpy(out->bytes, pending, length);
    out->len = length;
    rc = ACCEPT;
done:
    OQS_MEM_cleanse(restored.sk, sizeof restored.sk);
    OQS_MEM_cleanse(pending, sizeof pending);
    return rc;
}

static void rejected(const OQS_SIG *alg, enum schedule mode, enum result expected,
        const uint8_t seed[N], const uint8_t prf[N], const uint8_t descriptor[PK],
        const uint8_t pinned_pk[PK], const uint8_t payment[32]) {
    struct delivery out;
    memset(out.bytes, 0xa5, sizeof out.bytes);
    out.len = SIG;
    check(restore_payment(alg, mode, seed, prf, descriptor, pinned_pk, payment, &out) == expected,
          "incorrect rejection stage");
    check(out.len == 0, "failure returned a signature length");
    for (size_t i = 0; i < sizeof out.bytes; ++i)
        check(out.bytes[i] == 0xa5, "failure wrote to signature destination");
}

static int64_t time_payment(const OQS_SIG *alg, enum schedule mode, const struct enrollment *key,
                            const uint8_t prf[N], const uint8_t payment[32]) {
    struct delivery out;
    uint8_t changed[32];
    memcpy(changed, payment, sizeof changed);
    changed[0] ^= 1;
    int64_t start = now_ns();
    enum result rc = restore_payment(alg, mode, key->sk, prf, key->pk, key->pk, payment, &out);
    int64_t elapsed = now_ns() - start;
    check(rc == ACCEPT && out.len == SIG, "first restored payment rejected");
    check(OQS_SIG_verify(alg, payment, 32, out.bytes, out.len, key->pk) == OQS_SUCCESS,
          "delivered bytes failed enrollment-key verification");
    check(OQS_SIG_verify(alg, changed, 32, out.bytes, out.len, key->pk) != OQS_SUCCESS,
          "changed payment accepted");
    return elapsed;
}

static int order_i64(const void *a, const void *b) {
    int64_t x = *(const int64_t *)a, y = *(const int64_t *)b;
    return (x > y) - (x < y);
}

int main(void) {
    int core = pin_core();
    OQS_init();
    OQS_SIG *alg = OQS_SIG_new("SLH_DSA_PURE_SHA2_128S");
    if (!alg) alg = OQS_SIG_new("SLH-DSA-SHA2-128s");
    check(alg != NULL, "enable pure SLH-DSA-SHA2-128s");
    check(alg->length_public_key == PK && alg->length_secret_key == SK &&
          alg->length_signature == SIG, "unexpected SLH dimensions");
    struct enrollment keys[FIXTURES];
    struct sample samples[PAIRS];
    int64_t deltas[PAIRS];
    int faster = 0, failure_checks = 0;
    for (int f = 0; f < FIXTURES; ++f) {
        struct enrollment rebuilt;
        check(OQS_SIG_keypair(alg, keys[f].pk, keys[f].sk) == OQS_SUCCESS, "stock enrollment");
        rebuild(alg, keys[f].sk, keys[f].sk + N, keys[f].pk, &rebuilt);
        check(memcmp(rebuilt.pk, keys[f].pk, PK) == 0 && memcmp(rebuilt.sk, keys[f].sk, SK) == 0,
              "native rebuild failed exact enrollment control");
        OQS_MEM_cleanse(rebuilt.sk, SK);
        for (int j = 0; j < f; ++j) check(memcmp(keys[j].pk, keys[f].pk, PK) != 0, "duplicate enrollment");
    }
    for (int f = 0; f < FIXTURES; ++f) {
        const struct enrollment *key = &keys[f], *other = &keys[(f+1)%FIXTURES];
        uint8_t prf[N], bad_seed[N], payment[32];
        memcpy(bad_seed, key->sk, N);
        bad_seed[0] ^= 1;
        OQS_randombytes(prf, N);
        OQS_randombytes(payment, sizeof payment);
        for (int m = 0; m < 2; ++m) {
            enum schedule mode = (enum schedule)m;
            rejected(alg, mode, DESCRIPTOR_MISMATCH, other->sk, prf, other->pk, key->pk, payment);
            rejected(alg, mode, m == REBUILD_FIRST ? ROOT_MISMATCH : SIGNATURE_INVALID,
                     bad_seed, prf, key->pk, key->pk, payment);
            failure_checks += 2;
        }
        for (int r = 0; r < ROUNDS; ++r) {
            int i = f*ROUNDS + r;
            OQS_randombytes(prf, N);
            check(memcmp(prf, key->sk + N, N) != 0, "replacement PRF key matches enrollment");
            OQS_randombytes(payment, sizeof payment);
            int first = (f+r)%2;
            int64_t ns[2];
            for (int j = 0; j < 2; ++j) {
                int mode = (first+j)%2;
                ns[mode] = time_payment(alg, (enum schedule)mode, key, prf, payment);
            }
            deltas[i] = ns[REBUILD_FIRST] - ns[VERIFY_FIRST_PAYMENT];
            samples[i] = (struct sample){ ns[REBUILD_FIRST], ns[VERIFY_FIRST_PAYMENT], deltas[i] };
            faster += deltas[i] > 0;
        }
        OQS_MEM_cleanse(prf, N);
        OQS_MEM_cleanse(bad_seed, N);
    }
    qsort(deltas, PAIRS, sizeof deltas[0], order_i64);
    double median = 0.5*((double)deltas[PAIRS/2-1]+(double)deltas[PAIRS/2]);
    printf("{\"status\":\"PASS\",\"liboqs\":\"%s\",\"method\":\"%s\",\"core\":%d,", OQS_version(), alg->method_name, core);
    printf("\"enrollments\":%d,\"released_signatures_verified\":%d,\"changed_payment_rejections\":%d,\"failures_with_destination_untouched\":%d,", FIXTURES, 2*PAIRS, 2*PAIRS, failure_checks);
    printf("\"median_paired_rebuild_minus_deferred_ns\":%.1f,\"deferred_faster_pairs\":%d,\"pairs\":[", median, faster);
    for (int i = 0; i < PAIRS; ++i) {
        printf("%s{\"fixture\":%d,\"round\":%d,\"rebuild_ns\":%" PRId64 ",\"deferred_ns\":%" PRId64 ",\"saved_ns\":%" PRId64 "}", i ? "," : "", i/ROUNDS, i%ROUNDS, samples[i].eager, samples[i].deferred, samples[i].delta);
    }
    puts("],\"scope\":\"Both schedules sign and verify before delivery. Rebuild timing includes native keygen and its entropy adapter. Times exclude backup entry, descriptor authentication and restoration entropy collection. A damaged secret seed incurs a signing attempt in the deferred schedule. This measures host CPU time for stock signature messages. Physical signer leakage, power-loss behavior, and security under repeated PRF-key replacement remain open.\"}");
    for (int f = 0; f < FIXTURES; ++f) OQS_MEM_cleanse(keys[f].sk, SK);
    OQS_SIG_free(alg);
    OQS_destroy();
    return 0;
}
