/* Measure sign-and-self-check using separate or overlapping key buffers.
 * Immutable enrollment arrays stand in for independently readable device storage.
 * The output signature stays private until the payment function returns success.
 * The experiment measures caller storage. Library stack, heap, device I/O and
 * the immutable enrollment source are outside the reported arena size.
 */
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MSG 32u
#define GUARD 32u
#define TRIALS 8

enum layout { SEPARATE, PHASED };
enum control { VALID, CHANGED_DIGEST, OTHER_ENROLLMENT };

typedef struct {
    uint8_t *allocation, *secret, *public, *message, *signature;
    size_t key_capacity, capacity, released;
} Arena;

typedef struct {
    uint64_t sign_ns, verify_ns, total_ns;
} Timing;

static void require(int ok, const char *message) {
    if (!ok) { fprintf(stderr, "failed: %s\n", message); exit(EXIT_FAILURE); }
}

static uint8_t *reserve(size_t size) {
    uint8_t *p = calloc(size, 1);
    require(p != NULL, "allocation");
    return p;
}

static uint64_t now_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static int pin_cpu(void) {
    cpu_set_t allowed, one;
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "read affinity");
    for (int cpu = 0; cpu < CPU_SETSIZE; ++cpu) {
        if (!CPU_ISSET(cpu, &allowed)) continue;
        CPU_ZERO(&one);
        CPU_SET(cpu, &one);
        require(sched_setaffinity(0, sizeof(one), &one) == 0, "pin CPU");
        return cpu;
    }
    require(0, "empty affinity");
    return -1;
}

static Arena create_arena(const OQS_SIG *alg, enum layout layout) {
    Arena a = {0};
    size_t sk = alg->length_secret_key, pk = alg->length_public_key;
    a.key_capacity = layout == PHASED ? (sk > pk ? sk : pk) : sk + pk;
    a.capacity = a.key_capacity + MSG + alg->length_signature;
    a.allocation = reserve(GUARD + a.capacity + GUARD);
    a.secret = a.allocation + GUARD;
    a.public = layout == PHASED ? a.secret : a.secret + sk;
    a.message = a.secret + a.key_capacity;
    a.signature = a.message + MSG;
    memset(a.allocation, 0xa5, GUARD);
    memset(a.signature + alg->length_signature, 0x5a, GUARD);
    return a;
}

static void check_guards(const Arena *a) {
    for (size_t i = 0; i < GUARD; ++i) {
        require(a->allocation[i] == 0xa5, "leading guard");
        require(a->allocation[GUARD + a->capacity + i] == 0x5a, "trailing guard");
    }
}

static void check_zero(const uint8_t *p, size_t n) {
    for (size_t i = 0; i < n; ++i) require(p[i] == 0, "uncleared buffer");
}

static int payment(const OQS_SIG *alg, Arena *a, const uint8_t *sk,
                   const uint8_t *enrolled_pk, const uint8_t digest[MSG],
                   enum control control, const uint8_t *other_pk, Timing *timing) {
    size_t length = 0;
    a->released = 0;
    uint64_t start = now_ns();
    memcpy(a->message, digest, MSG);
    memcpy(a->secret, sk, alg->length_secret_key);
    uint64_t sign_start = now_ns();
    OQS_STATUS signed_ok = OQS_SIG_sign(alg, a->signature, &length, a->message, MSG, a->secret);
    uint64_t sign_end = now_ns();
    OQS_MEM_cleanse(a->secret, alg->length_secret_key);
    if (signed_ok != OQS_SUCCESS || length == 0 || length > alg->length_signature) {
        OQS_MEM_cleanse(a->secret, a->capacity);
        return -1;
    }
    /* Test the erasure on untimed control calls before overwriting the region. */
    if (timing == NULL) check_zero(a->secret, alg->length_secret_key);
    memcpy(a->public, control == OTHER_ENROLLMENT ? other_pk : enrolled_pk, alg->length_public_key);
    if (control == CHANGED_DIGEST) a->message[0] ^= 1;
    uint64_t verify_start = now_ns();
    OQS_STATUS verified = OQS_SIG_verify(alg, a->message, MSG, a->signature, length, a->public);
    uint64_t verify_end = now_ns();
    if (verified == OQS_SUCCESS) a->released = length;
    else OQS_MEM_cleanse(a->signature, alg->length_signature);
    if (timing != NULL) {
        timing->sign_ns = sign_end - sign_start;
        timing->verify_ns = verify_end - verify_start;
        timing->total_ns = now_ns() - start;
    }
    return verified == OQS_SUCCESS;
}

static int compare_time(const void *left, const void *right) {
    uint64_t a = *(const uint64_t *)left, b = *(const uint64_t *)right;
    return (a > b) - (a < b);
}

static double median_ms(uint64_t values[TRIALS]) {
    qsort(values, TRIALS, sizeof(*values), compare_time);
    return (values[TRIALS / 2 - 1] / 2.0 + values[TRIALS / 2] / 2.0) / 1e6;
}

static void print_times(const Timing rows[TRIALS]) {
    uint64_t sign[TRIALS], verify[TRIALS], total[TRIALS];
    for (int i = 0; i < TRIALS; ++i) {
        sign[i] = rows[i].sign_ns;
        verify[i] = rows[i].verify_ns;
        total[i] = rows[i].total_ns;
    }
    printf("{\"sign_ms\":%.6f,\"verify_ms\":%.6f,\"sign_and_check_ms\":%.6f}",
           median_ms(sign), median_ms(verify), median_ms(total));
}

static void panel(const char *name) {
    OQS_SIG *alg = OQS_SIG_new(name);
    if (!alg) { fprintf(stderr, "missing liboqs algorithm: %s\n", name); exit(EXIT_FAILURE); }
    uint8_t *pk[2], *sk[2];
    for (int k = 0; k < 2; ++k) {
        pk[k] = reserve(alg->length_public_key);
        sk[k] = reserve(alg->length_secret_key);
        require(OQS_SIG_keypair(alg, pk[k], sk[k]) == OQS_SUCCESS, "enrollment");
    }
    require(memcmp(pk[0], pk[1], alg->length_public_key) != 0, "distinct enrollments");
    Arena arena[2] = {create_arena(alg, SEPARATE), create_arena(alg, PHASED)};
    require(arena[SEPARATE].public == arena[SEPARATE].secret + alg->length_secret_key, "separate keys");
    require(arena[PHASED].public == arena[PHASED].secret, "phased keys");
    size_t saving = arena[SEPARATE].capacity - arena[PHASED].capacity;
    size_t smaller_key = alg->length_public_key < alg->length_secret_key ? alg->length_public_key : alg->length_secret_key;
    require(saving == smaller_key, "arena capacity difference");
    Timing samples[2][TRIALS];
    size_t smallest_sig = SIZE_MAX, largest_sig = 0;
    for (int trial = 0; trial < TRIALS; ++trial) {
        uint8_t digest[MSG] = {0};
        memcpy(digest, "Sitoshi signer arena", 20);
        digest[MSG - 1] = (uint8_t)trial;
        int key = (trial / 2) % 2;
        for (int order = 0; order < 2; ++order) {
            int kind = (trial + order) % 2;
            Arena *a = &arena[kind];
            require(payment(alg, a, sk[key], pk[key], digest, VALID, pk[1-key], &samples[kind][trial]) == 1, "valid self-check");
            require(OQS_SIG_verify(alg, digest, MSG, a->signature, a->released, pk[key]) == OQS_SUCCESS, "released bytes");
            if (a->released < smallest_sig) smallest_sig = a->released;
            if (a->released > largest_sig) largest_sig = a->released;
            check_guards(a);
        }
    }
    int rejected = 0;
    for (int key = 0; key < 2; ++key) {
        uint8_t digest[MSG] = {0x73, (uint8_t)key};
        for (int kind = 0; kind < 2; ++kind) {
            Arena *a = &arena[kind];
            for (int fault = CHANGED_DIGEST; fault <= OTHER_ENROLLMENT; ++fault) {
                require(payment(alg, a, sk[key], pk[key], digest, (enum control)fault, pk[1-key], NULL) == 0, "control accepted or signing failed");
                require(a->released == 0, "released length on rejection");
                check_zero(a->signature, alg->length_signature);
                check_guards(a);
                ++rejected;
            }
        }
    }
    printf("{\"algorithm\":\"%s\",\"pk_B\":%zu,\"sk_B\":%zu,\"signature_capacity_B\":%zu,\"observed_signature_B\":[%zu,%zu],\"separate_caller_B\":%zu,\"phased_caller_B\":%zu,\"caller_B_saved\":%zu,\"rejected_controls\":%d,\"separate_median\":",
           alg->method_name, alg->length_public_key, alg->length_secret_key, alg->length_signature,
           smallest_sig, largest_sig, arena[SEPARATE].capacity, arena[PHASED].capacity, saving, rejected);
    print_times(samples[SEPARATE]);
    printf(",\"phased_median\":");
    print_times(samples[PHASED]);
    printf("}");
    for (int i = 0; i < 2; ++i) {
        OQS_MEM_secure_free(sk[i], alg->length_secret_key);
        free(pk[i]);
        OQS_MEM_secure_free(arena[i].allocation, GUARD + arena[i].capacity + GUARD);
    }
    OQS_SIG_free(alg);
}

int main(void) {
    const char *names[] = {"Falcon-padded-512", "ML-DSA-44", "SLH_DSA_PURE_SHA2_128S", "MAYO-1", "SQIsign-p324-3"};
    int cpu = pin_cpu();
    OQS_init();
    printf("{\"schema\":\"sitoshi-signer-phased-keys/1\",\"cpu\":%d,\"liboqs\":\"%s\",\"paired_payments_per_algorithm\":%d,\"results\":[", cpu, OQS_version(), TRIALS);
    for (size_t i = 0; i < sizeof(names) / sizeof(names[0]); ++i) {
        if (i) printf(",");
        panel(names[i]);
    }
    puts("],\"scope\":\"Synthetic payment digests and warm RAM standing in for authenticated enrollment storage. Arena counts include one digest, signature capacity and key workspace. CPU timing excludes external recheck and device I/O. Library stack, heap, physical side channels and whole-device RAM remain unmeasured.\",\"status\":\"passed\"}");
    OQS_destroy();
    return 0;
}
