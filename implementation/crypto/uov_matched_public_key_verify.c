#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Native detached-approval benchmark. Enrollment keys and signing randomness
 * are ephemeral. The replay callback is installed only during UOV keygen. */
enum { OWNERS = 256, ROUNDS = 18, COMPACT = 0, EXPANDED = 1, FALCON = 2, SUITES = 3 };
static const char *const names[SUITES] = {"OV-Is-pkc", "OV-Is", "Falcon-padded-512"};
static const char *const labels[SUITES] = {"compact_uov", "expanded_uov", "padded_falcon"};
static unsigned char tape[4096];
static size_t cursor;

typedef struct {
    OQS_SIG *alg;
    unsigned char *keys, *signatures;
    size_t lengths[OWNERS];
} Profile;

static void require(int ok, const char *message) {
    if (!ok) { fprintf(stderr, "%s\n", message); exit(EXIT_FAILURE); }
}

static unsigned char *allocate(size_t count, size_t size) {
    unsigned char *p = calloc(count, size);
    require(p != NULL, "allocation failed");
    return p;
}

static void replay_entropy(uint8_t *out, size_t n) {
    require(n <= sizeof tape - cursor, "keygen consumed more than the fixture entropy buffer");
    memcpy(out, tape + cursor, n);
    cursor += n;
}

static void system_entropy(void) {
    require(OQS_randombytes_switch_algorithm("system") == OQS_SUCCESS, "system RNG unavailable");
}

static int pin_core(void) {
    cpu_set_t allowed, one;
    require(sched_getaffinity(0, sizeof allowed, &allowed) == 0, "cannot read CPU affinity");
    for (int i = 0; i < CPU_SETSIZE; ++i) {
        if (CPU_ISSET(i, &allowed)) {
            CPU_ZERO(&one);
            CPU_SET(i, &one);
            require(sched_setaffinity(0, sizeof one, &one) == 0, "cannot pin benchmark thread");
            return i;
        }
    }
    require(0, "empty CPU affinity");
    return -1;
}

static uint64_t cpu_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread CPU clock unavailable");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static unsigned char *key(const Profile *p, size_t i) {
    return p->keys + i * p->alg->length_public_key;
}

static unsigned char *sig(const Profile *p, size_t i) {
    return p->signatures + i * p->alg->length_signature;
}

static int accepts(const Profile *verifier, const Profile *source, size_t i, size_t owner, const unsigned char message[32]) {
    return OQS_SIG_verify(verifier->alg, message, 32, sig(source, i), source->lengths[i], key(verifier, owner)) == OQS_SUCCESS;
}

static uint64_t verify_sweep(const Profile *verifier, const Profile *source, const unsigned char message[32]) {
    uint64_t begin = cpu_ns();
    for (size_t i = 0; i < OWNERS; ++i)
        require(accepts(verifier, source, i, i, message), "positive sweep check failed");
    uint64_t end = cpu_ns();
    require(end > begin, "no elapsed CPU time");
    return end - begin;
}

static int compare_double(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static double median(const double values[ROUNDS]) {
    double sorted[ROUNDS];
    memcpy(sorted, values, sizeof sorted);
    qsort(sorted, ROUNDS, sizeof sorted[0], compare_double);
    return (sorted[ROUNDS / 2 - 1] + sorted[ROUNDS / 2]) / 2;
}

int main(void) {
    static const int order[6][3] = {{0,1,2},{1,2,0},{2,0,1},{2,1,0},{1,0,2},{0,2,1}};
    Profile p[SUITES] = {0};
    double elapsed[SUITES][ROUNDS];
    size_t entropy_min[2] = {sizeof tape, sizeof tape}, entropy_max[2] = {0};
    size_t cross_forward = 0, cross_reverse = 0, raw_signatures[SUITES] = {0};
    unsigned char message[32], changed[32];
    int core = pin_core();
    OQS_init();
    system_entropy();
    OQS_randombytes(message, sizeof message);
    memcpy(changed, message, sizeof changed);
    changed[0] ^= 1;
    for (int s = 0; s < SUITES; ++s) {
        p[s].alg = OQS_SIG_new(names[s]);
        if (!p[s].alg) { fprintf(stderr, "required liboqs suite unavailable: %s\n", names[s]); return EXIT_FAILURE; }
        p[s].keys = allocate(OWNERS, p[s].alg->length_public_key);
        p[s].signatures = allocate(OWNERS, p[s].alg->length_signature);
    }
    require(p[EXPANDED].alg->length_public_key > p[COMPACT].alg->length_public_key, "expected a larger expanded UOV public key");
    require(p[EXPANDED].alg->length_signature == p[COMPACT].alg->length_signature, "UOV capacities differ");
    for (size_t i = 0; i < OWNERS; ++i) {
        OQS_randombytes(tape, sizeof tape);
        for (int s = 0; s < SUITES; ++s) {
            unsigned char *secret = allocate(1, p[s].alg->length_secret_key);
            if (s != FALCON) { cursor = 0; OQS_randombytes_custom_algorithm(replay_entropy); }
            OQS_STATUS result = OQS_SIG_keypair(p[s].alg, key(&p[s], i), secret);
            if (s != FALCON) {
                system_entropy();
                require(cursor > 0, "UOV keygen did not use replayed entropy");
                if (cursor < entropy_min[s]) entropy_min[s] = cursor;
                if (cursor > entropy_max[s]) entropy_max[s] = cursor;
            }
            require(result == OQS_SUCCESS, "key generation failed");
            result = OQS_SIG_sign(p[s].alg, sig(&p[s], i), &p[s].lengths[i], message, sizeof message, secret);
            OQS_MEM_secure_free(secret, p[s].alg->length_secret_key);
            require(result == OQS_SUCCESS, "signature generation failed");
            require(p[s].lengths[i] == p[s].alg->length_signature, "fixed signature width assumption failed");
            raw_signatures[s] += p[s].lengths[i];
            require(accepts(&p[s], &p[s], i, i, message), "own-key verification failed");
            if (i > 0) require(!accepts(&p[s], &p[s], i, i - 1, message), "wrong owner accepted");
        }
        cross_forward += accepts(&p[EXPANDED], &p[COMPACT], i, i, message);
        cross_reverse += accepts(&p[COMPACT], &p[EXPANDED], i, i, message);
        OQS_MEM_cleanse(tape, sizeof tape);
    }
    int matched = cross_forward == OWNERS && cross_reverse == OWNERS;
    const Profile *sources[SUITES] = {&p[COMPACT], matched ? &p[COMPACT] : &p[EXPANDED], &p[FALCON]};
    for (int s = 0; s < SUITES; ++s) {
        for (size_t i = 0; i < OWNERS; ++i) {
            require(!accepts(&p[s], sources[s], i, i, changed), "changed message accepted");
            require(!accepts(&p[s], sources[s], i, (i + 1) % OWNERS, message), "rotated owner accepted");
        }
        verify_sweep(&p[s], sources[s], message);
    }
    for (int r = 0; r < ROUNDS; ++r) {
        for (int pos = 0; pos < SUITES; ++pos) {
            int s = order[r % 6][pos];
            elapsed[s][r] = (double)verify_sweep(&p[s], sources[s], message);
        }
    }
    printf("{\"status\":\"PASS\",\"liboqs\":\"%s\",\"core\":%d,\"owners\":%d,\"rounds\":%d,", OQS_version(), core, OWNERS, ROUNDS);
    printf("\"compact_signatures_accepted_by_expanded\":%zu,\"expanded_signatures_accepted_by_compact\":%zu,", cross_forward, cross_reverse);
    printf("\"same_uov_signature_bytes_timed\":%s,\"compact_keygen_rng_bytes_min_max\":[%zu,%zu],\"expanded_keygen_rng_bytes_min_max\":[%zu,%zu],", matched ? "true" : "false", entropy_min[0], entropy_max[0], entropy_min[1], entropy_max[1]);
    double expanded_over_compact[ROUNDS];
    for (int r = 0; r < ROUNDS; ++r) expanded_over_compact[r] = elapsed[EXPANDED][r] / elapsed[COMPACT][r];
    printf("\"median_paired_expanded_over_compact\":%.8f,\"profiles\":{", median(expanded_over_compact));
    for (int s = 0; s < SUITES; ++s) {
        double ratios[ROUNDS];
        int within = 0;
        for (int r = 0; r < ROUNDS; ++r) {
            ratios[r] = elapsed[s][r] / elapsed[FALCON][r];
            within += 5 * elapsed[s][r] <= 6 * elapsed[FALCON][r];
        }
        printf("%s\"%s\":{\"suite\":\"%s\",\"raw_public_key_bytes\":%zu,\"raw_signature_bytes\":%zu,\"median_verify_ms\":%.6f,\"median_paired_ratio_to_falcon\":%.8f,\"rounds_within_1_2x\":%d,\"thread_cpu_ns\":[", s ? "," : "", labels[s], names[s], OWNERS * p[s].alg->length_public_key, raw_signatures[s], median(elapsed[s]) / 1e6, median(ratios), within);
        for (int r = 0; r < ROUNDS; ++r) printf("%s%.0f", r ? "," : "", elapsed[s][r]);
        printf("]}");
    }
    printf("},\"scope\":\"Native signature verification over one prehashed message. First enrollment supplies the chosen key format. Reciprocal checks are empirical. No receiver-side expansion, commitment binding, transaction parsing, cold storage IO, device RAM or consensus work bound is measured. If reciprocal checks fail, each native format is timed with its own signatures.\"}\n");
    for (int s = 0; s < SUITES; ++s) { free(p[s].keys); free(p[s].signatures); OQS_SIG_free(p[s].alg); }
    OQS_destroy();
    return EXIT_SUCCESS;
}
