#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <inttypes.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { KEYS = 8, ROUNDS = 9, REPEATS = 4 };
static const char *const names[] = {
    "Falcon-padded-512", "MAYO-2", "QRUOV-1q31L3-aes",
    "QRUOV-1q31L3-shake", "QRUOV-1q127L3-aes"
};
enum { SUITES = sizeof(names) / sizeof(names[0]), FALCON = 0, MAYO = 1, Q31_AES = 2, Q31_SHAKE = 3, Q127_AES = 4 };

typedef struct {
    uint8_t *pk, *sig;
    size_t sig_len;
    uint8_t message[32];
} Payment;

typedef struct {
    OQS_SIG *alg;
    Payment payments[KEYS];
    uint64_t kg_ns[KEYS], sign_ns[KEYS], verify_ns[ROUNDS];
} Panel;

static void require(int condition, const char *reason) {
    if (!condition) { fprintf(stderr, "FAIL %s\n", reason); exit(EXIT_FAILURE); }
}

static void *allocate(size_t size) {
    void *ptr = malloc(size);
    require(ptr != NULL, "allocation");
    return ptr;
}

static uint64_t now_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread CPU clock");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static int pin_cpu(void) {
    cpu_set_t allowed, selected;
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "read CPU mask");
    for (int cpu = 0; cpu < CPU_SETSIZE; ++cpu) {
        if (!CPU_ISSET(cpu, &allowed)) continue;
        CPU_ZERO(&selected);
        CPU_SET(cpu, &selected);
        require(sched_setaffinity(0, sizeof(selected), &selected) == 0, "pin CPU");
        return cpu;
    }
    require(0, "empty CPU mask");
    return -1;
}

static int order_double(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static double median(double *values, size_t count) {
    qsort(values, count, sizeof(*values), order_double);
    return (values[(count - 1) / 2] + values[count / 2]) / 2;
}

static int accepts(const OQS_SIG *alg, const Payment *p) {
    return OQS_SIG_verify(alg, p->message, sizeof(p->message), p->sig, p->sig_len, p->pk) == OQS_SUCCESS;
}

static void enroll(Panel *panel, const char *name) {
    OQS_SIG *alg = OQS_SIG_new(name);
    require(alg != NULL, name);
    require(strcmp(alg->method_name, name) == 0, "resolved suite identity");
    panel->alg = alg;
    uint8_t *sk = allocate(alg->length_secret_key);
    for (unsigned i = 0; i < KEYS; ++i) {
        Payment *p = &panel->payments[i];
        p->pk = allocate(alg->length_public_key);
        p->sig = allocate(alg->length_signature);
        memcpy(p->message, "Sitoshi QRUOV receipt", sizeof("Sitoshi QRUOV receipt") - 1);
        p->message[31] = (uint8_t)i;
        uint64_t start = now_ns();
        OQS_STATUS rc = OQS_SIG_keypair(alg, p->pk, sk);
        panel->kg_ns[i] = now_ns() - start;
        require(rc == OQS_SUCCESS, "key generation");
        start = now_ns();
        rc = OQS_SIG_sign(alg, p->sig, &p->sig_len, p->message, sizeof(p->message), sk);
        panel->sign_ns[i] = now_ns() - start;
        require(rc == OQS_SUCCESS && p->sig_len > 0 && p->sig_len <= alg->length_signature, "signature output");
        require(accepts(alg, p), "own-profile authorization");
        p->message[30] ^= 1;
        require(!accepts(alg, p), "changed digest accepted");
        p->message[30] ^= 1;
        for (unsigned j = 0; j < i; ++j)
            require(memcmp(panel->payments[j].pk, p->pk, alg->length_public_key) != 0, "repeated enrollment key");
    }
    OQS_MEM_secure_free(sk, alg->length_secret_key);
}

static void take_round(Panel *panel, unsigned r) {
    unsigned valid = 0;
    uint64_t start = now_ns();
    for (unsigned rep = 0; rep < REPEATS; ++rep) {
        for (unsigned j = 0; j < KEYS; ++j) {
            unsigned i = (5 * j + rep + r) % KEYS;
            valid += accepts(panel->alg, &panel->payments[i]);
        }
    }
    panel->verify_ns[r] = now_ns() - start;
    require(valid == REPEATS * KEYS && panel->verify_ns[r] > 0, "native verification round");
}

static void describe(const Panel *p, const Panel *baseline) {
    double kg[KEYS], sign[KEYS], verify[ROUNDS], ratio[ROUNDS];
    size_t min_sig = p->payments[0].sig_len, max_sig = min_sig;
    for (unsigned i = 0; i < KEYS; ++i) {
        kg[i] = (double)p->kg_ns[i];
        sign[i] = (double)p->sign_ns[i];
        size_t n = p->payments[i].sig_len;
        if (n < min_sig) min_sig = n;
        if (n > max_sig) max_sig = n;
    }
    for (unsigned r = 0; r < ROUNDS; ++r) {
        verify[r] = (double)p->verify_ns[r] / (KEYS * REPEATS);
        ratio[r] = (double)p->verify_ns[r] / baseline->verify_ns[r];
    }
    printf("{\"suite\":\"%s\",\"pk_B\":%zu,\"encoded_sk_B\":%zu,\"sig_min_B\":%zu,\"sig_max_B\":%zu,\"keygen_median_ns\":%.1f,\"sign_median_ns\":%.1f,\"verify_median_ns\":%.1f,\"paired_falcon_median_ratio\":%.6f,\"verify_batch_ns_in_round_order\":[", p->alg->method_name, p->alg->length_public_key, p->alg->length_secret_key, min_sig, max_sig, median(kg, KEYS), median(sign, KEYS), median(verify, ROUNDS), median(ratio, ROUNDS));
    for (unsigned r = 0; r < ROUNDS; ++r) printf("%s%" PRIu64, r ? "," : "", p->verify_ns[r]);
    puts("]}");
}

static uint64_t sig_payload(const Panel *p, size_t count) {
    size_t n = p->payments[0].sig_len;
    for (unsigned i = 0; i < KEYS; ++i) require(p->payments[i].sig_len == n, "batch extrapolation requires equal observed lengths");
    return (uint64_t)count * n;
}

int main(void) {
    OQS_init();
    int cpu = pin_cpu();
    unsigned matches = 0, required_mask = 0;
    for (size_t i = 0; i < (size_t)OQS_SIG_alg_count(); ++i) {
        const char *name = OQS_SIG_alg_identifier(i);
        if (!name || strncmp(name, "QRUOV-", 6) || !OQS_SIG_alg_is_enabled(name)) continue;
        OQS_SIG *alg = OQS_SIG_new(name);
        require(alg != NULL, "enabled QRUOV suite unavailable");
        int match = alg->length_public_key == 23641 && alg->length_signature == 157;
        printf("{\"inventory_suite\":\"%s\",\"pk_B\":%zu,\"max_sig_B\":%zu,\"matches_T2294_lengths\":%s}\n", name, alg->length_public_key, alg->length_signature, match ? "true" : "false");
        if (match) {
            ++matches;
            if (!strcmp(name, names[Q31_AES])) required_mask |= 1;
            if (!strcmp(name, names[Q31_SHAKE])) required_mask |= 2;
        }
        OQS_SIG_free(alg);
    }
    require(required_mask == 3, "archived q31 names and lengths differ from installed build");
    Panel p[SUITES] = {0};
    for (unsigned s = 0; s < SUITES; ++s) enroll(&p[s], names[s]);
    for (unsigned r = 0; r < ROUNDS; ++r)
        for (unsigned s = 0; s < SUITES; ++s) take_round(&p[(s + r) % SUITES], r);
    for (unsigned s = 0; s < SUITES; ++s) describe(&p[s], &p[FALCON]);

    unsigned cross_checks = 0, cross_accepts = 0;
    for (unsigned src = Q31_AES; src <= Q31_SHAKE; ++src) {
        unsigned dst = src == Q31_AES ? Q31_SHAKE : Q31_AES;
        unsigned accepted = 0;
        require(p[src].alg->length_public_key == p[dst].alg->length_public_key, "cross-profile key width");
        for (unsigned i = 0; i < KEYS; ++i) {
            const Payment *payment = &p[src].payments[i];
            require(payment->sig_len == 157, "observed q31 signature width");
            accepted += accepts(p[dst].alg, payment);
            ++cross_checks;
        }
        cross_accepts += accepted;
        printf("{\"signed_with\":\"%s\",\"checked_with\":\"%s\",\"checked\":%u,\"accepted\":%u}\n", names[src], names[dst], KEYS, accepted);
    }
    for (unsigned s = Q31_AES; s <= Q127_AES; ++s) {
        uint64_t sigs = sig_payload(&p[s], 149) + sig_payload(&p[MAYO], 107);
        uint64_t keys = 149ULL * p[s].alg->length_public_key + 107ULL * p[MAYO].alg->length_public_key;
        printf("{\"mixed_qruov_suite\":\"%s\",\"qruov_count\":149,\"mayo2_count\":107,\"signature_payload_B\":%" PRIu64 ",\"first_disclosure_key_payload_B\":%" PRIu64 ",\"keys_plus_signatures_B\":%" PRIu64 "}\n", names[s], sigs, keys, sigs + keys);
    }
    require(cross_accepts == 0, "equal-length q31 profiles cross-accepted a signature; review printed results");
    printf("{\"status\":\"PASS\",\"liboqs\":\"%s\",\"cpu\":%d,\"archived_size_matches\":%u,\"cross_profile_rejections\":%u,\"keys_per_suite\":%u,\"checks_per_timed_batch\":%u,\"priced_suite_T2296\":\"%s\",\"scope\":\"One pinned host core, valid signatures on synthetic digests and warm keys. Mixed totals extrapolate observed field sizes. Relay framing, full-block work and device RAM require separate measurements.\"}\n", OQS_version(), cpu, matches, cross_checks, KEYS, KEYS * REPEATS, names[Q127_AES]);
    for (unsigned s = 0; s < SUITES; ++s) {
        for (unsigned i = 0; i < KEYS; ++i) { free(p[s].payments[i].pk); free(p[s].payments[i].sig); }
        OQS_SIG_free(p[s].alg);
    }
    OQS_destroy();
    return EXIT_SUCCESS;
}
