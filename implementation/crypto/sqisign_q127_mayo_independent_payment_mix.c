#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { MAYO, Q127, SQI, FALCON, SUITES };
enum { PAYMENTS = 256, BASELINE = 2719, PILOT_KEYS = 4, ROUNDS = 7 };
enum { SIGNATURE_BUDGET = 50000, PAYMENT_BUDGET = 4000000 - 12076 };
static const char *names[SUITES] = {"MAYO-2", "QRUOV-1q127L3-aes", "SQIsign-p324-3", "Falcon-padded-512"};

typedef struct {
    unsigned char *pk, *sig;
    unsigned char message[32];
    size_t sig_len;
} Payment;

typedef struct {
    OQS_SIG *alg;
    Payment items[BASELINE];
    int count;
    long long pilot_ns, payment_wu;
} Pool;

typedef struct { Pool *pool; Payment *payment; } Check;
typedef struct {
    int count[3];
    long long raw, framed, weight, predicted_ns;
} Mix;
static Pool pools[SUITES];

static void require(int ok, const char *why) {
    if (!ok) { fprintf(stderr, "FAIL %s\n", why); exit(1); }
}

static int pin_core(void) {
    cpu_set_t allowed, selected;
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "read affinity");
    for (int cpu = 0; cpu < CPU_SETSIZE; ++cpu) {
        if (!CPU_ISSET(cpu, &allowed)) continue;
        CPU_ZERO(&selected);
        CPU_SET(cpu, &selected);
        require(sched_setaffinity(0, sizeof(selected), &selected) == 0, "pin core");
        return cpu;
    }
    require(0, "no available core");
    return -1;
}

static long long cpu_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread CPU clock");
    return (long long)t.tv_sec * 1000000000LL + t.tv_nsec;
}

static int compare_ns(const void *lhs, const void *rhs) {
    long long a = *(const long long *)lhs, b = *(const long long *)rhs;
    return (a > b) - (a < b);
}

static int compact_size(size_t n) {
    if (n < 253) return 1;
    if (n <= 65535) return 3;
    if (n <= UINT32_MAX) return 5;
    return 9;
}

/* Hold all other bytes of the T2299 first-disclosure payment fixture fixed.
   Its four archived panels are independently checked before using this model. */
static long long payment_weight(size_t pk, size_t sig) {
    return 335LL + (long long)pk + compact_size(pk) + (long long)sig + compact_size(sig);
}

static void prepare(Pool *p, int count) {
    require(count >= 0 && count <= BASELINE, "pool capacity");
    while (p->count < count) {
        Payment *v = &p->items[p->count];
        unsigned char *sk = malloc(p->alg->length_secret_key);
        v->pk = malloc(p->alg->length_public_key);
        v->sig = malloc(p->alg->length_signature);
        require(sk && v->pk && v->sig, "allocate payment");
        OQS_randombytes(v->message, sizeof(v->message));
        require(OQS_SIG_keypair(p->alg, v->pk, sk) == OQS_SUCCESS, "key generation");
        require(OQS_SIG_sign(p->alg, v->sig, &v->sig_len, v->message, sizeof(v->message), sk) == OQS_SUCCESS, "sign");
        OQS_MEM_secure_free(sk, p->alg->length_secret_key);
        require(v->sig_len == p->alg->length_signature, "fixed signature length required by model");
        require(OQS_SIG_verify(p->alg, v->message, sizeof(v->message), v->sig, v->sig_len, v->pk) == OQS_SUCCESS, "signature self-check");
        if (p->count == 0) {
            unsigned char other[32];
            memcpy(other, v->message, sizeof(other));
            other[0] ^= 1;
            require(OQS_SIG_verify(p->alg, other, sizeof(other), v->sig, v->sig_len, v->pk) != OQS_SUCCESS, "digest binding control");
        }
        ++p->count;
    }
}

static long long verify_batch(const Check *plan, int count, int repeats) {
    long long start = cpu_ns();
    for (int r = 0; r < repeats; ++r) {
        for (int i = 0; i < count; ++i) {
            const Payment *v = plan[i].payment;
            require(OQS_SIG_verify(plan[i].pool->alg, v->message, sizeof(v->message), v->sig, v->sig_len, v->pk) == OQS_SUCCESS, "timed verification");
        }
    }
    long long elapsed = cpu_ns() - start;
    require(elapsed > 0, "positive elapsed time");
    return elapsed;
}

static void pilot(Pool *p) {
    Check plan[PILOT_KEYS];
    long long times[ROUNDS];
    prepare(p, PILOT_KEYS);
    for (int i = 0; i < PILOT_KEYS; ++i) plan[i] = (Check){p, &p->items[i]};
    for (int i = 0; i < ROUNDS; ++i) times[i] = verify_batch(plan, PILOT_KEYS, 2);
    qsort(times, ROUNDS, sizeof(times[0]), compare_ns);
    p->pilot_ns = times[ROUNDS / 2] / (2 * PILOT_KEYS);
}

static Mix composition(int mayo, int q127, int sqi) {
    Mix m = {.count = {mayo, q127, sqi}, .framed = compact_size(PAYMENTS)};
    for (int s = MAYO; s <= SQI; ++s) {
        size_t sig = pools[s].items[0].sig_len;
        int n = m.count[s];
        m.raw += n * (long long)sig;
        m.framed += n * ((long long)sig + compact_size(sig));
        m.weight += n * pools[s].payment_wu;
        m.predicted_ns += n * pools[s].pilot_ns;
    }
    return m;
}

static void print_mix(const char *label, const Mix *m) {
    printf("{\"selection\":\"%s\",\"MAYO-2\":%d,\"QRUOV-1q127L3-aes\":%d,\"SQIsign-p324-3\":%d,\"signature_payload_B\":%lld,\"framed_signature_vector_B\":%lld,\"modeled_payment_WU\":%lld,\"pilot_predicted_cpu_ns\":%lld}\n", label, m->count[MAYO], m->count[Q127], m->count[SQI], m->raw, m->framed, m->weight, m->predicted_ns);
}

static void shuffle(Check *plan, int count) {
    uint32_t state = 0x912af23bu;
    for (int i = count - 1; i > 0; --i) {
        state ^= state << 13; state ^= state >> 17; state ^= state << 5;
        int j = (int)(state % (uint32_t)(i + 1));
        Check tmp = plan[i]; plan[i] = plan[j]; plan[j] = tmp;
    }
}

static void measure_mix(const Mix *m) {
    Check work[PAYMENTS], baseline[BASELINE];
    int used = 0;
    for (int s = MAYO; s <= SQI; ++s) {
        Pool *p = &pools[s];
        /* Hold pilot keys out of the selected batch. */
        prepare(p, PILOT_KEYS + m->count[s]);
        for (int i = 0; i < m->count[s]; ++i) work[used++] = (Check){p, &p->items[PILOT_KEYS + i]};
    }
    require(used == PAYMENTS, "complete payment panel");
    Pool *f = &pools[FALCON];
    prepare(f, BASELINE);
    for (int i = 0; i < BASELINE; ++i) baseline[i] = (Check){f, &f->items[i]};
    shuffle(work, used); shuffle(baseline, BASELINE);
    verify_batch(work, used, 1); verify_batch(baseline, BASELINE, 1);
    long long ratio_ppm[ROUNDS];
    for (int i = 0; i < ROUNDS; ++i) {
        long long candidate, control;
        if (i % 2 == 0) {
            candidate = verify_batch(work, used, 1);
            control = verify_batch(baseline, BASELINE, 1);
        } else {
            control = verify_batch(baseline, BASELINE, 1);
            candidate = verify_batch(work, used, 1);
        }
        ratio_ppm[i] = (long long)(1000000.0 * (double)candidate / (double)control + 0.5);
        printf("{\"round\":%d,\"mix_first\":%s,\"mix_cpu_ns\":%lld,\"falcon_cpu_ns\":%lld}\n", i + 1, i % 2 == 0 ? "true" : "false", candidate, control);
    }
    qsort(ratio_ppm, ROUNDS, sizeof(ratio_ppm[0]), compare_ns);
    printf("{\"paired_cpu_ratio_median\":%.6f,\"paired_cpu_ratio_max\":%.6f,\"falcon_checks\":%d,\"mix_checks\":%d}\n", ratio_ppm[ROUNDS/2] / 1000000.0, ratio_ppm[ROUNDS-1] / 1000000.0, BASELINE, used);
}

int main(void) {
    setvbuf(stdout, NULL, _IOLBF, 0);
    OQS_init();
    int cpu = pin_core();
    for (int s = 0; s < SUITES; ++s) {
        Pool *p = &pools[s];
        p->alg = OQS_SIG_new(names[s]);
        require(p->alg != NULL, names[s]);
        require(strcmp(p->alg->method_name, names[s]) == 0, "exact suite identity");
        if (s != FALCON) pilot(p); else prepare(p, 1);
        p->payment_wu = payment_weight(p->alg->length_public_key, p->items[0].sig_len);
        printf("{\"suite\":\"%s\",\"public_key_B\":%zu,\"signature_B\":%zu,\"modeled_payment_WU\":%lld,\"pilot_ns_per_check\":%lld}\n", names[s], p->alg->length_public_key, p->items[0].sig_len, p->payment_wu, p->pilot_ns);
    }
    OQS_SIG *q31 = OQS_SIG_new("QRUOV-1q31L3-aes"), *ml = OQS_SIG_new("ML-DSA-44");
    require(q31 && ml, "T2299 calibration profiles");
    require(149 * payment_weight(q31->length_public_key, q31->length_signature) + 107 * pools[MAYO].payment_wu == 3971555, "q31 T2299 weight");
    require(composition(107, 149, 0).weight == 4069597, "q127 T2299 weight");
    require(PAYMENTS * pools[FALCON].payment_wu == 487424, "Falcon T2299 weight");
    require(PAYMENTS * payment_weight(ml->length_public_key, ml->length_signature) == 1042688, "ML-DSA T2299 weight");
    OQS_SIG_free(q31); OQS_SIG_free(ml);
    int visited = 0, feasible = 0, without_sqi = 0;
    Mix cheapest = {0}, fewest_sqi = {0};
    for (int sqi = 0; sqi <= PAYMENTS; ++sqi) {
        for (int q = 0; q <= PAYMENTS - sqi; ++q) {
            Mix m = composition(PAYMENTS - sqi - q, q, sqi);
            ++visited;
            if (m.weight > PAYMENT_BUDGET || m.framed > SIGNATURE_BUDGET) continue;
            if (!feasible || m.predicted_ns < cheapest.predicted_ns) cheapest = m;
            if (!feasible || sqi < fewest_sqi.count[SQI] || (sqi == fewest_sqi.count[SQI] && m.predicted_ns < fewest_sqi.predicted_ns)) fewest_sqi = m;
            ++feasible;
            if (sqi == 0) ++without_sqi;
        }
    }
    require(visited == (PAYMENTS + 1) * (PAYMENTS + 2) / 2, "composition coverage");
    if (feasible) {
        print_mix("minimum_sqisign_count", &fewest_sqi);
        print_mix("lowest_pilot_predicted_time", &cheapest);
        measure_mix(&cheapest);
    }
    printf("{\"status\":\"PASS\",\"outcome\":\"%s\",\"cpu\":%d,\"liboqs\":\"%s\",\"compositions\":%d,\"feasible\":%d,\"feasible_without_SQIsign\":%d,\"payment_budget_WU\":%d,\"signature_vector_budget_B\":%d,\"scope\":\"Signature vector includes its count and each signature length. Receiver needs keys, messages and suite assignments separately. Payment weights use a calibrated first-disclosure template. Timings cover valid signatures on synthetic digests on one host. A consensus work charge, end-to-end relay size and mined block are outside this receipt.\"}\n", feasible ? "FEASIBLE_MIX_TIMED" : "NO_FEASIBLE_COMPOSITION", cpu, OQS_version(), visited, feasible, without_sqi, PAYMENT_BUDGET, SIGNATURE_BUDGET);
    for (int s = 0; s < SUITES; ++s) {
        for (int i = 0; i < pools[s].count; ++i) { free(pools[s].items[i].pk); free(pools[s].items[i].sig); }
        OQS_SIG_free(pools[s].alg);
    }
    OQS_destroy();
    return 0;
}
