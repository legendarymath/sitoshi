#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <inttypes.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { PAYMENTS = 256, VECTOR_LIMIT = 50000, PAYMENT_LIMIT = 3987924,
       FALCON_CHECKS = 2719, ROUNDS = 7, SQI = 10, FALCON = 11, SUITES = 12 };
static const char *names[SUITES] = {
    "MAYO-1", "MAYO-2", "MAYO-3", "OV-Ip", "OV-Ip-pkc", "OV-Ip-pkc-skc",
    "OV-Is", "OV-Is-pkc", "OV-Is-pkc-skc", "QRUOV-1q127L3-aes",
    "SQIsign-p324-3", "Falcon-padded-512"
};
typedef struct { OQS_SIG *alg; uint32_t frame, weight; } Suite;
static Suite suites[SUITES];
static void require(int ok, const char *reason) {
    if (!ok) { fprintf(stderr, "FAIL %s\n", reason); exit(1); }
}
static void *allocate(size_t count, size_t width) {
    void *p = calloc(count, width);
    require(p != NULL, "allocation");
    return p;
}
static uint32_t compact_width(size_t n) {
    if (n < 253) return 1;
    if (n <= UINT16_MAX) return 3;
    if (n <= UINT32_MAX) return 5;
    return 9;
}
static void load_suites(void) {
    for (int i = 0; i < SUITES; ++i) {
        OQS_SIG *a = OQS_SIG_new(names[i]);
        require(a != NULL, names[i]);
        size_t pk = a->length_public_key, sig = a->length_signature;
        require(pk < 4194304 && sig < 65536, "DP integer range");
        suites[i].alg = a;
        suites[i].frame = (uint32_t)sig + compact_width(sig);
        /* T2311 first-disclosure template. The two CompactSize lengths vary independently. */
        suites[i].weight = 335 + (uint32_t)pk + compact_width(pk) + suites[i].frame;
        printf("{\"suite\":\"%s\",\"pk_B\":%zu,\"sig_B\":%zu,\"framed_item_B\":%u,\"modeled_payment_WU\":%u}\n",
               names[i], pk, sig, suites[i].frame, suites[i].weight);
    }
    require(suites[1].weight == 3506 && suites[9].weight == 24795 &&
            suites[SQI].weight == 620 && suites[FALCON].weight == 1904, "T2311 template anchors");
    require(149u * suites[9].weight + 107u * suites[1].weight == 4069597u, "T2299 q127 control");
}

typedef struct { int found, counts[SUITES]; uint32_t weight, bytes; } Mix;
/* dp[j,b] is the least weight for exactly j E4 payments using exactly b framed-item bytes.
   Every nonempty composition has a last item. Removing it gives one of the predecessors below.
   SQIsign is added separately so that the objective counts its verifications exactly. */
static Mix solve(void) {
    const uint32_t header = compact_width(PAYMENTS), width = VECTOR_LIMIT - header + 1;
    size_t cells = (size_t)(PAYMENTS + 1) * width;
    uint32_t *dp = allocate(cells, sizeof(*dp));
    memset(dp, 0xff, cells * sizeof(*dp));
    dp[0] = 0;
    for (int j = 1; j <= PAYMENTS; ++j) {
        uint32_t *row = dp + (size_t)j * width, *prev = row - width;
        for (int s = 0; s < SQI; ++s) {
            uint32_t item = suites[s].frame, cost = suites[s].weight;
            for (uint32_t b = item; b < width; ++b) {
                uint32_t p = prev[b - item];
                if (p != UINT32_MAX && p + cost < row[b]) row[b] = p + cost;
            }
        }
    }
    Mix result = {0};
    for (int k = 0; k <= PAYMENTS; ++k) {
        int j = PAYMENTS - k;
        uint32_t extra = (uint32_t)k * suites[SQI].frame;
        const uint32_t *row = dp + (size_t)j * width;
        uint32_t best = UINT32_MAX, end = 0;
        for (uint32_t b = 0; b + extra < width; ++b) {
            if (row[b] == UINT32_MAX) continue;
            uint32_t charge = row[b] + (uint32_t)k * suites[SQI].weight;
            if (charge < best) { best = charge; end = b; }
        }
        if (best > PAYMENT_LIMIT) continue;
        result.found = 1;
        result.counts[SQI] = k;
        result.weight = best;
        result.bytes = header + extra + end;
        while (j > 0) {
            int selected = -1;
            const uint32_t *prev = row - width;
            for (int s = 0; s < SQI; ++s) {
                uint32_t item = suites[s].frame;
                if (item <= end && prev[end-item] != UINT32_MAX &&
                    prev[end-item] + suites[s].weight == row[end]) { selected = s; break; }
            }
            require(selected >= 0, "DP predecessor");
            ++result.counts[selected];
            end -= suites[selected].frame;
            row = prev;
            --j;
        }
        require(end == 0, "DP origin");
        break;
    }
    free(dp);
    return result;
}

typedef struct { int suite; uint8_t msg[32], *pk, *sig; size_t n; } Job;
static void make_job(Job *jobs, int pos, int s) {
    OQS_SIG *a = suites[s].alg;
    Job *j = &jobs[pos];
    j->suite = s;
    memcpy(j->msg, "Sitoshi/portfolio/v1", sizeof("Sitoshi/portfolio/v1")-1);
    j->msg[28] = (uint8_t)s;
    j->msg[29] = (uint8_t)(pos >> 16);
    j->msg[30] = (uint8_t)(pos >> 8);
    j->msg[31] = (uint8_t)pos;
    j->pk = allocate(a->length_public_key, 1);
    j->sig = allocate(a->length_signature, 1);
    uint8_t *sk = allocate(a->length_secret_key, 1);
    require(OQS_SIG_keypair(a, j->pk, sk) == OQS_SUCCESS, "key generation");
    require(OQS_SIG_sign(a, j->sig, &j->n, j->msg, sizeof(j->msg), sk) == OQS_SUCCESS, "sign");
    OQS_MEM_secure_free(sk, a->length_secret_key);
    require(j->n == a->length_signature, "selected suite did not emit modeled fixed width");
    for (int i = 0; i < pos; ++i) {
        if (jobs[i].suite == s) require(memcmp(jobs[i].pk, j->pk, a->length_public_key) != 0, "duplicate public key");
    }
}
static void shuffled_order(int *order, int n, uint32_t seed) {
    for (int i = 0; i < n; ++i) order[i] = i;
    for (int i = n - 1; i > 0; --i) {
        seed = seed * UINT32_C(1664525) + UINT32_C(1013904223);
        int j = (int)(seed % (uint32_t)(i + 1));
        int tmp = order[i]; order[i] = order[j]; order[j] = tmp;
    }
}
static uint64_t cpu_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread CPU clock");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
static uint64_t verify_panel(const Job *jobs, const int *order, int n) {
    uint64_t start = cpu_ns();
    for (int i = 0; i < n; ++i) {
        const Job *j = &jobs[order[i]];
        require(OQS_SIG_verify(suites[j->suite].alg, j->msg, sizeof(j->msg), j->sig, j->n, j->pk) == OQS_SUCCESS, "verify");
    }
    uint64_t elapsed = cpu_ns() - start;
    require(elapsed > 0, "empty timing");
    return elapsed;
}
static size_t put_compact(uint8_t *p, uint32_t value) {
    uint32_t width = compact_width(value);
    if (width == 1) { p[0] = (uint8_t)value; return 1; }
    p[0] = width == 3 ? 253 : 254;
    for (uint32_t i = 1; i < width; ++i) p[i] = (uint8_t)(value >> (8 * (i-1)));
    return width;
}
static void destroy_jobs(Job *jobs, int n) {
    for (int i = 0; i < n; ++i) { free(jobs[i].pk); free(jobs[i].sig); }
    free(jobs);
}
static int cmp_double(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}
static void replay(const Mix *mix) {
    Job *payments = allocate(PAYMENTS, sizeof(Job)), *falcon = allocate(FALCON_CHECKS, sizeof(Job));
    int used = 0;
    uint32_t weight = 0;
    uint8_t *wire = allocate(VECTOR_LIMIT, 1);
    size_t cursor = put_compact(wire, PAYMENTS);
    for (int s = 0; s <= SQI; ++s) {
        if (!mix->counts[s]) continue;
        printf("{\"selected_suite\":\"%s\",\"payments\":%d}\n", names[s], mix->counts[s]);
        for (int i = 0; i < mix->counts[s]; ++i) {
            require(used < PAYMENTS, "payment count overflow");
            make_job(payments, used, s);
            Job *j = &payments[used++];
            require(cursor + compact_width(j->n) + j->n <= VECTOR_LIMIT, "framed wire capacity");
            cursor += put_compact(wire + cursor, (uint32_t)j->n);
            memcpy(wire + cursor, j->sig, j->n);
            free(j->sig);
            j->sig = wire + cursor;
            cursor += j->n;
            weight += suites[s].weight;
            if (i == 0) {
                j->msg[0] ^= 1;
                require(OQS_SIG_verify(suites[s].alg, j->msg, 32, j->sig, j->n, j->pk) != OQS_SUCCESS, "changed-message control");
                j->msg[0] ^= 1;
            }
        }
    }
    require(used == PAYMENTS && cursor == mix->bytes && weight == mix->weight, "witness reconstruction");
    for (int i = 0; i < FALCON_CHECKS; ++i) make_job(falcon, i, FALCON);
    int po[PAYMENTS], fo[FALCON_CHECKS];
    double ratios[ROUNDS];
    for (int r = -1; r < ROUNDS; ++r) {
        shuffled_order(po, PAYMENTS, (uint32_t)(401 + r));
        shuffled_order(fo, FALCON_CHECKS, (uint32_t)(709 + r));
        uint64_t p, f;
        if (r % 2 == 0) { p = verify_panel(payments, po, PAYMENTS); f = verify_panel(falcon, fo, FALCON_CHECKS); }
        else { f = verify_panel(falcon, fo, FALCON_CHECKS); p = verify_panel(payments, po, PAYMENTS); }
        if (r >= 0) {
            ratios[r] = (double)p / (double)f;
            printf("{\"round\":%d,\"mix_thread_ns\":%" PRIu64 ",\"falcon_thread_ns\":%" PRIu64 "}\n", r+1, p, f);
        }
    }
    qsort(ratios, ROUNDS, sizeof(*ratios), cmp_double);
    printf("{\"outcome\":\"FEASIBLE\",\"minimum_sqisign\":%d,\"framed_signature_B\":%zu,\"modeled_payment_WU\":%u,\"paired_median_verify_ratio\":%.8f,\"falcon_checks\":%d}\n",
           mix->counts[SQI], cursor, weight, ratios[ROUNDS/2], FALCON_CHECKS);
    for (int i = 0; i < PAYMENTS; ++i) payments[i].sig = NULL; /* The wire buffer owns these signatures. */
    destroy_jobs(payments, PAYMENTS);
    destroy_jobs(falcon, FALCON_CHECKS);
    free(wire);
}
int main(void) {
    cpu_set_t allowed, one;
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "read CPU affinity");
    int cpu = 0;
    while (cpu < CPU_SETSIZE && !CPU_ISSET(cpu, &allowed)) ++cpu;
    require(cpu < CPU_SETSIZE, "no available core");
    CPU_ZERO(&one); CPU_SET(cpu, &one);
    require(sched_setaffinity(0, sizeof(one), &one) == 0, "pin CPU");
    OQS_init();
    load_suites();
    Mix mix = solve();
    if (mix.found) replay(&mix);
    else puts("{\"outcome\":\"NO_FEASIBLE_COMPOSITION\",\"timed_panels\":0}");
    printf("{\"status\":\"PASS\",\"liboqs\":\"%s\",\"cpu\":%d,\"scope\":\"Named profile panel with fixed signature widths. Keys, messages and suite assignments are external to the signature vector. The payment limit covers modeled serialization. Timing covers native signature verification on synthetic messages on one host.\"}\n", OQS_version(), cpu);
    for (int i = 0; i < SUITES; ++i) OQS_SIG_free(suites[i].alg);
    OQS_destroy();
    return 0;
}
