#define _GNU_SOURCE
#include <ctype.h>
#include <openssl/sha.h>
#include <oqs/oqs.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Research transport only. A connection supplies the suite and ordered funding
 * commitments. Frame = version, kind, uint16le(count), fixed-width signatures.
 * Repair = two tag bytes + a request bitmap, then two tag bytes + requested
 * fixed-width keys in bitmap order. Commitments and payment digests are local.
 * Timing excludes signing, key generation, network I/O and transaction hashing. */
enum { PILOT = 8, FULL = 256, ROUNDS = 9, BUDGET = 50000, MAX_NS = 62702 };
typedef struct {
    unsigned char *pk, *sig;
    unsigned char digest[32], commitment[32];
} Payment;
typedef struct { uint64_t cached, first_use; } Timing;

static void require(int ok, const char *message) {
    if (!ok) { fprintf(stderr, "gate failed: %s\n", message); exit(1); }
}
static void *allocate(size_t n) {
    void *p = calloc(1, n);
    require(p != NULL, "allocation");
    return p;
}
static uint64_t now_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return (uint64_t)t.tv_sec * 1000000000ULL + (uint64_t)t.tv_nsec;
}
static int pin_core(void) {
    cpu_set_t available, chosen;
    require(sched_getaffinity(0, sizeof available, &available) == 0, "read affinity");
    for (int i = 0; i < CPU_SETSIZE; ++i) if (CPU_ISSET(i, &available)) {
        CPU_ZERO(&chosen); CPU_SET(i, &chosen);
        require(sched_setaffinity(0, sizeof chosen, &chosen) == 0, "pin core");
        return i;
    }
    require(0, "empty affinity"); return -1;
}
static int family(const char *name) {
    char prefix[16]; size_t used = 0;
    for (; *name && used + 1 < sizeof prefix; ++name) {
        unsigned char c = (unsigned char)*name;
        if (isalnum(c)) prefix[used++] = (char)toupper(c);
    }
    prefix[used] = 0;
    if (!strncmp(prefix, "QRUOV", 5)) return 1;
    if (!strncmp(prefix, "UOV", 3) || !strncmp(prefix, "OV", 2)) return 0;
    return -1;
}
static void make_payment(const OQS_SIG *s, Payment *p, size_t i) {
    unsigned char fixture[] = "Sitoshi/OV/payment/v1/0000";
    for (size_t j = 0; j < 4; ++j) fixture[sizeof fixture - 5 + j] = (unsigned char)((uint32_t)i >> (8*j));
    require(SHA256(fixture, sizeof fixture - 1, p->digest) != NULL, "fixture digest");
    unsigned char *sk = allocate(s->length_secret_key);
    p->pk = allocate(s->length_public_key); p->sig = allocate(s->length_signature);
    require(OQS_SIG_keypair(s, p->pk, sk) == OQS_SUCCESS, "keypair");
    size_t written = 0;
    require(OQS_SIG_sign(s, p->sig, &written, p->digest, 32, sk) == OQS_SUCCESS, "sign");
    OQS_MEM_secure_free(sk, s->length_secret_key);
    require(written == s->length_signature, "fixed-width framing assumption");
    require(SHA256(p->pk, s->length_public_key, p->commitment) != NULL, "funding commitment");
}
static uint64_t verify_round(const OQS_SIG *s, const Payment *rows, size_t n,
                             size_t offset, int first_use, const unsigned char *frame) {
    uint64_t start = now_ns();
    for (size_t j = 0; j < n; ++j) {
        size_t i = (j + offset) % n;
        const Payment *p = &rows[i];
        if (first_use) {
            unsigned char actual[32];
            require(SHA256(p->pk, s->length_public_key, actual) != NULL, "hash key");
            require(!memcmp(actual, p->commitment, 32), "key binding");
        }
        const unsigned char *sig = frame + 4 + i*s->length_signature;
        require(OQS_SIG_verify(s, p->digest, 32, sig, s->length_signature, p->pk) == OQS_SUCCESS, "verify serialized authorization");
    }
    return now_ns() - start;
}
static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}
static uint64_t median_total(uint64_t samples[ROUNDS]) {
    uint64_t sorted[ROUNDS]; memcpy(sorted, samples, sizeof sorted);
    qsort(sorted, ROUNDS, sizeof sorted[0], cmp_u64); return sorted[ROUNDS/2];
}
static void print_samples(const uint64_t samples[ROUNDS]) {
    putchar('[');
    for (size_t r = 0; r < ROUNDS; ++r) printf("%s%llu", r ? "," : "", (unsigned long long)samples[r]);
    putchar(']');
}
static Timing panel(const OQS_SIG *s, size_t n) {
    Payment *rows = allocate(n*sizeof *rows);
    size_t bytes = 4 + n*s->length_signature;
    unsigned char *frame = allocate(bytes);
    frame[0] = 1; frame[1] = 0; frame[2] = (unsigned char)n; frame[3] = (unsigned char)(n >> 8);
    for (size_t i = 0; i < n; ++i) {
        make_payment(s, &rows[i], i);
        for (size_t j = 0; j < i; ++j) require(memcmp(rows[i].commitment, rows[j].commitment, 32) != 0, "independent keys");
        memcpy(frame + 4 + i*s->length_signature, rows[i].sig, s->length_signature);
    }
    require(frame[0] == 1 && frame[1] == 0 && (size_t)(frame[2] + 256U*frame[3]) == n, "frame header");
    require(OQS_SIG_verify(s, rows[1].digest, 32, frame+4, s->length_signature, rows[0].pk) != OQS_SUCCESS, "wrong digest control");
    require(OQS_SIG_verify(s, rows[0].digest, 32, frame+4, s->length_signature, rows[1].pk) != OQS_SUCCESS, "wrong key control");
    (void)verify_round(s, rows, n, 0, 1, frame);
    uint64_t warm[ROUNDS], fresh[ROUNDS];
    for (size_t r = 0; r < ROUNDS; ++r) {
        size_t offset = (r*17) % n;
        if (r & 1) fresh[r] = verify_round(s, rows, n, offset, 1, frame);
        warm[r] = verify_round(s, rows, n, offset, 0, frame);
        if (!(r & 1)) fresh[r] = verify_round(s, rows, n, offset, 1, frame);
    }
    Timing t = {median_total(warm), median_total(fresh)};
    printf("{\"panel\":\"%s\",\"keys\":%zu,\"frame_B\":%zu,\"key_payload_all_B\":%zu,\"cached_median_ns_each\":%.2f,\"first_use_median_ns_each\":%.2f,\"cached_round_ns\":", s->method_name, n, bytes, n*s->length_public_key, (double)t.cached/n, (double)t.first_use/n);
    print_samples(warm); printf(",\"first_use_round_ns\":"); print_samples(fresh);
    if (n == FULL) {
        int cutoff = -1;
        for (size_t k = 0; k <= n; ++k) {
            size_t transfer = bytes + (k ? 4 + (n+7)/8 + k*s->length_public_key : 0);
            if (transfer <= BUDGET) cutoff = (int)k;
        }
        printf(",\"max_missing_keys_model\":%d,\"one_missing_total_B_model\":%zu,\"cached_pass\":%s,\"first_use_cpu_pass\":%s", cutoff, bytes + 4 + (n+7)/8 + s->length_public_key, bytes <= BUDGET && t.cached <= n*MAX_NS ? "true" : "false", t.first_use <= n*MAX_NS ? "true" : "false");
    }
    puts("}"); fflush(stdout);
    for (size_t i = 0; i < n; ++i) { free(rows[i].pk); free(rows[i].sig); }
    free(rows); free(frame); return t;
}
static int preferred(const OQS_SIG *a, const OQS_SIG *b, int largest) {
    if (!b) return 1;
    if (a->length_public_key != b->length_public_key) return largest ? a->length_public_key > b->length_public_key : a->length_public_key < b->length_public_key;
    if (a->length_secret_key != b->length_secret_key) return a->length_secret_key < b->length_secret_key;
    return strcmp(a->method_name, b->method_name) < 0;
}
int main(void) {
    OQS_init();
    printf("{\"liboqs\":\"%s\",\"cpu\":%d,\"verify_gate_ns\":%d,\"frame_gate_B\":%d}\n", OQS_version(), pin_core(), MAX_NS, BUDGET);
    size_t count = OQS_SIG_alg_count(), used = 0, discovered = 0;
    OQS_SIG **owned = allocate(count*sizeof *owned), *choice[2][2] = {{NULL}}, *winner = NULL;
    for (size_t i = 0; i < count; ++i) {
        const char *name = OQS_SIG_alg_identifier(i); int f = family(name);
        if (f < 0 || !OQS_SIG_alg_is_enabled(name)) continue;
        OQS_SIG *s = OQS_SIG_new(name); require(s != NULL, "enabled suite creation");
        owned[used++] = s; ++discovered;
        int eligible = s->claimed_nist_level == 1 && s->length_signature <= (BUDGET-4)/FULL;
        printf("{\"inventory\":\"%s\",\"claimed_level\":%u,\"pk_B\":%zu,\"encoded_sk_B\":%zu,\"max_sig_B\":%zu,\"pilot_eligible\":%s}\n", name, (unsigned)s->claimed_nist_level, s->length_public_key, s->length_secret_key, s->length_signature, eligible ? "true" : "false");
        if (eligible) for (int k = 0; k < 2; ++k) if (preferred(s, choice[f][k], k)) choice[f][k] = s;
    }
    require(discovered > 0, "no enabled OV or QRUOV suite found");
    OQS_SIG *ml = OQS_SIG_new("ML-DSA-44"); require(ml != NULL, "ML-DSA-44 control");
    (void)panel(ml, PILOT); OQS_SIG_free(ml);
    for (int f = 0; f < 2; ++f) for (int k = 0; k < 2; ++k) {
        OQS_SIG *s = choice[f][k]; if (!s || (k && s == choice[f][0])) continue;
        Timing t = panel(s, PILOT);
        if (t.cached <= PILOT*MAX_NS && preferred(s, winner, 0)) winner = s;
    }
    if (winner) (void)panel(winner, FULL);
    printf("{\"run_complete\":true,\"full_panel_run\":%s}\n", winner ? "true" : "false");
    for (size_t i = 0; i < used; ++i) OQS_SIG_free(owned[i]);
    free(owned); OQS_destroy(); return 0;
}
