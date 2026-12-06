#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <inttypes.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/utsname.h>
#include <time.h>

enum { INPUTS = 64, METHODS = 4, ROUNDS = 12 };
static const char *const names[METHODS] = {"MAYO-1", "MAYO-2", "Falcon-padded-512", "ML-DSA-44"};
static uint8_t messages[INPUTS][32];

typedef struct {
    OQS_SIG *alg;
    uint8_t *public_keys, *secret_keys, *wire;
    size_t capacity, used, signature_bytes;
    uint64_t elapsed[ROUNDS];
} Method;

static void require(int ok, const char *reason) {
    if (!ok) { fprintf(stderr, "FAIL: %s\n", reason); exit(1); }
}

static uint64_t thread_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static int pin_one_cpu(void) {
    cpu_set_t available, selected;
    require(sched_getaffinity(0, sizeof available, &available) == 0, "read affinity");
    for (int cpu = 0; cpu < CPU_SETSIZE; ++cpu) {
        if (!CPU_ISSET(cpu, &available)) continue;
        CPU_ZERO(&selected);
        CPU_SET(cpu, &selected);
        require(sched_setaffinity(0, sizeof selected, &selected) == 0, "set affinity");
        return cpu;
    }
    require(0, "empty CPU set");
    return -1;
}

/* All four rows fit the one- or three-byte CompactSize cases. */
static size_t prefix_bytes(size_t n) {
    require(n > 0 && n <= UINT16_MAX, "unsupported field length");
    return n < 253 ? 1 : 3;
}

static size_t field_bytes(size_t n) { return prefix_bytes(n) + n; }

static void append_field(Method *m, const uint8_t *data, size_t n) {
    size_t width = prefix_bytes(n);
    require(field_bytes(n) <= m->capacity - m->used, "wire capacity");
    uint8_t *p = m->wire + m->used;
    if (width == 1) p[0] = (uint8_t)n;
    else { p[0] = 253; p[1] = (uint8_t)n; p[2] = (uint8_t)(n >> 8); }
    memcpy(p + width, data, n);
    m->used += width + n;
}

static const uint8_t *read_field(const uint8_t **cursor, const uint8_t *end, size_t expected) {
    const uint8_t *p = *cursor;
    if (p == end) return NULL;
    size_t n = *p++;
    if (n == 253) {
        if ((size_t)(end - p) < 2) return NULL;
        n = (size_t)p[0] | ((size_t)p[1] << 8);
        if (n < 253) return NULL;
        p += 2;
    } else if (n > 253) return NULL;
    if (n != expected || n > (size_t)(end - p)) return NULL;
    *cursor = p + n;
    return p;
}

static void prepare(Method *m, const char *name) {
    m->alg = OQS_SIG_new(name);
    if (!m->alg) { fprintf(stderr, "Required liboqs method unavailable: %s\n", name); exit(1); }
    const OQS_SIG *a = m->alg;
    m->signature_bytes = a->length_signature;
    m->capacity = INPUTS * (field_bytes(a->length_public_key) + field_bytes(m->signature_bytes));
    m->wire = malloc(m->capacity);
    m->public_keys = calloc(INPUTS, a->length_public_key);
    m->secret_keys = calloc(INPUTS, a->length_secret_key);
    require(m->wire && m->public_keys && m->secret_keys, "fixture allocation");
    for (size_t k = 0; k < INPUTS; ++k)
        require(OQS_SIG_keypair(a, m->public_keys + k * a->length_public_key,
                                m->secret_keys + k * a->length_secret_key) == OQS_SUCCESS, "keygen");
}

/* Each sweep carries one public key followed by one signature per input.
   The panel supplies sweep boundaries and input digests out of band. */
static void sign_panel(Method *m, size_t group) {
    const OQS_SIG *a = m->alg;
    uint8_t *sig = malloc(m->signature_bytes);
    require(sig != NULL, "signature buffer");
    m->used = 0;
    for (size_t i = 0; i < INPUTS; ++i) {
        size_t k = i / group, len = 0;
        if (i % group == 0) append_field(m, m->public_keys + k * a->length_public_key, a->length_public_key);
        require(OQS_SIG_sign(a, sig, &len, messages[i], sizeof messages[i],
                             m->secret_keys + k * a->length_secret_key) == OQS_SUCCESS, "sign");
        require(len == m->signature_bytes, "fixed-length assumption failed");
        append_field(m, sig, len);
    }
    free(sig);
    require(m->used == (INPUTS / group) * field_bytes(a->length_public_key)
                      + INPUTS * field_bytes(m->signature_bytes), "serialized length mismatch");
}

static int verify_panel(const Method *m, size_t group, size_t wire_len) {
    const uint8_t *p = m->wire, *end = p + wire_len, *pk = NULL;
    for (size_t i = 0; i < INPUTS; ++i) {
        if (i % group == 0) pk = read_field(&p, end, m->alg->length_public_key);
        if (!pk) return 0;
        const uint8_t *sig = read_field(&p, end, m->signature_bytes);
        if (!sig || OQS_SIG_verify(m->alg, messages[i], sizeof messages[i], sig, m->signature_bytes, pk) != OQS_SUCCESS) return 0;
    }
    return p == end;
}

static size_t sweep_bytes(const Method *m, size_t inputs) {
    return field_bytes(m->alg->length_public_key) + inputs * field_bytes(m->signature_bytes);
}

static void compare_sizes(const Method *a, const Method *b) {
    size_t first = 0, last = 0;
    for (size_t n = 1; n <= INPUTS; ++n) {
        if (sweep_bytes(a, n) < sweep_bytes(b, n)) {
            if (!first) first = n;
            last = n;
        }
    }
    printf("{\"candidate\":\"%s\",\"baseline\":\"%s\",\"strictly_smaller_inputs_within_1_to_64\":", a->alg->method_name, b->alg->method_name);
    if (first) printf("[%zu,%zu]", first, last); else printf("null");
    printf("}\n");
}

int main(void) {
    int cpu = pin_one_cpu();
    struct utsname host;
    require(uname(&host) == 0, "uname");
    OQS_init();
    Method rows[METHODS] = {0};
    printf("{\"arch\":\"%s\",\"cpu\":%d,\"liboqs\":\"%s\",\"scope\":\"CompactSize key and signature fields; warm reader plus native verification\"}\n", host.machine, cpu, OQS_version());
    for (size_t i = 0; i < INPUTS; ++i) {
        memcpy(messages[i], "Sitoshi sweep fixture", sizeof("Sitoshi sweep fixture") - 1);
        messages[i][31] = (uint8_t)i;
    }
    for (int j = 0; j < METHODS; ++j) prepare(&rows[j], names[j]);
    for (size_t group = 1; group <= INPUTS; group *= 2) {
        for (int j = 0; j < METHODS; ++j) {
            Method *m = &rows[j];
            sign_panel(m, group);
            require(!verify_panel(m, group, m->used - 1), "truncated field accepted");
            messages[0][0] ^= 1;
            require(!verify_panel(m, group, m->used), "wrong payment accepted");
            messages[0][0] ^= 1;
            require(verify_panel(m, group, m->used), "honest warmup failed");
        }
        for (int r = 0; r < ROUNDS; ++r) {
            for (int k = 0; k < METHODS; ++k) {
                Method *m = &rows[(r + k) % METHODS];
                uint64_t start = thread_ns();
                int valid = verify_panel(m, group, m->used);
                m->elapsed[r] = thread_ns() - start;
                require(valid, "timed verification failed");
            }
        }
        for (int j = 0; j < METHODS; ++j) {
            const Method *m = &rows[j];
            printf("{\"method\":\"%s\",\"inputs\":%d,\"inputs_per_key\":%zu,\"distinct_keys\":%zu,\"pk_B\":%zu,\"sig_B\":%zu,\"serialized_fields_B\":%zu,\"panel_thread_ns\":[", names[j], INPUTS, group, INPUTS / group, m->alg->length_public_key, m->signature_bytes, m->used);
            for (int r = 0; r < ROUNDS; ++r) printf("%s%" PRIu64, r ? "," : "", m->elapsed[r]);
            printf("]}\n");
        }
    }
    compare_sizes(&rows[1], &rows[0]);
    for (int j = 0; j < 2; ++j) for (int k = 2; k < METHODS; ++k) compare_sizes(&rows[j], &rows[k]);
    for (int j = 0; j < METHODS; ++j) {
        Method *m = &rows[j];
        OQS_MEM_secure_free(m->secret_keys, INPUTS * m->alg->length_secret_key);
        free(m->public_keys); free(m->wire); OQS_SIG_free(m->alg);
    }
    OQS_destroy();
    puts("{\"status\":\"PASS\"}");
    return 0;
}
