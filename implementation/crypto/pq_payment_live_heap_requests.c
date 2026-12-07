#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <errno.h>
#include <malloc.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

/* Linux/glibc measurement executable. Its exported allocation symbols forward
 * to glibc directly, so bookkeeping never needs dlsym or a recursive malloc.
 * The fixed table belongs to the instrument, outside the quantity measured. */
extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void *__libc_memalign(size_t, size_t);
extern void __libc_free(void *);

struct allocation { void *address; size_t bytes; };
struct reading { size_t live, peak, largest, requests; };
enum { MAX_ACTIVE = 16384 };
static struct allocation slots[MAX_ACTIVE];
static size_t used;
static struct reading meter;
static _Thread_local volatile int recording;

static void require(int ok, const char *message) {
    if (!ok) { recording = 0; fprintf(stderr, "%s\n", message); exit(1); }
}

static size_t locate(const void *p) {
    for (size_t i = 0; i < used; ++i) if (slots[i].address == p) return i;
    return used;
}

static void forget(size_t i) {
    if (i == used) return;
    meter.live -= slots[i].bytes;
    slots[i] = slots[--used];
}

static void remember(void *p, size_t bytes) {
    if (!recording || p == NULL) return;
    if (used == MAX_ACTIVE || bytes > SIZE_MAX - meter.live) _exit(90);
    slots[used++] = (struct allocation){p, bytes};
    meter.live += bytes;
    ++meter.requests;
    if (meter.live > meter.peak) meter.peak = meter.live;
    if (bytes > meter.largest) meter.largest = bytes;
}

void *malloc(size_t n) {
    void *p = __libc_malloc(n); remember(p, n); return p;
}
void *calloc(size_t n, size_t item) {
    void *p = __libc_calloc(n, item); if (p) remember(p, n * item); return p;
}
void free(void *p) {
    if (recording && p) forget(locate(p));
    __libc_free(p);
}
void *realloc(void *p, size_t n) {
    size_t i = recording && p ? locate(p) : used;
    void *next = __libc_realloc(p, n);
    /* glibc releases a non-null old allocation on realloc(p, 0). A failed
     * positive-size request leaves it live. Count logical requested capacity. */
    if (recording && (next || n == 0)) { forget(i); remember(next, n); }
    return next;
}
void *reallocarray(void *p, size_t count, size_t item) {
    if (item && count > SIZE_MAX / item) { errno = ENOMEM; return NULL; }
    return realloc(p, count * item);
}
void *memalign(size_t align, size_t n) {
    void *p = __libc_memalign(align, n); remember(p, n); return p;
}
void *aligned_alloc(size_t align, size_t n) {
    if (!align || (align & (align - 1))) { errno = EINVAL; return NULL; }
    return memalign(align, n);
}
int posix_memalign(void **out, size_t align, size_t n) {
    if (align < sizeof(void *) || (align & (align - 1))) return EINVAL;
    int saved = errno;
    void *p = memalign(align, n);
    errno = saved;
    if (!p) return ENOMEM;
    *out = p;
    return 0;
}

static void begin(void) {
    used = 0; meter = (struct reading){0}; recording = 1;
}
static struct reading finish(void) {
    recording = 0; return meter;
}

static void calibrate(void) {
    begin();
    void *a = malloc(40), *b = calloc(3, 16), *c = NULL;
    require(a && b, "calibration allocation failed");
    a = reallocarray(a, 5, 16);
    require(a != NULL, "calibration realloc failed");
    errno = 0;
    require(reallocarray(a, SIZE_MAX, 2) == NULL && errno == ENOMEM,
            "overflow control failed");
    free(b); free(a);
    require(posix_memalign(&c, 64, 65) == 0 && (uintptr_t)c % 64 == 0,
            "alignment control failed");
    free(c);
    struct reading direct = finish();
    require(direct.peak == 128 && direct.live == 0 && direct.largest == 80 && direct.requests == 4,
            "incorrect overlapping allocation accounting");

    /* Initialize any allocator provider before measuring the library control. */
    void *warm = OQS_MEM_malloc(5003);
    require(warm != NULL, "liboqs allocator warmup failed");
    OQS_MEM_insecure_free(warm);
    begin();
    void *probe = OQS_MEM_malloc(5003);
    require(probe != NULL, "liboqs allocator control failed");
    OQS_MEM_insecure_free(probe);
    struct reading library = finish();
    require(library.peak >= 5003 && library.live == 0,
            "instrument failed to observe a complete liboqs allocation lifetime");
    printf("\"calibration\":{\"direct_peak_B\":%zu,\"liboqs_probe_request_B\":5003,\"liboqs_observed_peak_B\":%zu}",
           direct.peak, library.peak);
}

static void emit_reading(const char *operation, struct reading r) {
    printf("\"%s\":{\"peak_live_requested_B\":%zu,\"largest_request_B\":%zu,\"successful_requests\":%zu,\"live_at_return_B\":%zu}",
           operation, r.peak, r.largest, r.requests, r.live);
}

static void profile(const char *name) {
    OQS_SIG *alg = OQS_SIG_new(name);
    require(alg != NULL, name);
    uint8_t *pk = malloc(alg->length_public_key), *sk = malloc(alg->length_secret_key);
    uint8_t *sig = malloc(alg->length_signature);
    require(pk && sk && sig, "caller buffer allocation failed");
    uint8_t payment[32] = {0};
    printf("{\"algorithm\":\"%s\",\"trials\":[", alg->method_name);
    /* Trial zero warms this algorithm, including its RNG and dispatch path.
     * Discard its readings. Each subsequent trial generates a fresh keypair. */
    for (unsigned trial = 0; trial <= 3; ++trial) {
        size_t sig_len = 0;
        payment[0] = (uint8_t)trial;
        begin();
        OQS_STATUS rc = OQS_SIG_keypair(alg, pk, sk);
        struct reading keygen = finish();
        require(rc == OQS_SUCCESS, "key generation failed");
        begin();
        rc = OQS_SIG_sign(alg, sig, &sig_len, payment, sizeof(payment), sk);
        struct reading sign = finish();
        require(rc == OQS_SUCCESS && sig_len > 0 && sig_len <= alg->length_signature,
                "signing failed");
        begin();
        rc = OQS_SIG_verify(alg, payment, sizeof(payment), sig, sig_len, pk);
        struct reading verify = finish();
        require(rc == OQS_SUCCESS, "signed digest rejected");
        payment[31] ^= 1;
        require(OQS_SIG_verify(alg, payment, sizeof(payment), sig, sig_len, pk) != OQS_SUCCESS,
                "altered digest accepted");
        payment[31] ^= 1;
        if (trial) {
            printf("%s{\"trial\":%u,\"signature_B\":%zu,", trial == 1 ? "" : ",", trial, sig_len);
            emit_reading("keygen", keygen); putchar(',');
            emit_reading("sign", sign); putchar(',');
            emit_reading("verify", verify); putchar('}');
        }
    }
    printf("]}");
    OQS_MEM_cleanse(sk, alg->length_secret_key);
    free(sk); free(pk); free(sig); OQS_SIG_free(alg);
}

int main(void) {
    OQS_init();
    printf("{\"schema\":\"sitoshi-pq-payment-heap/1\",\"liboqs\":\"%s\",", OQS_version());
    calibrate();
    const char *names[] = {"ML-DSA-44", "Falcon-padded-512", "SLH_DSA_PURE_SHA2_128S", "MAYO-1", "SQIsign-p324-3"};
    printf(",\"rows\":[");
    for (size_t i = 0; i < sizeof(names) / sizeof(*names); ++i) {
        if (i) putchar(',');
        profile(names[i]);
    }
    printf("],\"scope\":\"Warm synthetic payment operations on Linux/glibc. Counts successful requests through the interposed allocator entry points on the calling thread. Realloc replaces logical capacity. A zero is zero observed new heap requests or bytes as labeled. Pre-existing storage, internal allocator copies and metadata, private arenas, direct mappings, other threads, caller buffers and stack are outside this measurement. Separate operation peaks cannot establish total physical wallet RAM.\",\"status\":\"passed\"}\n");
    OQS_destroy();
    return 0;
}
