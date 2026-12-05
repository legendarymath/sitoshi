#define _GNU_SOURCE
#include <malloc.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef BUILD_HEAP_CONTROL
/* Build this branch as a separate shared library, so the calibration exercises
 * ELF interposition across the same kind of boundary as a liboqs call. */
int run_heap_control(void) {
    void *posix = NULL;
    if (posix_memalign(&posix, 64, 37) != 0) return 1;
    void *aligned = aligned_alloc(64, 64);
    void *legacy = memalign(64, 13);
    void *plain = malloc(17);
    void *zeroed = calloc(3, 7);
    if (!aligned || !legacy || !plain || !zeroed) return 1;
    if (((uintptr_t)posix | (uintptr_t)aligned | (uintptr_t)legacy) % 64 != 0) return 1;
    plain = realloc(plain, 34);
    if (!plain) return 1;
    free(plain);
    free(zeroed);
    free(legacy);
    free(aligned);
    free(posix);
    return 0;
}
#else
#include <dlfcn.h>
#include <oqs/oqs.h>

/* Linux/glibc research probe. Ordinary requests go straight to glibc. The
 * public aligned_alloc and posix_memalign calls use their actual libc entry
 * points, warmed before sampling. No tracing hook allocates a record. */
extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void *__libc_memalign(size_t, size_t);
extern void __libc_free(void *);

enum origin { MALLOC, CALLOC, REALLOC, POSIX, ALIGNED, MEMALIGN, ORIGINS };
static const char *const names[] = {"malloc", "calloc", "realloc", "posix_memalign", "aligned_alloc", "memalign"};
struct record { void *ptr; size_t bytes; enum origin origin; };
struct census {
    struct record live[1024];
    size_t count, bytes, peak, ordinary_bytes, ordinary_peak;
    size_t accepted[ORIGINS], freed[ORIGINS];
    size_t unmatched_free, unmatched_resize, resize_retirements, failed;
};
static _Thread_local struct census c;
static _Thread_local int tracking;

static void begin(void) {
    memset(&c, 0, sizeof(c));
    tracking = 1;
}

static size_t lookup(void *p) {
    for (size_t i = 0; i < c.count; ++i) if (c.live[i].ptr == p) return i;
    return c.count;
}

static void remember(void *p, size_t bytes, enum origin origin) {
    if (!tracking) return;
    if (!p) { ++c.failed; return; }
    /* Fail the run on nested double counting, arithmetic overflow, or lost records. */
    if (c.count == sizeof(c.live) / sizeof(c.live[0]) || lookup(p) != c.count || bytes > SIZE_MAX - c.bytes) abort();
    c.live[c.count++] = (struct record){p, bytes, origin};
    ++c.accepted[origin];
    c.bytes += bytes;
    if (c.bytes > c.peak) c.peak = c.bytes;
    if (origin <= REALLOC) {
        c.ordinary_bytes += bytes;
        if (c.ordinary_bytes > c.ordinary_peak) c.ordinary_peak = c.ordinary_bytes;
    }
}

static void retire(size_t i) {
    struct record old = c.live[i];
    c.bytes -= old.bytes;
    if (old.origin <= REALLOC) c.ordinary_bytes -= old.bytes;
    --c.count;
    c.live[i] = c.live[c.count];
}

void *malloc(size_t n) {
    void *p = __libc_malloc(n);
    remember(p, n, MALLOC);
    return p;
}
void *calloc(size_t n, size_t width) {
    void *p = __libc_calloc(n, width);
    remember(p, p ? n * width : 0, CALLOC);
    return p;
}
void free(void *p) {
    if (tracking && p) {
        size_t i = lookup(p);
        if (i == c.count) ++c.unmatched_free;
        else { ++c.freed[c.live[i].origin]; retire(i); }
    }
    __libc_free(p);
}
void *realloc(void *old, size_t n) {
    if (!tracking) return __libc_realloc(old, n);
    int had_old = old != NULL;
    size_t i = had_old ? lookup(old) : c.count;
    void *p = __libc_realloc(old, n);
    /* glibc frees a non-null old allocation on a zero-size realloc. A failed
     * positive-size resize preserves the old allocation and its record. */
    if (had_old && (p || n == 0)) {
        if (i == c.count) ++c.unmatched_resize;
        else { ++c.resize_retirements; retire(i); }
    }
    if (p || n != 0 || !had_old) remember(p, n, REALLOC);
    return p;
}
void *memalign(size_t a, size_t n) {
    void *p = __libc_memalign(a, n);
    remember(p, n, MEMALIGN);
    return p;
}
void *aligned_alloc(size_t a, size_t n) {
    static _Thread_local void *(*next)(size_t, size_t);
    if (!next) next = dlsym(RTLD_NEXT, "aligned_alloc");
    if (!next) abort();
    void *p = next(a, n);
    remember(p, n, ALIGNED);
    return p;
}
int posix_memalign(void **out, size_t a, size_t n) {
    static _Thread_local int (*next)(void **, size_t, size_t);
    if (!next) next = dlsym(RTLD_NEXT, "posix_memalign");
    if (!next) abort();
    int rc = next(out, a, n);
    remember(rc == 0 ? *out : NULL, n, POSIX);
    return rc;
}

static void check(int ok, const char *message) {
    if (!ok) { fprintf(stderr, "%s\n", message); exit(EXIT_FAILURE); }
}
static void calibrate(const char *path) {
    void *lib = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    check(lib != NULL, "cannot open calibration library");
    int (*control)(void) = dlsym(lib, "run_heap_control");
    check(control && control() == 0, "calibration warmup failed");
    begin();
    int rc = control();
    tracking = 0;
    check(rc == 0 && c.peak == 169 && c.ordinary_peak == 55 && c.count == 0 && c.bytes == 0 && c.ordinary_bytes == 0, "incorrect calibration peak or residual");
    check(!c.unmatched_free && !c.unmatched_resize && !c.failed && c.resize_retirements == 1, "incorrect calibration lifetimes");
    for (size_t i = 0; i < ORIGINS; ++i) {
        check(c.accepted[i] == 1 && c.freed[i] == (i == MALLOC ? 0u : 1u), "incorrect calibration attribution");
    }
    dlclose(lib);
}

static void counts(const size_t *v) {
    putchar('{');
    for (size_t i = 0; i < ORIGINS; ++i) printf("%s\"%s\":%zu", i ? "," : "", names[i], v[i]);
    putchar('}');
}
static void measure(const char *name) {
    OQS_SIG *sig = OQS_SIG_new(name);
    check(sig != NULL, name);
    unsigned char *pk = malloc(sig->length_public_key);
    unsigned char *sk = malloc(sig->length_secret_key);
    unsigned char *out = malloc(sig->length_signature);
    check(pk && sk && out, "caller buffer allocation failed");
    check(OQS_SIG_keypair(sig, pk, sk) == OQS_SUCCESS, "key generation failed");
    for (unsigned int trial = 1; trial <= 4; ++trial) {
        unsigned char message[] = "Sitoshi signing heap census";
        message[sizeof(message) - 1] = (unsigned char)trial;
        size_t length = 0;
        begin();
        OQS_STATUS rc = OQS_SIG_sign(sig, out, &length, message, sizeof(message), sk);
        tracking = 0;
        check(rc == OQS_SUCCESS && length > 0 && length <= sig->length_signature, "sign failed");
        check(OQS_SIG_verify(sig, message, sizeof(message), out, length, pk) == OQS_SUCCESS, "signature failed verification");
        message[0] ^= 1;
        check(OQS_SIG_verify(sig, message, sizeof(message), out, length, pk) != OQS_SUCCESS, "changed message verified");
        size_t aligned_frees = c.freed[POSIX] + c.freed[ALIGNED] + c.freed[MEMALIGN];
        printf("{\"algorithm\":\"%s\",\"call\":%u,\"signature_bytes\":%zu,\"ordinary_peak_bytes\":%zu,\"all_observed_peak_bytes\":%zu,\"aligned_origin_frees\":%zu,\"unmatched_free\":%zu,\"unmatched_resize\":%zu,\"resize_retirements\":%zu,\"live_requests_at_return\":%zu,\"live_bytes_at_return\":%zu,\"failed_requests\":%zu,\"requests_by_api\":", name, trial, length, c.ordinary_peak, c.peak, aligned_frees, c.unmatched_free, c.unmatched_resize, c.resize_retirements, c.count, c.bytes, c.failed);
        counts(c.accepted);
        fputs(",\"frees_by_origin\":", stdout);
        counts(c.freed);
        puts("}");
    }
    OQS_MEM_cleanse(sk, sig->length_secret_key);
    free(sk); free(pk); free(out);
    OQS_SIG_free(sig);
}
int main(int argc, char **argv) {
    check(argc == 2, "expected calibration library path");
    calibrate(argv[1]);
    OQS_init();
    printf("{\"schema\":\"sitoshi/aligned-signing-heap/1\",\"liboqs\":\"%s\",\"calibration_ordinary_peak_bytes\":55,\"calibration_total_peak_bytes\":169,\"scope\":\"Requested payload via six glibc allocation entry points on the signing thread. Pre-existing objects, private allocators, mappings, stack, caller buffers and allocator overhead are outside the census. A resize replaces its old request at return.\"}\n", OQS_version());
    measure("ML-DSA-44");
    measure("Falcon-padded-512");
    measure("SLH_DSA_PURE_SHA2_128S");
    OQS_destroy();
    return EXIT_SUCCESS;
}
#endif
