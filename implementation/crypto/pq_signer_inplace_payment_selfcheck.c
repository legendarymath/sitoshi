#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

/* Linux/glibc host measurement. Only requests passing through the four
 * interposed allocation functions on the measured thread enter the ledger.
 * The ledger and page observer live outside the measured thread stack. */
extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void __libc_free(void *);

typedef struct { uintptr_t address; size_t size; } Allocation;
typedef struct {
    Allocation live[1024];
    size_t count, bytes, peak, requests;
} Ledger;
static Ledger ledger;
static _Thread_local int tracking;

static void forget(uintptr_t address) {
    for (size_t i = 0; i < ledger.count; ++i) {
        if (ledger.live[i].address != address) continue;
        ledger.bytes -= ledger.live[i].size;
        ledger.live[i] = ledger.live[--ledger.count];
        return;
    }
}
static void record(void *p, size_t size) {
    if (!p) return;
    if (ledger.count == sizeof ledger.live / sizeof ledger.live[0]) _exit(86);
    ledger.live[ledger.count++] = (Allocation){(uintptr_t)p, size};
    ledger.bytes += size;
    ++ledger.requests;
    if (ledger.bytes > ledger.peak) ledger.peak = ledger.bytes;
}
void *malloc(size_t n) {
    void *p = __libc_malloc(n);
    if (tracking) record(p, n);
    return p;
}
void *calloc(size_t n, size_t size) {
    void *p = __libc_calloc(n, size);
    if (tracking && p) record(p, n * size);
    return p;
}
void free(void *p) {
    if (tracking && p) forget((uintptr_t)p);
    __libc_free(p);
}
void *realloc(void *old, size_t n) {
    uintptr_t address = (uintptr_t)old;
    void *p = __libc_realloc(old, n);
    /* glibc releases a non-null old allocation on realloc(old, 0). */
    if (tracking && (p || n == 0)) {
        if (address) forget(address);
        record(p, n);
    }
    return p;
}

static void require(int ok, const char *reason) {
    if (!ok) { fprintf(stderr, "selfcheck gate failed: %s\n", reason); exit(1); }
}
static uint64_t cpu_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

enum Mode { IDLE, CALIBRATE, PROFILE, TIME_ONLY };
typedef struct {
    enum Mode mode;
    OQS_SIG *alg;
    uint8_t *pk, *sk, *signature;
    uint8_t digest[SHA256_DIGEST_LENGTH];
    size_t siglen;
    atomic_int phase, resume;
    size_t stack_pages[2], heap_peak[2], heap_live[2], heap_calls[2];
    uint64_t sign_ns, verify_ns;
} Run;

static void checkpoint(Run *r, int stage) {
    size_t i = (size_t)stage - 1;
    r->heap_peak[i] = ledger.peak;
    r->heap_live[i] = ledger.bytes;
    r->heap_calls[i] = ledger.requests;
    atomic_store_explicit(&r->phase, stage, memory_order_release);
    while (atomic_load_explicit(&r->resume, memory_order_acquire) < stage) sched_yield();
}
__attribute__((noinline)) static void calibrate(size_t page) {
    volatile unsigned char paint[65536];
    for (size_t i = 0; i < sizeof paint; i += page) paint[i] = 1;
    paint[sizeof paint - 1] = 1;
    void *p = OQS_MEM_malloc(12345);
    require(p != NULL, "provider calibration allocation");
    OQS_MEM_insecure_free(p);
}
static void *worker(void *arg) {
    Run *r = arg;
    if (r->mode == IDLE || r->mode == CALIBRATE) {
        tracking = 1;
        if (r->mode == CALIBRATE) calibrate((size_t)sysconf(_SC_PAGESIZE));
        tracking = 0;
        checkpoint(r, 1);
        checkpoint(r, 2);
        return NULL;
    }
    int profile = r->mode == PROFILE;
    tracking = profile;
    uint64_t start = profile ? 0 : cpu_ns();
    OQS_STATUS signed_ok = OQS_SIG_sign(r->alg, r->signature, &r->siglen, r->digest, sizeof r->digest, r->sk);
    require(signed_ok == OQS_SUCCESS && r->siglen && r->siglen <= r->alg->length_signature, "sign");
    uint64_t split = profile ? 0 : cpu_ns();
    if (profile) checkpoint(r, 1);
    OQS_STATUS verified = OQS_SIG_verify(r->alg, r->digest, sizeof r->digest, r->signature, r->siglen, r->pk);
    uint64_t end = profile ? 0 : cpu_ns();
    tracking = 0;
    require(verified == OQS_SUCCESS, "fresh signature self-check");
    if (profile) checkpoint(r, 2);
    r->sign_ns = split - start;
    r->verify_ns = end - split;
    return NULL;
}

static void run_worker(Run *r, size_t page) {
    const size_t stack_size = 1024 * 1024;
    require(stack_size % page == 0, "stack alignment");
    uint8_t *map = mmap(NULL, stack_size + 2 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    require(map != MAP_FAILED, "guarded stack mapping");
    uint8_t *stack = map + page;
    require(mprotect(stack, stack_size, PROT_READ | PROT_WRITE) == 0, "stack protection");
    require(madvise(stack, stack_size, MADV_NOHUGEPAGE) == 0, "base page accounting");
    size_t pages = stack_size / page;
    unsigned char *residency = calloc(pages, 1);
    require(residency != NULL, "observer storage");
    memset(&ledger, 0, sizeof ledger);
    atomic_init(&r->phase, 0);
    atomic_init(&r->resume, 0);
    pthread_attr_t attr;
    pthread_t thread;
    require(pthread_attr_init(&attr) == 0, "thread attributes");
    require(pthread_attr_setstack(&attr, stack, stack_size) == 0, "thread stack");
    require(pthread_create(&thread, &attr, worker, r) == 0, "worker creation");
    require(pthread_attr_destroy(&attr) == 0, "thread attribute cleanup");
    if (r->mode != TIME_ONLY) {
        for (int stage = 1; stage <= 2; ++stage) {
            while (atomic_load_explicit(&r->phase, memory_order_acquire) < stage) sched_yield();
            require(mincore(stack, stack_size, residency) == 0, "stack residency");
            size_t count = 0;
            for (size_t i = 0; i < pages; ++i) count += residency[i] & 1U;
            r->stack_pages[stage - 1] = count;
            atomic_store_explicit(&r->resume, stage, memory_order_release);
        }
    }
    require(pthread_join(thread, NULL) == 0, "worker join");
    free(residency);
    require(munmap(map, stack_size + 2 * page) == 0, "release guarded stack");
}

static int pin_cpu(void) {
    cpu_set_t allowed, one;
    require(sched_getaffinity(0, sizeof allowed, &allowed) == 0, "read affinity");
    for (int i = 0; i < CPU_SETSIZE; ++i) {
        if (!CPU_ISSET(i, &allowed)) continue;
        CPU_ZERO(&one);
        CPU_SET(i, &one);
        require(sched_setaffinity(0, sizeof one, &one) == 0, "pin worker CPU");
        return i;
    }
    require(0, "no eligible CPU");
    return -1;
}
static void check_binding(Run *r) {
    uint8_t changed[sizeof r->digest];
    memcpy(changed, r->digest, sizeof changed);
    changed[0] ^= 1;
    require(OQS_SIG_verify(r->alg, changed, sizeof changed, r->signature, r->siglen, r->pk) != OQS_SUCCESS, "changed payment accepted");
    r->signature[r->siglen - 1] ^= 1;
    require(OQS_SIG_verify(r->alg, r->digest, sizeof r->digest, r->signature, r->siglen, r->pk) != OQS_SUCCESS, "changed signature accepted");
    r->signature[r->siglen - 1] ^= 1;
}
static void panel(const char *name, const char *alias, size_t page, int first) {
    OQS_SIG *alg = OQS_SIG_new(name);
    if (!alg && alias) alg = OQS_SIG_new(alias);
    require(alg != NULL, name);
    Run r = {.alg = alg};
    r.pk = malloc(alg->length_public_key);
    r.sk = malloc(alg->length_secret_key);
    r.signature = malloc(alg->length_signature);
    require(r.pk && r.sk && r.signature, "signer buffers");
    for (unsigned key = 0; key < 2; ++key) {
        require(OQS_SIG_keypair(alg, r.pk, r.sk) == OQS_SUCCESS, "key enrollment");
        for (unsigned payment = 0; payment < 4; ++payment) {
            uint8_t label[] = "Sitoshi/in-place payment/00";
            label[sizeof label - 3] = (uint8_t)('0' + key);
            label[sizeof label - 2] = (uint8_t)('0' + payment);
            require(SHA256(label, sizeof label - 1, r.digest) != NULL, "SHA-256 payment digest");
            /* Alternate which run draws its signature first. Each self-check
             * receives the exact signature and length returned by its signer. */
            for (unsigned pass = 0; pass < 2; ++pass) {
                r.mode = ((payment + pass) & 1) ? TIME_ONLY : PROFILE;
                run_worker(&r, page);
                check_binding(&r);
                if (!first) putchar(',');
                first = 0;
                printf("{\"algorithm\":\"%s\",\"key\":%u,\"payment\":%u,\"signature_B\":%zu,\"caller_pk_sk_digest_sig_capacity_B\":%zu,", alg->method_name, key, payment, r.siglen, alg->length_public_key + alg->length_secret_key + sizeof r.digest + alg->length_signature);
                if (r.mode == PROFILE) {
                    printf("\"stage_order\":[\"signed\",\"checked\"],\"stack_pages\":[%zu,%zu],\"observed_heap_peak_B_to_stage\":[%zu,%zu],\"observed_heap_live_B\":[%zu,%zu],\"observed_alloc_requests_to_stage\":[%zu,%zu]}", r.stack_pages[0], r.stack_pages[1], r.heap_peak[0], r.heap_peak[1], r.heap_live[0], r.heap_live[1], r.heap_calls[0], r.heap_calls[1]);
                } else {
                    printf("\"sign_cpu_ns\":%" PRIu64 ",\"additional_verify_cpu_ns\":%" PRIu64 "}", r.sign_ns, r.verify_ns);
                }
            }
        }
    }
    OQS_MEM_cleanse(r.sk, alg->length_secret_key);
    free(r.signature); free(r.pk); free(r.sk);
    OQS_SIG_free(alg);
}
int main(void) {
    OQS_init();
    int cpu = pin_cpu();
    long page_value = sysconf(_SC_PAGESIZE);
    require(page_value > 0 && page_value <= 65536, "supported Linux base page");
    size_t page = (size_t)page_value;
    Run idle = {.mode = IDLE}, control = {.mode = CALIBRATE};
    run_worker(&idle, page);
    run_worker(&control, page);
    size_t touched = 65536 / page;
    require(control.stack_pages[0] > idle.stack_pages[0] && control.stack_pages[0] + 1 >= idle.stack_pages[0] + touched, "64 KiB stack calibration");
    require(control.heap_peak[0] >= 12345 && control.heap_live[0] == 0 && control.heap_calls[0] > 0, "liboqs heap interposition calibration");
    printf("{\"schema\":\"sitoshi-signer-selfcheck/1\",\"liboqs\":\"%s\",\"cpu\":%d,\"page_B\":%zu,\"idle_pages\":%zu,\"control_pages\":%zu,\"control_heap_peak_B\":%zu,\"samples\":[", OQS_version(), cpu, page, idle.stack_pages[0], control.stack_pages[0], control.heap_peak[0]);
    panel("ML-DSA-44", NULL, page, 1);
    panel("Falcon-padded-512", NULL, page, 0);
    panel("SLH_DSA_PURE_SHA2_128S", "SLH-DSA-SHA2-128s", page, 0);
    puts("],\"status\":\"passed\",\"scope\":\"Pinned Linux host, pre-enrolled keys, synthetic 32-byte payment digests. Timing uses separate signatures with allocation tracking disabled. Stack counts include pthread overhead. Heap counts requested bytes observed via malloc/calloc/realloc/free on the worker. Caller buffers are reported separately. Whole-device RAM, physical side channels and fault resistance remain unmeasured.\"}");
    OQS_destroy();
    return 0;
}
