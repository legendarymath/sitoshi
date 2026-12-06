/* Linux/x86-64, glibc, liboqs. Each stdout line is a JSON record.
 * The custom stack covers OQS_SIG_sign and its callees. Key generation and
 * verification use the normal host stack. The heap observer counts requested
 * bytes at interposable glibc entry points on the signing thread. */
#define _GNU_SOURCE
#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <oqs/oqs.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <ucontext.h>
#include <unistd.h>
#include <sched.h>

#if !defined(__linux__) || !defined(__x86_64__) || !defined(__GLIBC__)
#error This receipt requires Linux x86-64 with glibc
#endif

enum { KEYS = 8, GUARD_EXIT = 72 };
static void require(int condition, const char *what) {
    if (!condition) { fprintf(stderr, "FAIL %s\n", what); exit(1); }
}

#ifdef TRACE_HEAP
extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void *__libc_memalign(size_t, size_t);
extern void __libc_free(void *);
struct allocation { uintptr_t address; size_t bytes; };
static _Thread_local struct allocation allocations[1024];
static _Thread_local size_t used, live, peak;
static _Thread_local int observing;

static void record(void *ptr, size_t bytes) {
    if (!observing || !ptr) return;
    if (used == sizeof allocations / sizeof allocations[0] || bytes > SIZE_MAX - live) _exit(91);
    allocations[used++] = (struct allocation){(uintptr_t)ptr, bytes};
    live += bytes;
    if (live > peak) peak = live;
}
static void forget(uintptr_t address) {
    if (!observing || !address) return;
    for (size_t i = 0; i < used; ++i) {
        if (allocations[i].address == address) {
            live -= allocations[i].bytes;
            allocations[i] = allocations[--used];
            return;
        }
    }
}
void *malloc(size_t n) { void *p = __libc_malloc(n); record(p, n); return p; }
void *calloc(size_t n, size_t s) { void *p = __libc_calloc(n, s); if (p) record(p, n*s); return p; }
void free(void *p) { forget((uintptr_t)p); __libc_free(p); }
void *realloc(void *p, size_t n) {
    uintptr_t old = (uintptr_t)p;
    void *q = __libc_realloc(p, n);
    if (q || !n) forget(old);
    record(q, n);
    return q;
}
void *memalign(size_t a, size_t n) { void *p = __libc_memalign(a, n); record(p, n); return p; }
void *aligned_alloc(size_t a, size_t n) { return memalign(a, n); }
int posix_memalign(void **out, size_t a, size_t n) {
    if (a < sizeof(void *) || (a & (a-1))) return EINVAL;
    void *p = memalign(a, n);
    if (!p) return ENOMEM;
    *out = p;
    return 0;
}
static void start_observer(void) { used = live = peak = 0; observing = 1; }
static void test_observer(void) {
    start_observer();
    void *p = OQS_MEM_malloc(1237);
    size_t before = live;
    OQS_MEM_insecure_free(p);
    observing = 0;
    require(p && before >= 1237 && live == 0, "heap observer across liboqs DSO");
}
#endif

static OQS_SIG *scheme;
static unsigned char *pk, *sk, *signature, message[32];
static size_t signature_size;
static OQS_STATUS signed_ok;
static void sign_message(void) {
    signature_size = 0;
    signed_ok = OQS_SIG_sign(scheme, signature, &signature_size, message, sizeof message, sk);
}
static void check_signature(void) {
    require(signed_ok == OQS_SUCCESS && signature_size > 0 && signature_size <= scheme->length_signature, "sign");
    require(OQS_SIG_verify(scheme, message, sizeof message, signature, signature_size, pk) == OQS_SUCCESS, "verify");
}
static int same_name(const char *a, const char *b) {
    while (*a || *b) {
        while (*a && !isalnum((unsigned char)*a)) ++a;
        while (*b && !isalnum((unsigned char)*b)) ++b;
        if (tolower((unsigned char)*a) != tolower((unsigned char)*b)) return 0;
        if (*a) ++a;
        if (*b) ++b;
    }
    return 1;
}
static const char *resolve(const char *name) {
    for (int i = 0; i < OQS_SIG_alg_count(); ++i) {
        const char *id = OQS_SIG_alg_identifier(i);
        if (OQS_SIG_alg_is_enabled(id) && (same_name(id, name) ||
            (same_name(name, "SLH-DSA-SHA2-128s") && same_name(id, "SLH-DSA-PURE-SHA2-128s")))) return id;
    }
    fprintf(stderr, "Missing enabled suite %s\n", name);
    exit(1);
}
static void make_key(unsigned i) {
    require(OQS_SIG_keypair(scheme, pk, sk) == OQS_SUCCESS, "keypair");
    memset(message, 0, sizeof message);
    memcpy(message, "Sitoshi signer panel", 20);
    message[31] = (unsigned char)i;
}

#ifdef TRACE_HEAP
static ucontext_t caller, signer;
static uintptr_t guard_begin, stack_begin, stack_end, guard_end;
static void on_fault(int sig, siginfo_t *info, void *context) {
    (void)context;
    uintptr_t addr = (uintptr_t)info->si_addr;
    if (sig == SIGSEGV && info->si_code == SEGV_ACCERR &&
        ((addr >= guard_begin && addr < stack_begin) || (addr >= stack_end && addr < guard_end))) _exit(GUARD_EXIT);
    _exit(92);
}
static void guarded_panel(const char *id, size_t cap) {
    const size_t guard = 8u << 20;
    unsigned char *mapping = mmap(NULL, 2*guard + cap, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    require(mapping != MAP_FAILED, "reserve stack");
    unsigned char *stack = mapping + guard;
    require(mprotect(stack, cap, PROT_READ | PROT_WRITE) == 0, "enable stack");
    guard_begin = (uintptr_t)mapping; stack_begin = (uintptr_t)stack;
    stack_end = stack_begin + cap; guard_end = stack_end + guard;
    stack_t emergency = { .ss_sp = malloc(128u << 10), .ss_size = 128u << 10 };
    struct sigaction action = { .sa_sigaction = on_fault, .sa_flags = SA_SIGINFO | SA_ONSTACK };
    sigemptyset(&action.sa_mask);
    require(emergency.ss_sp && sigaltstack(&emergency, NULL) == 0 && sigaction(SIGSEGV, &action, NULL) == 0, "fault handler");
    size_t max_stack = 0, max_heap = 0, max_retained = 0;
    for (unsigned i = 0; i < KEYS; ++i) {
        make_key(i);
        unsigned char marker = i % 2 ? 0x5a : 0xa5;
        memset(stack, marker, cap);
        require(getcontext(&signer) == 0, "getcontext");
        signer.uc_stack = (stack_t){ .ss_sp = stack, .ss_size = cap };
        signer.uc_link = &caller;
        makecontext(&signer, sign_message, 0);
        start_observer();
        require(swapcontext(&caller, &signer) == 0, "swapcontext");
        observing = 0;
        size_t untouched = 0;
        while (untouched < cap && stack[untouched] == marker) ++untouched;
        if (cap - untouched > max_stack) max_stack = cap - untouched;
        if (peak > max_heap) max_heap = peak;
        if (live > max_retained) max_retained = live;
        check_signature();
    }
    require(max_stack > 0, "stack watermark control");
    printf("{\"suite\":\"%s\",\"stack_cap_B\":%zu,\"result\":\"verified\",\"keys\":%d,\"largest_written_stack_span_B\":%zu,\"max_observed_new_live_heap_B\":%zu,\"max_new_heap_still_live_at_return_B\":%zu,\"encoded_sk_B\":%zu,\"output_buffer_B\":%zu,\"message_B\":%zu}\n", id, cap, KEYS, max_stack, max_heap, max_retained, scheme->length_secret_key, scheme->length_signature, sizeof message);
}
static void run(const char *id) {
    const size_t caps[] = {32u << 10, 64u << 10, 2u << 20};
    for (size_t i = 0; i < sizeof caps / sizeof caps[0]; ++i) {
        fflush(NULL);
        pid_t child = fork();
        require(child >= 0, "fork");
        if (child == 0) { guarded_panel(id, caps[i]); fflush(stdout); _exit(0); }
        int status;
        require(waitpid(child, &status, 0) == child && WIFEXITED(status), "unclassified child failure");
        if (WEXITSTATUS(status) == GUARD_EXIT) {
            printf("{\"suite\":\"%s\",\"stack_cap_B\":%zu,\"result\":\"guard_hit\"}\n", id, caps[i]);
            require(i + 1 < sizeof caps / sizeof caps[0], "large-stack positive control");
        } else require(WEXITSTATUS(status) == 0, "guarded panel failure");
    }
}
#else
static uint64_t cpu_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
static void run(const char *id) {
    make_key(KEYS);
    sign_message();
    check_signature();
    printf("{\"suite\":\"%s\",\"mode\":\"native_sign_thread_ns\",\"verified_samples\":[", id);
    for (unsigned i = 0; i < KEYS; ++i) {
        make_key(i);
        uint64_t begin = cpu_ns();
        sign_message();
        uint64_t elapsed = cpu_ns() - begin;
        check_signature();
        printf("%s%" PRIu64, i ? "," : "", elapsed);
    }
    puts("]}");
}
#endif

int main(void) {
    cpu_set_t permitted, one;
    require(sched_getaffinity(0, sizeof permitted, &permitted) == 0, "read CPU affinity");
    int cpu = 0;
    while (cpu < CPU_SETSIZE && !CPU_ISSET(cpu, &permitted)) ++cpu;
    require(cpu < CPU_SETSIZE, "available CPU");
    CPU_ZERO(&one); CPU_SET(cpu, &one);
    require(sched_setaffinity(0, sizeof one, &one) == 0, "pin CPU");
    OQS_init();
#ifdef TRACE_HEAP
    test_observer();
    const char *mode = "guarded_memory";
#else
    const char *mode = "uninstrumented_latency";
#endif
    printf("{\"mode\":\"%s\",\"oqs_version\":\"%s\",\"cpu\":%d}\n", mode, OQS_version(), cpu);
    const char *names[] = {"MAYO-1", "MAYO-2", "ML-DSA-44", "Falcon-padded-512", "SLH-DSA-SHA2-128s"};
    for (size_t i = 0; i < sizeof names / sizeof names[0]; ++i) {
        const char *id = resolve(names[i]);
        scheme = OQS_SIG_new(id);
        require(scheme != NULL, "create signature context");
        pk = malloc(scheme->length_public_key); sk = malloc(scheme->length_secret_key); signature = malloc(scheme->length_signature);
        require(pk && sk && signature, "caller buffers");
        run(id);
        OQS_MEM_cleanse(sk, scheme->length_secret_key);
        free(pk); free(sk); free(signature); OQS_SIG_free(scheme);
    }
    OQS_destroy();
    puts("{\"status\":\"PASS\"}");
    return 0;
}
