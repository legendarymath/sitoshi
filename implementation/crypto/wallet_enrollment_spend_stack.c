#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <dlfcn.h>
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

/* Linux/glibc. Count requests through three public allocator entry points.
 * This excludes private pools, aligned entry points, direct mmap and persistent
 * storage. The counters are neither peak heap nor a whole-device RAM bound. */
extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
static _Thread_local int observe;
static _Thread_local uint64_t calls, requested;
static void count_request(size_t n) {
    if (observe) { ++calls; requested += n; }
}
void *malloc(size_t n) { count_request(n); return __libc_malloc(n); }
void *calloc(size_t n, size_t s) {
    count_request(s && n > SIZE_MAX / s ? SIZE_MAX : n * s);
    return __libc_calloc(n, s);
}
void *realloc(void *p, size_t n) { count_request(n); return __libc_realloc(p, n); }

enum { SAMPLES = 8, STACK_GUARD = 90, OTHER_FAULT = 91, UNSUPPORTED = 92 };
static const size_t guard_size = 16UL << 20;
static uintptr_t map_start, stack_start, stack_end, map_end;
static void fault(int sig, siginfo_t *info, void *ctx) {
    (void)sig; (void)ctx;
    uintptr_t p = (uintptr_t)info->si_addr;
    int guard = (p >= map_start && p < stack_start) || (p >= stack_end && p < map_end);
    _exit(guard ? STACK_GUARD : OTHER_FAULT);
}
static void require(int ok, const char *what) {
    if (!ok) { fprintf(stderr, "wallet profile failed: %s\n", what); exit(1); }
}
static void *alloc_bytes(size_t n) {
    void *p = malloc(n); require(p != NULL, "fixture storage"); return p;
}
static uint64_t thread_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread CPU clock");
    return (uint64_t)t.tv_sec * 1000000000ULL + (uint64_t)t.tv_nsec;
}
struct fixture { uint8_t *pk, *sk, *signature; size_t used; uint8_t digest[32]; };
struct sample { uint64_t ns, alloc_calls, alloc_bytes; };
struct job {
    OQS_SIG *alg;
    struct fixture f[SAMPLES];
    struct sample result[SAMPLES];
    int enroll;
    void *signal_stack;
};

/* The fixture buffers model stored keys and an output sink. The worker copies
 * each live caller operand onto its capped stack. OS/flash I/O is excluded. */
__attribute__((noinline)) static void enroll_key(struct job *j, int i) {
    OQS_SIG *a = j->alg;
    uint8_t pk[a->length_public_key], sk[a->length_secret_key];
    require(OQS_SIG_keypair(a, pk, sk) == OQS_SUCCESS, "guarded key generation");
    memcpy(j->f[i].pk, pk, sizeof pk); memcpy(j->f[i].sk, sk, sizeof sk);
    OQS_MEM_cleanse(sk, sizeof sk);
}
__attribute__((noinline)) static void spend(struct job *j, int i) {
    OQS_SIG *a = j->alg; struct fixture *f = &j->f[i];
    size_t cap = a->length_public_key > a->length_secret_key ? a->length_public_key : a->length_secret_key;
    uint8_t key[cap], sig[a->length_signature], digest[32]; size_t used = 0;
    memcpy(digest, f->digest, sizeof digest); memcpy(key, f->sk, a->length_secret_key);
    require(OQS_SIG_sign(a, sig, &used, digest, sizeof digest, key) == OQS_SUCCESS, "guarded sign");
    require(used && used <= sizeof sig, "signature length");
    OQS_MEM_cleanse(key, a->length_secret_key); memcpy(key, f->pk, a->length_public_key);
    require(OQS_SIG_verify(a, digest, sizeof digest, sig, used, key) == OQS_SUCCESS, "guarded self-verify");
    memcpy(f->signature, sig, used); f->used = used;
}
static void *worker(void *arg) {
    struct job *j = arg;
    stack_t alt = { .ss_sp = j->signal_stack, .ss_size = 128UL << 10 };
    require(sigaltstack(&alt, NULL) == 0, "diagnostic signal stack");
    for (int i = 0; i < SAMPLES; ++i) {
        calls = requested = 0;
        uint64_t start = thread_ns(); observe = 1;
        if (j->enroll) enroll_key(j, i); else spend(j, i);
        observe = 0;
        j->result[i] = (struct sample){ thread_ns() - start, calls, requested };
    }
    return NULL;
}
static void independent_checks(struct job *j) {
    for (int i = 0; i < SAMPLES; ++i) {
        struct fixture *f = &j->f[i];
        if (j->enroll) {
            require(OQS_SIG_sign(j->alg, f->signature, &f->used, f->digest, 32, f->sk) == OQS_SUCCESS, "new key sign check");
        }
        require(f->used && f->used <= j->alg->length_signature, "export length");
        require(OQS_SIG_verify(j->alg, f->digest, 32, f->signature, f->used, f->pk) == OQS_SUCCESS, "external verify");
        uint8_t other[32]; memcpy(other, f->digest, sizeof other); other[0] ^= 1;
        require(OQS_SIG_verify(j->alg, other, 32, f->signature, f->used, f->pk) != OQS_SUCCESS, "changed digest");
    }
}
static int trial(struct job *j, size_t bytes) {
    long page = sysconf(_SC_PAGESIZE);
    require(page > 0, "page size");
    if (bytes % (size_t)page || bytes < (size_t)PTHREAD_STACK_MIN) return UNSUPPORTED;
    size_t span = 2 * guard_size + bytes;
    uint8_t *base = mmap(NULL, span, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    require(base != MAP_FAILED, "stack mapping");
    uint8_t *stack = base + guard_size;
    require(mprotect(stack, bytes, PROT_READ | PROT_WRITE) == 0, "writable stack");
    map_start = (uintptr_t)base; stack_start = (uintptr_t)stack;
    stack_end = stack_start + bytes; map_end = map_start + span;
    j->signal_stack = alloc_bytes(128UL << 10);
    struct sigaction sa = {0}; sa.sa_sigaction = fault; sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigemptyset(&sa.sa_mask);
    require(!sigaction(SIGSEGV, &sa, NULL) && !sigaction(SIGBUS, &sa, NULL), "guard diagnostics");
    pthread_attr_t attr; pthread_t t;
    require(!pthread_attr_init(&attr) && !pthread_attr_setguardsize(&attr, 0), "thread attributes");
    int e = pthread_attr_setstack(&attr, stack, bytes);
    if (e == EINVAL) return UNSUPPORTED;
    require(!e, "stack attributes");
    e = pthread_create(&t, &attr, worker, j);
    if (e == EINVAL) return UNSUPPORTED;
    require(!e && !pthread_join(t, NULL), "worker creation or join");
    pthread_attr_destroy(&attr);
    independent_checks(j);
    printf("{\"method\":\"%s\",\"phase\":\"%s\",\"stack_B\":%zu,\"status\":\"PASS\",\"samples\":[", j->alg->method_name, j->enroll ? "enroll" : "spend", bytes);
    for (int i = 0; i < SAMPLES; ++i) {
        struct sample s = j->result[i];
        printf("%s{\"thread_ns\":%" PRIu64 ",\"malloc_family_calls\":%" PRIu64 ",\"requested_B\":%" PRIu64 "}", i ? "," : "", s.ns, s.alloc_calls, s.alloc_bytes);
    }
    puts("]}"); return 0;
}
static int run_child(struct job *j, size_t bytes) {
    pid_t pid = fork(); require(pid >= 0, "fork");
    if (!pid) _exit(trial(j, bytes));
    int status; pid_t waited;
    do { waited = waitpid(pid, &status, 0); } while (waited < 0 && errno == EINTR);
    require(waited == pid, "waitpid");
    require(WIFEXITED(status), "unclassified signal before or outside guard diagnostics");
    int rc = WEXITSTATUS(status);
    require(rc == 0 || rc == STACK_GUARD || rc == UNSUPPORTED, "unexpected fault or cryptographic failure");
    if (rc) printf("{\"method\":\"%s\",\"phase\":\"%s\",\"stack_B\":%zu,\"status\":\"%s\"}\n", j->alg->method_name, j->enroll ? "enroll" : "spend", bytes, rc == STACK_GUARD ? "guard_hit" : "unsupported_stack");
    return rc;
}
static void profile(const char *name) {
    struct job j = {0}; j.alg = OQS_SIG_new(name); require(j.alg != NULL, name);
    OQS_SIG *a = j.alg;
    for (int i = 0; i < SAMPLES; ++i) {
        struct fixture *f = &j.f[i];
        f->pk = alloc_bytes(a->length_public_key); f->sk = alloc_bytes(a->length_secret_key);
        f->signature = alloc_bytes(a->length_signature);
        memcpy(f->digest, "Sitoshi wallet lifecycle", 24); f->digest[31] = (uint8_t)i;
        require(OQS_SIG_keypair(a, f->pk, f->sk) == OQS_SUCCESS, "stored-key fixture");
    }
    const unsigned caps[] = {16, 24, 32, 48, 64, 96, 128, 192, 256};
    for (int phase = 0; phase < 2; ++phase) {
        j.enroll = phase == 0;
        require(run_child(&j, 8UL << 20) == 0, "8 MiB positive control");
        unsigned first = 0;
        for (size_t k = 0; k < sizeof caps / sizeof caps[0]; ++k) {
            int rc = run_child(&j, (size_t)caps[k] << 10);
            if (!rc && !first) first = caps[k];
        }
        printf("{\"method\":\"%s\",\"phase\":\"%s\",\"first_passing_tested_KiB\":", name, j.enroll ? "enroll" : "spend");
        if (first) printf("%u", first); else printf("null");
        puts(",\"search_range_KiB\":[16,256]}");
    }
    for (int i = 0; i < SAMPLES; ++i) {
        OQS_MEM_cleanse(j.f[i].sk, a->length_secret_key);
        free(j.f[i].sk); free(j.f[i].pk); free(j.f[i].signature);
    }
    OQS_SIG_free(a);
}
int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    struct rlimit core = {0, 0}; require(!setrlimit(RLIMIT_CORE, &core), "core limit");
    cpu_set_t allowed, one; require(!sched_getaffinity(0, sizeof allowed, &allowed), "CPU affinity");
    int cpu = 0; while (cpu < CPU_SETSIZE && !CPU_ISSET(cpu, &allowed)) ++cpu;
    require(cpu < CPU_SETSIZE, "available CPU"); CPU_ZERO(&one); CPU_SET(cpu, &one);
    require(!sched_setaffinity(0, sizeof one, &one), "pin CPU");
    void *(*probe)(size_t) = (void *(*)(size_t))dlsym(RTLD_DEFAULT, "malloc");
    require(probe != NULL, "allocator probe"); calls = requested = 0; observe = 1;
    void *test = probe(37); observe = 0;
    require(test && calls == 1 && requested == 37, "allocator counter control"); free(test);
    OQS_init();
    printf("{\"liboqs\":\"%s\",\"cpu\":%d,\"page_B\":%ld,\"allocator_scope\":\"interposed malloc/calloc/realloc requests\"}\n", OQS_version(), cpu, sysconf(_SC_PAGESIZE));
    const char *names[] = {"MAYO-1", "MAYO-2", "Falcon-padded-512", "ML-DSA-44"};
    for (size_t i = 0; i < sizeof names / sizeof names[0]; ++i) profile(names[i]);
    OQS_destroy(); puts("{\"status\":\"PASS\",\"scope\":\"initialized Linux process, guarded pthread stack, stored raw keys, host CPU time\"}");
    return 0;
}
