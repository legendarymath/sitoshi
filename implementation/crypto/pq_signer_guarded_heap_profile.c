#define _GNU_SOURCE
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef CALIBRATION_DSO
/* A separately linked caller checks interposition across an ELF DSO boundary. */
int calibrate_allocator(void) {
    void *a = malloc(64), *b = calloc(3, 32), *c = NULL;
    if (!a || !b) return 0;
    a = realloc(a, 160);
    if (!a || posix_memalign(&c, 64, 128)) return 0;
    memset(a, 1, 160);
    memset(b, 2, 96);
    memset(c, 3, 128);
    free(c);
    free(b);
    free(a);
    return 1;
}
#else
#include <oqs/oqs.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <sys/mman.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

/* glibc host instrument. These entry points avoid allocating inside a hook. */
extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void *__libc_memalign(size_t, size_t);
extern void __libc_free(void *);
extern int calibrate_allocator(void);

enum { MAX_LIVE = 2048, TRIALS = 3, GUARD = 1024 * 1024, GUARD_EXIT = 73 };
struct allocation { void *ptr; size_t size; };
struct sample { size_t live, peak, largest, calls, prior_frees; };
/* Instrumentation storage stays outside the worker stack. Only the measured
   thread touches these records while tracing. Every stack trial is a child. */
static struct allocation ledger[MAX_LIVE];
static struct sample counts;
static _Thread_local int tracing;

static int lookup(void *p) {
    for (int i = 0; i < MAX_LIVE; ++i) if (ledger[i].ptr == p) return i;
    return -1;
}
static void record(void *p, size_t size) {
    if (!p) return;
    int slot = lookup(NULL);
    if (slot < 0 || SIZE_MAX - counts.live < size) _exit(84);
    ledger[slot] = (struct allocation){p, size};
    counts.live += size;
    if (counts.live > counts.peak) counts.peak = counts.live;
    if (size > counts.largest) counts.largest = size;
    ++counts.calls;
}
static void forget(int slot) {
    if (slot < 0) { ++counts.prior_frees; return; }
    counts.live -= ledger[slot].size;
    ledger[slot] = (struct allocation){0};
}
static void begin_trace(void) {
    memset(ledger, 0, sizeof ledger);
    counts = (struct sample){0};
    tracing = 1;
}
void *malloc(size_t n) {
    void *p = __libc_malloc(n);
    if (tracing) record(p, n);
    return p;
}
void *calloc(size_t n, size_t s) {
    void *p = __libc_calloc(n, s);
    if (tracing && p) record(p, n * s);
    return p;
}
void free(void *p) {
    int saved = errno;
    if (tracing && p) forget(lookup(p));
    __libc_free(p);
    errno = saved;
}
void *realloc(void *p, size_t n) {
    int had_old = p != NULL;
    int slot = tracing && had_old ? lookup(p) : -1;
    void *q = __libc_realloc(p, n);
    /* glibc frees a non-null p on realloc(p, 0). Failed growth keeps p. */
    if (tracing && (q || !n)) {
        if (had_old) forget(slot);
        record(q, n);
    }
    return q;
}
void *memalign(size_t a, size_t n) {
    void *p = __libc_memalign(a, n);
    if (tracing) record(p, n);
    return p;
}
void *aligned_alloc(size_t a, size_t n) {
    if (!a || (a & (a - 1))) { errno = EINVAL; return NULL; }
    return memalign(a, n);
}
int posix_memalign(void **out, size_t a, size_t n) {
    if (a < sizeof(void *) || (a & (a - 1))) return EINVAL;
    int saved = errno;
    void *p = memalign(a, n);
    errno = saved;
    if (!p) return ENOMEM;
    *out = p;
    return 0;
}

static uintptr_t mapping_start, stack_start, stack_end, mapping_end;
static volatile sig_atomic_t in_sign;
static unsigned char signal_stack[65536] __attribute__((aligned(64)));
static void fault(int signo, siginfo_t *info, void *unused) {
    (void)unused;
    uintptr_t address = (uintptr_t)info->si_addr;
    int in_guard = (address >= mapping_start && address < stack_start) ||
                   (address >= stack_end && address < mapping_end);
    _exit(in_sign && in_guard ? GUARD_EXIT : 128 + signo);
}
static uint64_t cpu_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts)) _exit(85);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}
struct fixture {
    OQS_SIG *alg;
    unsigned char *pk, *sk, *outputs;
    unsigned char message[32];
    size_t lengths[TRIALS];
    struct sample samples[2];
    uint64_t warm_cpu_ns;
};
static void *sign_worker(void *arg) {
    struct fixture *f = arg;
    stack_t alt = {.ss_sp = signal_stack, .ss_size = sizeof signal_stack};
    if (sigaltstack(&alt, NULL)) _exit(86);
    for (int i = 0; i < TRIALS; ++i) {
        unsigned char *out = f->outputs + (size_t)i * f->alg->length_signature;
        uint64_t start = 0;
        if (i < 2) begin_trace(); else start = cpu_ns();
        in_sign = 1;
        OQS_STATUS rc = OQS_SIG_sign(f->alg, out, &f->lengths[i], f->message,
                                     sizeof f->message, f->sk);
        in_sign = 0;
        tracing = 0;
        if (i < 2) f->samples[i] = counts; else f->warm_cpu_ns = cpu_ns() - start;
        if (rc != OQS_SUCCESS || f->lengths[i] != f->alg->length_signature) _exit(87);
    }
    return NULL;
}
static void emit_sample(const struct sample *s) {
    printf("{\"peak_requested_bytes\":%zu,\"largest_request\":%zu,\"live_at_return\":%zu,\"successful_requests\":%zu,\"untracked_frees_or_resizes\":%zu}",
           s->peak, s->largest, s->live, s->calls, s->prior_frees);
}
static int trial(struct fixture *f, size_t stack_bytes) {
    size_t total = stack_bytes + 2 * (size_t)GUARD;
    unsigned char *base = mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED || mprotect(base + GUARD, stack_bytes, PROT_READ | PROT_WRITE)) return 88;
    mapping_start = (uintptr_t)base;
    stack_start = (uintptr_t)(base + GUARD);
    stack_end = stack_start + stack_bytes;
    mapping_end = mapping_start + total;
    struct sigaction sa = {.sa_sigaction = fault, .sa_flags = SA_SIGINFO | SA_ONSTACK};
    sigemptyset(&sa.sa_mask);
    if (sigaction(SIGSEGV, &sa, NULL) || sigaction(SIGBUS, &sa, NULL)) return 89;
    pthread_attr_t attr;
    pthread_t worker;
    if (pthread_attr_init(&attr) || pthread_attr_setguardsize(&attr, 0) ||
        pthread_attr_setstack(&attr, base + GUARD, stack_bytes) ||
        pthread_create(&worker, &attr, sign_worker, f)) return 90;
    if (pthread_join(worker, NULL) || pthread_attr_destroy(&attr)) return 91;
    unsigned char other[sizeof f->message];
    memcpy(other, f->message, sizeof other);
    other[0] ^= 1;
    for (int i = 0; i < TRIALS; ++i) {
        unsigned char *sig = f->outputs + (size_t)i * f->alg->length_signature;
        if (OQS_SIG_verify(f->alg, f->message, sizeof f->message, sig, f->lengths[i], f->pk) != OQS_SUCCESS ||
            OQS_SIG_verify(f->alg, other, sizeof other, sig, f->lengths[i], f->pk) == OQS_SUCCESS) return 92;
    }
    printf("{\"algorithm\":\"%s\",\"worker_stack_bytes\":%zu,\"result\":\"verified\",\"signature_bytes\":%zu,\"caller_secret_key_bytes\":%zu,\"message_bytes\":%zu,\"first\":",
           f->alg->method_name, stack_bytes, f->lengths[0], f->alg->length_secret_key, sizeof f->message);
    emit_sample(&f->samples[0]);
    printf(",\"warm\":");
    emit_sample(&f->samples[1]);
    printf(",\"warm_untraced_thread_ns\":%llu,\"signatures_verified\":3,\"changed_messages_rejected\":3}\n",
           (unsigned long long)f->warm_cpu_ns);
    return munmap(base, total) ? 93 : 0;
}
static OQS_SIG *find_algorithm(const char *normalized) {
    for (int i = 0; i < OQS_SIG_alg_count(); ++i) {
        const char *name = OQS_SIG_alg_identifier((size_t)i);
        if (!name) continue;
        char key[160]; size_t used = 0;
        for (const char *p = name; *p && used + 1 < sizeof key; ++p) {
            char c = *p;
            if (c >= 'A' && c <= 'Z') c += 'a' - 'A';
            if ((c >= 'a' && c <= 'z') || (c >= '0' && c <= '9')) key[used++] = c;
        }
        key[used] = 0;
        if (!strcmp(key, normalized) && OQS_SIG_alg_is_enabled(name)) return OQS_SIG_new(name);
    }
    return NULL;
}
int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    cpu_set_t allowed, one;
    CPU_ZERO(&allowed);
    if (sched_getaffinity(0, sizeof allowed, &allowed)) return 1;
    int cpu = 0;
    while (cpu < CPU_SETSIZE && !CPU_ISSET(cpu, &allowed)) ++cpu;
    if (cpu == CPU_SETSIZE) return 1;
    CPU_ZERO(&one); CPU_SET(cpu, &one);
    if (sched_setaffinity(0, sizeof one, &one)) return 1;
    begin_trace();
    int probe = calibrate_allocator();
    tracing = 0;
    if (!probe || counts.peak != 384 || counts.live || counts.calls != 4 || counts.prior_frees) return 2;
    struct utsname host;
    if (uname(&host)) return 3;
    OQS_init();
    printf("{\"arch\":\"%s\",\"liboqs\":\"%s\",\"cpu\":%d,\"calibration_peak_bytes\":%zu,\"scope\":\"Stock signing thread after key generation. Heap figures count requested bytes from successful interposed allocation calls, with realloc counted at its new size. Allocator metadata, internal realloc copies, preexisting library state, hidden allocators, direct mappings and other threads are outside the measure. Each signature output buffer is caller-owned. Stack figures are configured capacities. Physical device RAM and leakage remain unmeasured.\"}\n",
           host.machine, OQS_version(), cpu, counts.peak);
    const char *names[] = {"mldsa44", "falconpadded512", "slhdsapuresha2128s"};
    const size_t stacks[] = {1048576, 65536, 32768};
    for (size_t a = 0; a < 3; ++a) {
        struct fixture f = {0};
        f.alg = find_algorithm(names[a]);
        if (!f.alg && a == 2) f.alg = find_algorithm("slhdsasha2128s");
        if (!f.alg) { fprintf(stderr, "missing algorithm %s\n", names[a]); return 4; }
        f.pk = malloc(f.alg->length_public_key);
        f.sk = malloc(f.alg->length_secret_key);
        f.outputs = calloc(TRIALS, f.alg->length_signature);
        if (!f.pk || !f.sk || !f.outputs || OQS_SIG_keypair(f.alg, f.pk, f.sk) != OQS_SUCCESS) return 5;
        for (size_t i = 0; i < sizeof f.message; ++i) f.message[i] = (unsigned char)i;
        for (size_t k = 0; k < 3; ++k) {
            pid_t pid = fork();
            if (pid < 0) return 6;
            if (!pid) _exit(trial(&f, stacks[k]));
            int status;
            if (waitpid(pid, &status, 0) != pid || !WIFEXITED(status)) return 7;
            int rc = WEXITSTATUS(status);
            if (rc == GUARD_EXIT && k > 0) {
                printf("{\"algorithm\":\"%s\",\"worker_stack_bytes\":%zu,\"result\":\"guard_fault_during_sign\"}\n", f.alg->method_name, stacks[k]);
            } else if (rc) {
                fprintf(stderr, "trial failed: %s stack=%zu exit=%d\n", f.alg->method_name, stacks[k], rc);
                return 8;
            }
        }
        OQS_MEM_secure_free(f.sk, f.alg->length_secret_key);
        free(f.pk); free(f.outputs); OQS_SIG_free(f.alg);
    }
    OQS_destroy();
    puts("{\"harness_status\":\"PASS\"}");
    return 0;
}
#endif
