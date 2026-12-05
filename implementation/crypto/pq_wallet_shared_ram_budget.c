/* Linux/liboqs benchmark. A shared writable budget pays for encoded wallet
 * buffers and the pthread stack. Provider heap, code, harness state, guard
 * pages and the diagnostic signal stack are outside that budget. */
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <ctype.h>
#include <errno.h>
#include <pthread.h>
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

enum { MESSAGE_BYTES = 32, TRIALS = 3, LOWER_GUARD_HIT = 80 };
struct receipt {
    size_t caller_bytes, caller_pages_bytes, stack_bytes, signature_bytes;
    uint64_t keygen_ns, sign_ns, verify_ns;
};
struct worker {
    OQS_SIG *scheme;
    unsigned char *buffers;
    stack_t diagnostic_stack;
    struct receipt *row;
};
static uintptr_t guard_begin, guard_end;
static const size_t lower_guard_bytes = 2 * 1024 * 1024;

static void fault(int sig, siginfo_t *info, void *context) {
    (void)context;
    uintptr_t address = (uintptr_t)info->si_addr;
    _exit(address >= guard_begin && address < guard_end ? LOWER_GUARD_HIT : 128 + sig);
}

static uint64_t now_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) _exit(10);
    return (uint64_t)t.tv_sec * 1000000000ULL + (uint64_t)t.tv_nsec;
}

static void *exercise(void *opaque) {
    struct worker *w = opaque;
    if (sigaltstack(&w->diagnostic_stack, NULL)) _exit(11);
    OQS_SIG *s = w->scheme;
    unsigned char *pk = w->buffers;
    unsigned char *sk = pk + s->length_public_key;
    unsigned char *sig = sk + s->length_secret_key;
    unsigned char *message = sig + s->length_signature;
    memset(message, 0x53, MESSAGE_BYTES);
    size_t actual = 0;
    uint64_t t = now_ns();
    if (OQS_SIG_keypair(s, pk, sk) != OQS_SUCCESS) _exit(12);
    w->row->keygen_ns = now_ns() - t;
    t = now_ns();
    if (OQS_SIG_sign(s, sig, &actual, message, MESSAGE_BYTES, sk) != OQS_SUCCESS) _exit(13);
    w->row->sign_ns = now_ns() - t;
    if (actual == 0 || actual > s->length_signature) _exit(14);
    w->row->signature_bytes = actual;
    t = now_ns();
    if (OQS_SIG_verify(s, message, MESSAGE_BYTES, sig, actual, pk) != OQS_SUCCESS) _exit(15);
    w->row->verify_ns = now_ns() - t;
    message[0] ^= 1;
    if (OQS_SIG_verify(s, message, MESSAGE_BYTES, sig, actual, pk) == OQS_SUCCESS) _exit(16);
    OQS_MEM_cleanse(sk, s->length_secret_key);
    return NULL;
}

static int trial(const char *name, size_t budget, size_t page, struct receipt *r) {
    OQS_SIG *s = OQS_SIG_new(name);
    if (!s) return 20;
    r->caller_bytes = s->length_public_key + s->length_secret_key + s->length_signature + MESSAGE_BYTES;
    r->caller_pages_bytes = ((r->caller_bytes + page - 1) / page) * page;
    if (r->caller_pages_bytes >= budget) return 21;
    r->stack_bytes = budget - r->caller_pages_bytes;
    /* Layout from low to high: inaccessible area, stack, guard, buffers, guard.
     * Charge the entire last partial page of buffers to the wallet. */
    size_t total = lower_guard_bytes + budget + 2 * page;
    unsigned char *area = mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (area == MAP_FAILED) return 22;
    unsigned char *stack = area + lower_guard_bytes;
    unsigned char *buffers = stack + r->stack_bytes + page;
    if (mprotect(stack, r->stack_bytes, PROT_READ | PROT_WRITE) ||
        mprotect(buffers, r->caller_pages_bytes, PROT_READ | PROT_WRITE)) return 23;
    guard_begin = (uintptr_t)area;
    guard_end = (uintptr_t)stack;
    struct sigaction action = {0};
    action.sa_sigaction = fault;
    action.sa_flags = SA_ONSTACK | SA_SIGINFO;
    sigemptyset(&action.sa_mask);
    if (sigaction(SIGSEGV, &action, NULL)) return 24;
    struct worker w = {.scheme = s, .buffers = buffers, .row = r};
    w.diagnostic_stack.ss_size = (size_t)SIGSTKSZ;
    w.diagnostic_stack.ss_sp = malloc(w.diagnostic_stack.ss_size);
    if (!w.diagnostic_stack.ss_sp) return 25;
    pthread_attr_t attr;
    pthread_t thread;
    if (pthread_attr_init(&attr) || pthread_attr_setstack(&attr, stack, r->stack_bytes)) return 26;
    if (pthread_create(&thread, &attr, exercise, &w)) return 27;
    if (pthread_join(thread, NULL)) return 28;
    pthread_attr_destroy(&attr);
    free(w.diagnostic_stack.ss_sp);
    OQS_SIG_free(s);
    return munmap(area, total) == 0 ? 0 : 29;
}

/* liboqs builds differ in punctuation and in the PURE prefix for SLH-DSA.
 * Resolve only the requested algorithms and print the provider's actual name. */
static const char *resolve(const char *target) {
    for (int i = 0; i < OQS_SIG_alg_count(); ++i) {
        const char *name = OQS_SIG_alg_identifier(i);
        if (!name || !OQS_SIG_alg_is_enabled(name)) continue;
        char normalized[128];
        size_t n = 0;
        for (const unsigned char *p = (const unsigned char *)name; *p; ++p) {
            if (isalnum(*p) && n + 1 < sizeof(normalized)) normalized[n++] = (char)toupper(*p);
        }
        normalized[n] = 0;
        if (!strcmp(normalized, target)) return name;
        if (!strcmp(target, "SLHDSASHA2128S") && !strcmp(normalized, "SLHDSAPURESHA2128S")) return name;
    }
    return NULL;
}

int main(void) {
    const char *targets[] = {"FALCONPADDED512", "MLDSA44", "SLHDSASHA2128S"};
    const size_t budgets[] = {65536, 131072, 262144};
    const size_t count = sizeof(budgets) / sizeof(budgets[0]);
    long native_page = sysconf(_SC_PAGESIZE);
    if (native_page <= 0) return 1;
    size_t page = (size_t)native_page;
    if (budgets[0] % page || lower_guard_bytes % page) return 1;
    struct rlimit no_core = {0, 0};
    if (setrlimit(RLIMIT_CORE, &no_core)) return 1;
    struct receipt *r = mmap(NULL, sizeof(*r), PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    if (r == MAP_FAILED) return 1;
    OQS_init();
    printf("{\"liboqs\":\"%s\",\"page_bytes\":%zu,\"scope\":\"Linux worker stack plus page-rounded caller buffers\"}\n", OQS_version(), page);
    for (size_t a = 0; a < sizeof(targets) / sizeof(targets[0]); ++a) {
        const char *name = resolve(targets[a]);
        if (!name) { fprintf(stderr, "Required scheme unavailable: %s\n", targets[a]); return 1; }
        for (size_t b = 0; b < count; ++b) {
            unsigned verified = 0, guard_hits = 0;
            for (int sample = 1; sample <= TRIALS; ++sample) {
                memset(r, 0, sizeof(*r));
                fflush(stdout);
                pid_t pid = fork();
                if (pid < 0) return 1;
                if (pid == 0) _exit(trial(name, budgets[b], page, r));
                int status;
                pid_t waited;
                do { waited = waitpid(pid, &status, 0); } while (waited < 0 && errno == EINTR);
                if (waited != pid) return 1;
                int code = WIFEXITED(status) ? WEXITSTATUS(status) : -WTERMSIG(status);
                const char *outcome = code == 0 ? "verified" : code == LOWER_GUARD_HIT ? "lower_guard_hit" : "error";
                printf("{\"scheme\":\"%s\",\"budget_bytes\":%zu,\"trial\":%d,\"outcome\":\"%s\",\"exit_code_or_negative_signal\":%d,\"caller_bytes\":%zu,\"caller_pages_bytes\":%zu,\"stack_bytes\":%zu", name, budgets[b], sample, outcome, code, r->caller_bytes, r->caller_pages_bytes, r->stack_bytes);
                if (code == 0) printf(",\"signature_bytes\":%zu,\"keygen_ns\":%llu,\"sign_ns\":%llu,\"verify_ns\":%llu", r->signature_bytes, (unsigned long long)r->keygen_ns, (unsigned long long)r->sign_ns, (unsigned long long)r->verify_ns);
                puts("}");
                if (code != 0 && code != LOWER_GUARD_HIT) return 1;
                if (r->caller_pages_bytes + r->stack_bytes != budgets[b]) return 1;
                if (code == 0) ++verified; else ++guard_hits;
            }
            printf("{\"scheme\":\"%s\",\"budget_bytes\":%zu,\"verified_trials\":%u,\"lower_guard_hits\":%u}\n", name, budgets[b], verified, guard_hits);
            if (b + 1 == count && verified != TRIALS) return 1;
        }
    }
    OQS_destroy();
    if (munmap(r, sizeof(*r))) return 1;
    puts("{\"result\":\"PASS\",\"physical_device_measured\":false}");
    return 0;
}
