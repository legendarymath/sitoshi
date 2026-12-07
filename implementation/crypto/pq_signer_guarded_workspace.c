#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <errno.h>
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
#include <unistd.h>

/* Each child runs one payment. Only the payment worker uses the bounded stack.
 * The enrolled keys model external storage and are copied into one reusable slot.
 * Heap, instrumentation, library globals and enrollment storage are outside the budget. */
static const char *names[] = {"Falcon-padded-512", "ML-DSA-44", "SLH_DSA_PURE_SHA2_128S", "MAYO-1", "SQIsign-p324-3"};
static const size_t budgets_kib[] = {24, 32, 48, 64, 96, 128, 256, 512, 4096};
enum { ALGS = sizeof names / sizeof names[0], TIERS = sizeof budgets_kib / sizeof budgets_kib[0], KEYS = 3 };
enum { SIGN = 1, VERIFY = 2, CONTROL = 3, GUARD = 40, SETUP_ERROR = 70, PAYMENT_ERROR = 71 };
static const size_t guard_bytes = 8u * 1024u * 1024u;
static uintptr_t mapping_start, stack_start, stack_end, mapping_end;
static volatile sig_atomic_t phase;
static size_t page_size;

struct payment {
    OQS_SIG *alg;
    const uint8_t *enrolled_pk, *enrolled_sk;
    uint8_t *digest, *sig, *slot;
    size_t slot_bytes, sig_bytes;
    unsigned key_index;
};
struct result {
    size_t arena, stack[TIERS];
    unsigned completed[TIERS], sign_guard[TIERS], verify_guard[TIERS];
};

static void fault_handler(int signo, siginfo_t *info, void *context) {
    (void)context;
    uintptr_t address = (uintptr_t)info->si_addr;
    if ((address >= mapping_start && address < stack_start) ||
        (address >= stack_end && address < mapping_end)) {
        _exit(GUARD + phase);
    }
    _exit(128 + signo);
}

__attribute__((noinline)) static void touch_control_frame(void) {
    volatile unsigned char frame[64u * 1024u];
    for (size_t i = 0; i < sizeof frame; i += 1024) frame[i] = (unsigned char)(i / 1024);
    if (frame[63u * 1024u] != 63) _exit(SETUP_ERROR);
}

static void *worker(void *arg) {
    struct payment *p = arg;
    /* sigaltstack is thread-local. Its storage is diagnostic and lives off stack. */
    stack_t diagnostic = {0};
    diagnostic.ss_size = 128u * 1024u;
    diagnostic.ss_sp = malloc(diagnostic.ss_size);
    if (!diagnostic.ss_sp || sigaltstack(&diagnostic, NULL)) _exit(SETUP_ERROR);
    if (!p) {
        phase = CONTROL;
        touch_control_frame();
    } else {
        memcpy(p->slot, p->enrolled_sk, p->alg->length_secret_key);
        phase = SIGN;
        if (OQS_SIG_sign(p->alg, p->sig, &p->sig_bytes, p->digest, 32, p->slot) != OQS_SUCCESS ||
            !p->sig_bytes || p->sig_bytes > p->alg->length_signature) _exit(PAYMENT_ERROR);
        phase = 0;
        OQS_MEM_cleanse(p->slot, p->slot_bytes);
        memcpy(p->slot, p->enrolled_pk, p->alg->length_public_key);
        phase = VERIFY;
        if (OQS_SIG_verify(p->alg, p->digest, 32, p->sig, p->sig_bytes, p->slot) != OQS_SUCCESS) _exit(PAYMENT_ERROR);
    }
    phase = 0;
    stack_t disabled = {0};
    disabled.ss_flags = SS_DISABLE;
    if (sigaltstack(&disabled, NULL)) _exit(SETUP_ERROR);
    free(diagnostic.ss_sp);
    return NULL;
}

static size_t arena_bytes(const OQS_SIG *alg) {
    size_t slot = alg->length_secret_key > alg->length_public_key ? alg->length_secret_key : alg->length_public_key;
    return 32 + alg->length_signature + slot;
}

static void child_probe(struct payment *p, size_t stack_bytes) {
    alarm(90);
    size_t span = stack_bytes + 2 * guard_bytes;
    void *mapping = mmap(NULL, span, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mapping == MAP_FAILED) _exit(SETUP_ERROR);
    mapping_start = (uintptr_t)mapping;
    stack_start = mapping_start + guard_bytes;
    stack_end = stack_start + stack_bytes;
    mapping_end = mapping_start + span;
    if (mprotect((void *)stack_start, stack_bytes, PROT_READ | PROT_WRITE)) _exit(SETUP_ERROR);
    struct sigaction action = {0};
    action.sa_sigaction = fault_handler;
    action.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigemptyset(&action.sa_mask);
    if (sigaction(SIGSEGV, &action, NULL) || sigaction(SIGBUS, &action, NULL)) _exit(SETUP_ERROR);
    if (p) {
        p->digest = malloc(arena_bytes(p->alg));
        if (!p->digest) _exit(SETUP_ERROR);
        p->sig = p->digest + 32;
        p->slot = p->sig + p->alg->length_signature;
        p->slot_bytes = arena_bytes(p->alg) - 32 - p->alg->length_signature;
        for (unsigned i = 0; i < 32; ++i) p->digest[i] = (uint8_t)(17 * i + p->key_index);
    }
    pthread_attr_t attr;
    pthread_t thread;
    if (pthread_attr_init(&attr) || pthread_attr_setguardsize(&attr, 0) ||
        pthread_attr_setstack(&attr, (void *)stack_start, stack_bytes) ||
        pthread_create(&thread, &attr, worker, p) || pthread_join(thread, NULL)) _exit(SETUP_ERROR);
    if (p) {
        /* Independent replay on the ordinary stack uses the original enrolled key. */
        if (OQS_SIG_verify(p->alg, p->digest, 32, p->sig, p->sig_bytes, p->enrolled_pk) != OQS_SUCCESS) _exit(PAYMENT_ERROR);
        p->digest[0] ^= 1;
        if (OQS_SIG_verify(p->alg, p->digest, 32, p->sig, p->sig_bytes, p->enrolled_pk) == OQS_SUCCESS) _exit(PAYMENT_ERROR);
    }
    _exit(0);
}

static int probe(struct payment *p, size_t stack_bytes) {
    pid_t pid = fork();
    if (pid < 0) return SETUP_ERROR;
    if (!pid) child_probe(p, stack_bytes);
    int status;
    pid_t waited;
    do { waited = waitpid(pid, &status, 0); } while (waited < 0 && errno == EINTR);
    if (waited != pid) return SETUP_ERROR;
    if (WIFEXITED(status)) return WEXITSTATUS(status);
    return WIFSIGNALED(status) ? 128 + WTERMSIG(status) : SETUP_ERROR;
}

static int measure(const char *name, struct result *r) {
    OQS_SIG *alg = OQS_SIG_new(name);
    if (!alg) { fprintf(stderr, "Unavailable algorithm %s\n", name); return 0; }
    uint8_t *pk = malloc(alg->length_public_key), *sk = malloc(alg->length_secret_key);
    if (!pk || !sk) return 0;
    r->arena = arena_bytes(alg);
    for (unsigned k = 0; k < KEYS; ++k) {
        if (OQS_SIG_keypair(alg, pk, sk) != OQS_SUCCESS) return 0;
        struct payment p = {.alg = alg, .enrolled_pk = pk, .enrolled_sk = sk, .key_index = k};
        for (int i = 0; i < TIERS; ++i) {
            size_t budget = budgets_kib[i] * 1024;
            if (budget <= r->arena) continue;
            size_t stack = (budget - r->arena) / page_size * page_size;
            if (stack < (size_t)PTHREAD_STACK_MIN) continue;
            r->stack[i] = stack;
            int rc = probe(&p, stack);
            if (rc == 0) ++r->completed[i];
            else if (rc == GUARD + SIGN) ++r->sign_guard[i];
            else if (rc == GUARD + VERIFY) ++r->verify_guard[i];
            else { fprintf(stderr, "%s key=%u budget_KiB=%zu unexpected_exit=%d\n", name, k, budgets_kib[i], rc); return 0; }
        }
    }
    OQS_MEM_secure_free(sk, alg->length_secret_key);
    free(pk);
    OQS_SIG_free(alg);
    if (r->completed[TIERS-1] != KEYS) { fprintf(stderr, "%s failed the large-stack control\n", name); return 0; }
    return 1;
}

int main(void) {
    struct rlimit no_core = {0, 0};
    if (setrlimit(RLIMIT_CORE, &no_core)) return 2;
    long page = sysconf(_SC_PAGESIZE);
    if (page <= 0 || guard_bytes % (size_t)page) return 2;
    page_size = (size_t)page;
    cpu_set_t allowed, one;
    if (sched_getaffinity(0, sizeof allowed, &allowed)) return 2;
    int cpu = 0;
    while (cpu < CPU_SETSIZE && !CPU_ISSET(cpu, &allowed)) ++cpu;
    if (cpu == CPU_SETSIZE) return 2;
    CPU_ZERO(&one); CPU_SET(cpu, &one);
    if (sched_setaffinity(0, sizeof one, &one)) return 2;
    int small_control = probe(NULL, 32u * 1024u), large_control = probe(NULL, 256u * 1024u);
    if (small_control != GUARD + CONTROL || large_control != 0) {
        fprintf(stderr, "Stack calibration failed: small=%d large=%d\n", small_control, large_control); return 2;
    }
    OQS_init();
    struct result results[ALGS] = {0};
    for (int a = 0; a < ALGS; ++a) if (!measure(names[a], &results[a])) return 3;
    printf("{\"schema\":\"sitoshi-guarded-payment-workspace/1\",\"status\":\"passed\",\"liboqs\":\"%s\",\"cpu\":%d,\"page_B\":%zu,\"keys_per_algorithm\":%d,\"control_32KiB\":\"guard\",\"control_256KiB\":\"completed\",\"results\":[", OQS_version(), cpu, page_size, KEYS);
    for (int a = 0; a < ALGS; ++a) {
        struct result *r = &results[a];
        printf("%s{\"algorithm\":\"%s\",\"caller_B\":%zu,\"cells\":[", a ? "," : "", names[a], r->arena);
        for (int i = 0; i < TIERS; ++i) {
            printf("%s{\"budget_KiB\":%zu,\"worker_stack_B\":%zu,\"tested\":%u,\"completed\":%u,\"sign_guard\":%u,\"verify_guard\":%u}", i ? "," : "", budgets_kib[i], r->stack[i], r->stack[i] ? (unsigned)KEYS : 0u, r->completed[i], r->sign_guard[i], r->verify_guard[i]);
        }
        printf("]}");
    }
    puts("],\"scope\":\"Synthetic payments. Budgets cover logical caller buffers plus the entire mapped worker stack, including pthread overhead. Enrollment storage, library heap, allocator overhead and diagnostics are excluded. A passing cell describes these keys and runs. Zero tested means no supported stack fits.\"}");
    OQS_destroy();
    return 0;
}
