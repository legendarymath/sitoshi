#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <errno.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <unistd.h>

/* Linux harness. Only the selected operation runs on the budgeted stack. */
enum operation { CALIBRATE, ENROLL, CHECK_PAYMENT };
enum outcome { DONE = 0, NO_STACK = 10, GUARD = 20, OTHER_FAULT = 21, BROKEN = 22 };
static const unsigned budgets[] = {24,32,48,64,96,128,256,512,4096};
static const char *const names[] = {"Falcon-padded-512", "ML-DSA-44", "SLH_DSA_PURE_SHA2_128S", "MAYO-1", "SQIsign-p324-3"};
#define COUNT(x) (sizeof(x) / sizeof((x)[0]))

struct fixture {
    OQS_SIG *alg;
    uint8_t *pk, *sk, *sig;
    size_t siglen;
    uint8_t digest[32];
};
struct job { enum operation op; struct fixture *f; int ok; };
static size_t page_size, min_stack;
static uintptr_t mapping_lo, stack_lo, stack_hi, mapping_hi;
static unsigned char diagnostic_stack[128 * 1024];

static void die(const char *what) { fprintf(stderr, "%s\n", what); exit(1); }
static void *allocate(size_t n) { void *p = malloc(n); if (!p) die("allocation failed"); return p; }

static int valid(const struct fixture *f) {
    return OQS_SIG_verify(f->alg, f->digest, sizeof f->digest, f->sig, f->siglen, f->pk) == OQS_SUCCESS;
}
static int payment_pair(struct fixture *f) {
    if (!valid(f)) return 0;
    f->digest[0] ^= 1;
    int rejected = !valid(f);
    f->digest[0] ^= 1;
    return rejected;
}
static int sign_fixture(struct fixture *f) {
    f->siglen = 0;
    return OQS_SIG_sign(f->alg, f->sig, &f->siglen, f->digest, sizeof f->digest, f->sk) == OQS_SUCCESS && f->siglen > 0 && f->siglen <= f->alg->length_signature;
}
static void on_fault(int sig, siginfo_t *info, void *context) {
    (void)sig; (void)context;
    uintptr_t p = (uintptr_t)info->si_addr;
    int in_guard = (mapping_lo <= p && p < stack_lo) || (stack_hi <= p && p < mapping_hi);
    _exit(in_guard ? GUARD : OTHER_FAULT);
}
__attribute__((noinline)) static int calibration(void) {
    volatile unsigned char frame[65536];
    for (size_t i = 0; i < sizeof frame; i += 256) frame[i] = (unsigned char)(i >> 8);
    return frame[sizeof frame - 256] == 255;
}
static void *worker(void *arg) {
    struct job *job = arg;
    stack_t alt = {.ss_sp = diagnostic_stack, .ss_size = sizeof diagnostic_stack, .ss_flags = 0};
    if (sigaltstack(&alt, NULL)) _exit(BROKEN);
    if (job->op == CALIBRATE) job->ok = calibration();
    else if (job->op == ENROLL) job->ok = OQS_SIG_keypair(job->f->alg, job->f->pk, job->f->sk) == OQS_SUCCESS;
    else job->ok = payment_pair(job->f);
    return NULL;
}
static size_t caller_bytes(enum operation op, const struct fixture *f) {
    if (op == CALIBRATE) return 0;
    if (op == ENROLL) return f->alg->length_public_key + f->alg->length_secret_key;
    return f->alg->length_public_key + f->alg->length_signature + sizeof f->digest;
}
static size_t stack_bytes(unsigned kib, size_t caller) {
    size_t total = (size_t)kib * 1024;
    return total > caller ? ((total - caller) / page_size) * page_size : 0;
}
static void child_run(enum operation op, struct fixture *f, size_t stack) {
    /* A large inaccessible range also catches a function that adjusts SP by several pages at once. */
    const size_t guard = 16u * 1024 * 1024;
    size_t length = guard + stack + guard;
    unsigned char *base = mmap(NULL, length, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED || mprotect(base + guard, stack, PROT_READ | PROT_WRITE)) _exit(BROKEN);
    mapping_lo = (uintptr_t)base; stack_lo = (uintptr_t)(base + guard);
    stack_hi = stack_lo + stack; mapping_hi = mapping_lo + length;
    struct sigaction action = {0};
    action.sa_sigaction = on_fault; action.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigemptyset(&action.sa_mask);
    if (sigaction(SIGSEGV, &action, NULL) || sigaction(SIGBUS, &action, NULL)) _exit(BROKEN);
    if (op == ENROLL) {
        /* The round trip must use the outputs of this key generation. */
        memset(f->pk, 0, f->alg->length_public_key);
        memset(f->sk, 0, f->alg->length_secret_key);
    }
    pthread_attr_t attr;
    if (pthread_attr_init(&attr) || pthread_attr_setguardsize(&attr, 0) || pthread_attr_setstack(&attr, base + guard, stack)) _exit(BROKEN);
    struct job job = {.op = op, .f = f, .ok = 0};
    pthread_t thread;
    if (pthread_create(&thread, &attr, worker, &job) || pthread_join(thread, NULL) || !job.ok) _exit(BROKEN);
    /* An enrollment gets credit only if the new pair signs, verifies, and rejects a changed payment on the ordinary stack. */
    if (op == ENROLL && !(sign_fixture(f) && payment_pair(f))) _exit(BROKEN);
    _exit(DONE);
}
static int trial(enum operation op, struct fixture *f, unsigned kib) {
    size_t stack = stack_bytes(kib, caller_bytes(op, f));
    if (stack < min_stack) return NO_STACK;
    pid_t pid = fork();
    if (pid < 0) die("fork failed");
    if (pid == 0) child_run(op, f, stack);
    int status;
    pid_t result;
    do { result = waitpid(pid, &status, 0); } while (result < 0 && errno == EINTR);
    if (result != pid || !WIFEXITED(status)) die("child failed without a classified result");
    int code = WEXITSTATUS(status);
    if (code != DONE && code != GUARD) {
        fprintf(stderr, "operation=%d budget_KiB=%u exit=%d\n", (int)op, kib, code);
        die("unexpected fault, setup error or cryptographic check failure");
    }
    return code;
}
struct cell { unsigned completed, guard, unsupported; };
static void panel(const char *name) {
    struct fixture f = {0};
    f.alg = OQS_SIG_new(name);
    if (!f.alg) { fprintf(stderr, "Unavailable algorithm: %s\n", name); exit(1); }
    f.pk = allocate(f.alg->length_public_key); f.sk = allocate(f.alg->length_secret_key); f.sig = allocate(f.alg->length_signature);
    struct cell cells[2][COUNT(budgets)] = {0};
    for (unsigned k = 0; k < 3; ++k) {
        OQS_randombytes(f.digest, sizeof f.digest);
        if (OQS_SIG_keypair(f.alg, f.pk, f.sk) != OQS_SUCCESS || !sign_fixture(&f) || !payment_pair(&f)) die("ordinary-stack fixture control failed");
        /* The same valid key, signature and digest feed every verification budget for this fixture. */
        for (unsigned phase = 0; phase < 2; ++phase) {
            enum operation op = phase == 0 ? ENROLL : CHECK_PAYMENT;
            for (size_t i = 0; i < COUNT(budgets); ++i) {
                int result = trial(op, &f, budgets[i]);
                struct cell *c = &cells[phase][i];
                if (result == DONE) ++c->completed;
                else if (result == GUARD) ++c->guard;
                else ++c->unsupported;
            }
        }
    }
    printf("{\"algorithm\":\"%s\",\"operations\":[", name);
    for (unsigned phase = 0; phase < 2; ++phase) {
        size_t caller = caller_bytes(phase == 0 ? ENROLL : CHECK_PAYMENT, &f);
        printf("%s{\"name\":\"%s\",\"caller_B\":%zu,\"cells\":[", phase ? "," : "", phase ? "verify_payment_pair" : "keygen", caller);
        for (size_t i = 0; i < COUNT(budgets); ++i) {
            struct cell c = cells[phase][i];
            if (c.completed + c.guard + c.unsupported != 3) die("incomplete cell");
            printf("%s[%u,%zu,%u,%u,%u]", i ? "," : "", budgets[i], stack_bytes(budgets[i], caller), c.completed, c.guard, c.unsupported);
        }
        printf("]}");
    }
    printf("]}");
    OQS_MEM_cleanse(f.sk, f.alg->length_secret_key);
    free(f.sk); free(f.pk); free(f.sig); OQS_SIG_free(f.alg);
}
int main(void) {
    struct utsname host;
    long page = sysconf(_SC_PAGESIZE), minimum = sysconf(_SC_THREAD_STACK_MIN);
    if (uname(&host) || page <= 0 || minimum <= 0) die("host stack geometry unavailable");
    page_size = (size_t)page; min_stack = (size_t)minimum;
    OQS_init();
    if (trial(CALIBRATE, NULL, 32) != GUARD || trial(CALIBRATE, NULL, 256) != DONE) die("64 KiB frame failed guard calibration");
    printf("{\"schema\":\"sitoshi-pq-independent-wallet-phases/1\",\"arch\":\"%s\",\"liboqs\":\"%s\",\"page_B\":%zu,\"pthread_min_B\":%zu,\"cell_columns\":[\"budget_KiB\",\"available_stack_B\",\"completed\",\"guard_address_fault\",\"below_pthread_min\"],\"panels\":[", host.machine, OQS_version(), page_size, min_stack);
    for (size_t i = 0; i < COUNT(names); ++i) { if (i) putchar(','); panel(names[i]); }
    puts("],\"scope\":\"Synthetic digests on Linux with an initialized backend. Budgets cover logical caller buffers plus mapped worker stack including pthread overhead. Heap, enrollment storage, diagnostics and ordinary-stack fixture checks are excluded. Verification uses signature capacity. Key generation samples fresh randomness per trial. These cells measure sampled host operations. Physical device RAM, leakage and consensus verifier pricing remain open.\",\"status\":\"passed\"}");
    OQS_destroy(); return 0;
}
