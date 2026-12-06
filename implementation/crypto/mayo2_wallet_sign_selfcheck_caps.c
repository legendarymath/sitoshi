#define _GNU_SOURCE
#include <oqs/oqs.h>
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
#include <sys/utsname.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

/* Linux, downward-growing pthread stacks. All keys are ephemeral fixtures.
 * The stack allowance includes pthread startup and measurement frames. Heap,
 * caller-owned buffers and the diagnostic signal stack are outside the cap. */
static const unsigned caps_kib[] = {2048, 64, 128, 192, 256, 384, 512};
enum { KEYS = 3, SIGN_GUARD = 71, CHECK_GUARD = 72, HARNESS_ERROR = 90 };
struct receipt {
    size_t length;
    uint64_t sign_ns, check_ns;
    unsigned char wire[];
};
struct job {
    OQS_SIG *alg;
    unsigned char *pk, *sk;
    unsigned char digest[32];
    struct receipt *out;
    void *stack_base, *signal_base;
    size_t stack_size, signal_size;
};
static uintptr_t low_guard, stack_start;
static volatile sig_atomic_t phase;

static void require(int condition, const char *what) {
    if (!condition) { fprintf(stderr, "FAIL: %s\n", what); exit(1); }
}
static void on_fault(int sig, siginfo_t *info, void *context) {
    (void)context;
    uintptr_t addr = (uintptr_t)info->si_addr;
    if (sig == SIGSEGV && info->si_code == SEGV_ACCERR &&
        addr >= low_guard && addr < stack_start &&
        (phase == SIGN_GUARD || phase == CHECK_GUARD)) _exit(phase);
    _exit(HARNESS_ERROR);
}
static uint64_t thread_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) _exit(HARNESS_ERROR);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
static void *sign_and_check(void *arg) {
    struct job *j = arg;
    stack_t alt = {.ss_sp = j->signal_base, .ss_size = j->signal_size};
    if (sigaltstack(&alt, NULL)) _exit(HARNESS_ERROR);
    pthread_attr_t actual;
    void *base = NULL;
    size_t size = 0;
    if (pthread_getattr_np(pthread_self(), &actual) ||
        pthread_attr_getstack(&actual, &base, &size) ||
        pthread_attr_destroy(&actual) || base != j->stack_base || size != j->stack_size)
        _exit(HARNESS_ERROR);
    struct receipt *r = j->out;
    phase = SIGN_GUARD;
    uint64_t start = thread_ns();
    if (OQS_SIG_sign(j->alg, r->wire, &r->length, j->digest, sizeof j->digest, j->sk) != OQS_SUCCESS)
        _exit(HARNESS_ERROR);
    r->sign_ns = thread_ns() - start;
    if (!r->length || r->length > j->alg->length_signature) _exit(HARNESS_ERROR);
    phase = CHECK_GUARD;
    start = thread_ns();
    if (OQS_SIG_verify(j->alg, j->digest, sizeof j->digest, r->wire, r->length, j->pk) != OQS_SUCCESS)
        _exit(HARNESS_ERROR);
    r->check_ns = thread_ns() - start;
    phase = 0;
    return NULL;
}
static void capped_child(struct job *j, size_t size) {
    const size_t guard = 8u * 1024 * 1024;
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    if (!page || size % page || guard % page) _exit(HARNESS_ERROR);
    unsigned char *region = mmap(NULL, guard + size + page, PROT_NONE,
                                 MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (region == MAP_FAILED) _exit(HARNESS_ERROR);
    j->stack_base = region + guard;
    j->stack_size = size;
    if (mprotect(j->stack_base, size, PROT_READ | PROT_WRITE)) _exit(HARNESS_ERROR);
    low_guard = (uintptr_t)region;
    stack_start = (uintptr_t)j->stack_base;
    j->signal_size = 128u * 1024;
    j->signal_base = mmap(NULL, j->signal_size, PROT_READ | PROT_WRITE,
                          MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (j->signal_base == MAP_FAILED) _exit(HARNESS_ERROR);
    struct sigaction act = {0};
    act.sa_sigaction = on_fault;
    act.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigemptyset(&act.sa_mask);
    if (sigaction(SIGSEGV, &act, NULL)) _exit(HARNESS_ERROR);
    pthread_attr_t attr;
    pthread_t worker;
    if (pthread_attr_init(&attr) || pthread_attr_setguardsize(&attr, 0) ||
        pthread_attr_setstack(&attr, j->stack_base, size) ||
        pthread_create(&worker, &attr, sign_and_check, j) ||
        pthread_join(worker, NULL)) _exit(HARNESS_ERROR);
    _exit(0);
}
static int run_cap(struct job *j, unsigned cap, size_t receipt_bytes) {
    memset(j->out, 0, receipt_bytes);
    pid_t pid = fork();
    require(pid >= 0, "fork");
    if (pid == 0) capped_child(j, (size_t)cap * 1024);
    int status;
    pid_t result;
    do { result = waitpid(pid, &status, 0); } while (result < 0 && errno == EINTR);
    require(result == pid && WIFEXITED(status), "worker terminated outside classified guard");
    int code = WEXITSTATUS(status);
    if (code != 0 && code != SIGN_GUARD && code != CHECK_GUARD) {
        fprintf(stderr, "worker error: scheme=%s cap_KiB=%u exit=%d\n", j->alg->method_name, cap, code);
        exit(1);
    }
    if (code != SIGN_GUARD) {
        struct receipt *r = j->out;
        require(r->length && r->length <= j->alg->length_signature, "returned signature length");
        require(OQS_SIG_verify(j->alg, j->digest, 32, r->wire, r->length, j->pk) == OQS_SUCCESS,
                "independent verification on original public key");
        unsigned char other[32];
        memcpy(other, j->digest, sizeof other);
        other[0] ^= 1;
        require(OQS_SIG_verify(j->alg, other, 32, r->wire, r->length, j->pk) != OQS_SUCCESS,
                "changed payment digest accepted");
    }
    return code;
}
static int pin_core(void) {
    cpu_set_t allowed, one;
    require(!sched_getaffinity(0, sizeof allowed, &allowed), "get affinity");
    for (int i = 0; i < CPU_SETSIZE; ++i) {
        if (!CPU_ISSET(i, &allowed)) continue;
        CPU_ZERO(&one);
        CPU_SET(i, &one);
        require(!sched_setaffinity(0, sizeof one, &one), "set affinity");
        return i;
    }
    require(0, "no allowed core");
    return -1;
}
static void panel(const char *name) {
    struct job j = {0};
    j.alg = OQS_SIG_new(name);
    require(j.alg != NULL, name);
    size_t bytes = sizeof(struct receipt) + j.alg->length_signature;
    j.out = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    j.pk = malloc(j.alg->length_public_key);
    j.sk = malloc(j.alg->length_secret_key);
    require(j.out != MAP_FAILED && j.pk && j.sk, "fixture allocation");
    for (size_t k = 0; k < KEYS; ++k) {
        require(OQS_SIG_keypair(j.alg, j.pk, j.sk) == OQS_SUCCESS, "fixture key generation");
        for (size_t b = 0; b < sizeof j.digest; ++b) j.digest[b] = (unsigned char)(17 * b + k);
        const size_t n = sizeof caps_kib / sizeof caps_kib[0];
        for (size_t i = 0; i < n; ++i) {
            /* Establish a working control for this key, then rotate cap order. */
            unsigned cap = caps_kib[i == 0 ? 0 : 1 + (i - 1 + k) % (n - 1)];
            int code = run_cap(&j, cap, bytes);
            require(i != 0 || code == 0, "roomy same-key control");
            const char *verdict = code == 0 ? "signed_and_checked" :
                                  code == SIGN_GUARD ? "sign_guard" : "selfcheck_guard";
            printf("{\"scheme\":\"%s\",\"key\":%zu,\"cap_KiB\":%u,\"result\":\"%s\",\"pk_B\":%zu",
                   j.alg->method_name, k, cap, verdict, j.alg->length_public_key);
            if (code != SIGN_GUARD) printf(",\"sig_B\":%zu,\"sign_thread_ns\":%" PRIu64, j.out->length, j.out->sign_ns);
            if (!code) printf(",\"selfcheck_thread_ns\":%" PRIu64, j.out->check_ns);
            puts("}");
        }
    }
    munmap(j.out, bytes);
    OQS_MEM_cleanse(j.sk, j.alg->length_secret_key);
    free(j.sk);
    free(j.pk);
    OQS_SIG_free(j.alg);
}
int main(void) {
    setvbuf(stdout, NULL, _IOLBF, 0);
    int cpu = pin_core();
    struct utsname host;
    require(!uname(&host), "uname");
    OQS_init();
    printf("{\"arch\":\"%s\",\"liboqs\":\"%s\",\"cpu\":%d,\"unit\":\"pthread stack KiB\"}\n",
           host.machine, OQS_version(), cpu);
    panel("MAYO-1");
    panel("MAYO-2");
    panel("Falcon-padded-512");
    panel("ML-DSA-44");
    const char *slh = "SLH_DSA_PURE_SHA2_128S";
    if (!OQS_SIG_alg_is_enabled(slh)) slh = "SLH-DSA-SHA2-128s";
    panel(slh);
    OQS_destroy();
    puts("{\"status\":\"PASS\",\"scope\":\"observed stack-cap outcomes on this native build; signing and self-check only\"}");
    return 0;
}
