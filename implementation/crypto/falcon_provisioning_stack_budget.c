#define _GNU_SOURCE
#include <errno.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#include <oqs/oqs.h>

/* Linux/liboqs host experiment. Each trial has a fresh process and worker.
 * Stack mappings include the pthread runtime. Caller buffers, provider heap,
 * and the alternate signal stack are outside the measured mapping. */
enum phase { SETUP, KEYGEN, SIGN, VERIFY, VERIFY_CONTROL, PHASES };
static const char *const phase_name[] = {"setup", "keygen", "sign", "verify", "verify_control"};
enum { GUARD_EXIT = 40, OTHER_FAULT = 60, TRIAL_ERROR = 61, REPEATS = 3 };
static volatile sig_atomic_t phase = SETUP;
static uintptr_t mapping_start, stack_start, stack_end, mapping_end;
static const uint8_t message[] = "Sitoshi Falcon wallet provisioning check";

struct observation {
    uint64_t ns[PHASES];
    size_t signature_bytes;
};

struct job {
    OQS_SIG *alg;
    uint8_t *pk, *sk, *signature;
    stack_t diagnostics;
    int generate_on_worker;
    struct observation *obs;
};

static void fault_handler(int signo, siginfo_t *info, void *context) {
    (void)signo;
    (void)context;
    uintptr_t addr = (uintptr_t)info->si_addr;
    if ((addr >= mapping_start && addr < stack_start) ||
        (addr >= stack_end && addr < mapping_end))
        _exit(GUARD_EXIT + phase);
    _exit(OTHER_FAULT);
}

static uint64_t nanos(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) _exit(TRIAL_ERROR);
    return (uint64_t)t.tv_sec * 1000000000ULL + (uint64_t)t.tv_nsec;
}

static void *worker(void *arg) {
    struct job *j = arg;
    if (sigaltstack(&j->diagnostics, NULL)) _exit(TRIAL_ERROR);
    if (j->generate_on_worker) {
        phase = KEYGEN;
        uint64_t start = nanos();
        if (OQS_SIG_keypair(j->alg, j->pk, j->sk) != OQS_SUCCESS) _exit(TRIAL_ERROR);
        j->obs->ns[KEYGEN] = nanos() - start;
    }
    phase = SIGN;
    uint64_t start = nanos();
    size_t length = 0;
    if (OQS_SIG_sign(j->alg, j->signature, &length, message, sizeof(message)-1, j->sk) != OQS_SUCCESS ||
        length != j->alg->length_signature) _exit(TRIAL_ERROR);
    j->obs->ns[SIGN] = nanos() - start;
    j->obs->signature_bytes = length;

    phase = VERIFY;
    start = nanos();
    if (OQS_SIG_verify(j->alg, message, sizeof(message)-1, j->signature, length, j->pk) != OQS_SUCCESS)
        _exit(TRIAL_ERROR);
    j->obs->ns[VERIFY] = nanos() - start;
    phase = VERIFY_CONTROL;
    if (OQS_SIG_verify(j->alg, message, sizeof(message)-2, j->signature, length, j->pk) == OQS_SUCCESS)
        _exit(TRIAL_ERROR);
    phase = SETUP;
    return NULL;
}

static void trial(size_t budget, int generate_on_worker, struct observation *obs) {
    const size_t guard = 1024 * 1024;
    const size_t total = guard + budget + guard;
    void *mem = mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED) _exit(TRIAL_ERROR);
    mapping_start = (uintptr_t)mem;
    stack_start = mapping_start + guard;
    stack_end = stack_start + budget;
    mapping_end = mapping_start + total;
    if (mprotect((void *)stack_start, budget, PROT_READ | PROT_WRITE)) _exit(TRIAL_ERROR);

    struct sigaction act = {0};
    act.sa_sigaction = fault_handler;
    act.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigemptyset(&act.sa_mask);
    if (sigaction(SIGSEGV, &act, NULL) || sigaction(SIGBUS, &act, NULL)) _exit(TRIAL_ERROR);
    OQS_init();
    struct job j = {.generate_on_worker = generate_on_worker, .obs = obs};
    j.alg = OQS_SIG_new("Falcon-padded-512");
    if (!j.alg) _exit(TRIAL_ERROR);
    j.pk = malloc(j.alg->length_public_key);
    j.sk = malloc(j.alg->length_secret_key);
    j.signature = malloc(j.alg->length_signature);
    j.diagnostics.ss_size = 128 * 1024;
    j.diagnostics.ss_sp = malloc(j.diagnostics.ss_size);
    if (!j.pk || !j.sk || !j.signature || !j.diagnostics.ss_sp) _exit(TRIAL_ERROR);
    /* Model a provisioned wallet by preparing its key outside the bounded
     * worker. Library initialization and caller-buffer allocation are on the
     * main thread in both workflows. This is fresh keygen, not seed recovery. */
    if (!generate_on_worker && OQS_SIG_keypair(j.alg, j.pk, j.sk) != OQS_SUCCESS) _exit(TRIAL_ERROR);
    pthread_attr_t attr;
    pthread_t thread;
    if (pthread_attr_init(&attr) || pthread_attr_setguardsize(&attr, 0) ||
        pthread_attr_setstack(&attr, (void *)stack_start, budget) ||
        pthread_create(&thread, &attr, worker, &j) || pthread_join(thread, NULL)) _exit(TRIAL_ERROR);
    pthread_attr_destroy(&attr);
    OQS_MEM_secure_free(j.sk, j.alg->length_secret_key);
    free(j.pk);
    free(j.signature);
    free(j.diagnostics.ss_sp);
    OQS_SIG_free(j.alg);
    munmap(mem, total);
    _exit(0);
}

int main(void) {
    const size_t budgets[] = {32768, 65536, 131072, 262144, 1048576};
    const size_t count = sizeof(budgets) / sizeof(budgets[0]);
    struct rlimit core_limit = {0, 0};
    struct utsname host;
    if (setrlimit(RLIMIT_CORE, &core_limit) || uname(&host)) return 1;
    if (!OQS_SIG_alg_is_enabled("Falcon-padded-512")) {
        fputs("Falcon-padded-512 unavailable in linked liboqs\n", stderr);
        return 1;
    }
    struct observation *obs = mmap(NULL, sizeof(*obs), PROT_READ | PROT_WRITE,
                                   MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    if (obs == MAP_FAILED) return 1;
    printf("{\"algorithm\":\"Falcon-padded-512\",\"liboqs\":\"%s\",\"arch\":\"%s\",\"kernel\":\"%s\",\"page_bytes\":%ld}\n",
           OQS_version(), host.machine, host.release, sysconf(_SC_PAGESIZE));
    size_t smallest_all_pass[2] = {0, 0};
    int valid = 1;
    for (size_t b = 0; b < count; ++b) {
        for (int mode = 0; mode < 2; ++mode) {
            int successes = 0;
            for (int r = 0; r < REPEATS; ++r) {
                memset(obs, 0, sizeof(*obs));
                fflush(stdout);
                pid_t pid = fork();
                if (pid < 0) return 1;
                if (pid == 0) trial(budgets[b], mode, obs);
                int status;
                pid_t done;
                do { done = waitpid(pid, &status, 0); } while (done < 0 && errno == EINTR);
                if (done != pid) return 1;
                int code = WIFEXITED(status) ? WEXITSTATUS(status) : -1;
                int guarded = code >= GUARD_EXIT && code < GUARD_EXIT + PHASES;
                const char *outcome = code == 0 ? "verified" : guarded ? "guard_fault" : "trial_error";
                const char *where = guarded ? phase_name[code-GUARD_EXIT] : NULL;
                if (code == 0) ++successes;
                if (code != 0 && !guarded) valid = 0;
                printf("{\"workflow\":\"%s\",\"stack_mapping_bytes\":%zu,\"trial\":%d,\"outcome\":\"%s\",\"exit_code\":%d,\"signal\":%d",
                       mode ? "generate_sign_verify" : "provisioned_sign_verify", budgets[b], r+1,
                       outcome, code, WIFSIGNALED(status) ? WTERMSIG(status) : 0);
                if (where) printf(",\"guard_phase\":\"%s\"", where);
                if (code == 0) {
                    if (mode) printf(",\"keygen_ns\":%llu", (unsigned long long)obs->ns[KEYGEN]);
                    printf(",\"sign_ns\":%llu,\"verify_ns\":%llu,\"signature_bytes\":%zu",
                           (unsigned long long)obs->ns[SIGN], (unsigned long long)obs->ns[VERIFY], obs->signature_bytes);
                }
                puts("}");
            }
            if (successes == REPEATS && !smallest_all_pass[mode]) smallest_all_pass[mode] = budgets[b];
            if (b + 1 == count && successes != REPEATS) valid = 0;
        }
    }
    munmap(obs, sizeof(*obs));
    printf("{\"result\":\"%s\",\"smallest_tested_stack_with_all_trials_verified_bytes\":{\"provisioned\":%zu,\"generate_on_worker\":%zu},\"scope\":\"native Linux pthread stack mappings; physical device RAM and leakage unmeasured\"}\n",
           valid ? "PASS" : "INCONCLUSIVE", smallest_all_pass[0], smallest_all_pass[1]);
    return valid ? 0 : 1;
}
