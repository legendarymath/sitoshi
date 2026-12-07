/* Linux/liboqs. Each child measures one stock operation on a bounded pthread
 * stack. Positive and changed-message checks run outside the measured region.
 * Input/output buffers and library heap allocations live outside that stack. */
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <ctype.h>
#include <errno.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

enum { ENROLL, SIGN, VERIFY, PHASES, KEYS = 3, CAPS = 4, GUARD_EXIT = 72 };
static const size_t cap_kib[CAPS] = {8192, 32, 64, 128};
static const char *phase_name[PHASES] = {"enroll", "sign", "verify"};
static const char *requested[] = {"ML-DSA-44", "Falcon-padded-512", "SLH-DSA-SHA2-128s", "MAYO-2", "SQIsign-p324-3"};

struct fixture {
    OQS_SIG *alg;
    uint8_t *pk, *sk, *sig;
    size_t sig_len;
    uint8_t msg[32];
};
struct observation { uint64_t ns; size_t sig_len; };
struct job {
    struct fixture *f;
    int phase;
    void *signal_mem;
    size_t signal_size;
    struct observation *result;
};

static uintptr_t mapping_start, stack_start, stack_end, mapping_end;
static volatile sig_atomic_t in_operation;

static void require(int ok, const char *why) {
    if (!ok) { fprintf(stderr, "profile error: %s\n", why); exit(1); }
}

static int pin_one_cpu(void) {
    cpu_set_t allowed, selected;
    require(sched_getaffinity(0, sizeof allowed, &allowed) == 0, "affinity read");
    for (int i = 0; i < CPU_SETSIZE; ++i) {
        if (CPU_ISSET(i, &allowed)) {
            CPU_ZERO(&selected);
            CPU_SET(i, &selected);
            require(sched_setaffinity(0, sizeof selected, &selected) == 0, "affinity set");
            return i;
        }
    }
    require(0, "no available CPU");
    return -1;
}

/* liboqs has used different separators and an explicit PURE qualifier. Match
 * only the named parameter set and reject ambiguous matches. */
static void normalized(const char *name, char out[128]) {
    size_t n = 0;
    while (*name) {
        if (strncasecmp(name, "pure", 4) == 0) { name += 4; continue; }
        unsigned char c = (unsigned char)*name++;
        if (isalnum(c)) {
            require(n + 1 < 128, "algorithm name too long");
            out[n++] = (char)tolower(c);
        }
    }
    out[n] = 0;
}

static OQS_SIG *open_scheme(const char *name) {
    char wanted[128], current[128];
    const char *found = NULL;
    normalized(name, wanted);
    for (size_t i = 0; i < (size_t)OQS_SIG_alg_count(); ++i) {
        const char *id = OQS_SIG_alg_identifier(i);
        if (!id || !OQS_SIG_alg_is_enabled(id)) continue;
        normalized(id, current);
        if (strcmp(wanted, current) == 0) {
            require(found == NULL, "ambiguous enabled algorithm");
            found = id;
        }
    }
    if (!found) fprintf(stderr, "required scheme missing: %s\n", name);
    require(found != NULL, "algorithm selection");
    OQS_SIG *alg = OQS_SIG_new(found);
    require(alg != NULL, "signature initialization");
    return alg;
}

static OQS_STATUS operation(struct fixture *f, int phase) {
    if (phase == ENROLL) return OQS_SIG_keypair(f->alg, f->pk, f->sk);
    if (phase == SIGN) {
        f->sig_len = 0;
        return OQS_SIG_sign(f->alg, f->sig, &f->sig_len, f->msg, sizeof f->msg, f->sk);
    }
    return OQS_SIG_verify(f->alg, f->msg, sizeof f->msg, f->sig, f->sig_len, f->pk);
}

static int check_binding(struct fixture *f) {
    if (!f->sig_len || f->sig_len > f->alg->length_signature) return 0;
    if (operation(f, VERIFY) != OQS_SUCCESS) return 0;
    f->msg[0] ^= 1;
    int bound = operation(f, VERIFY) != OQS_SUCCESS;
    f->msg[0] ^= 1;
    return bound;
}

static void guard_signal(int sig, siginfo_t *info, void *unused) {
    (void)unused;
    uintptr_t p = (uintptr_t)info->si_addr;
    int inside_guard = (mapping_start <= p && p < stack_start) ||
                       (stack_end <= p && p < mapping_end);
    if (sig == SIGSEGV && info->si_code == SEGV_ACCERR && in_operation && inside_guard)
        _exit(GUARD_EXIT);
    _exit(90);
}

static uint64_t cpu_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts)) _exit(91);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

static void *worker(void *arg) {
    struct job *j = arg;
    stack_t alt = {.ss_sp = j->signal_mem, .ss_size = j->signal_size};
    if (sigaltstack(&alt, NULL)) _exit(92);
    uint64_t begin = cpu_ns();
    in_operation = 1;
    OQS_STATUS status = operation(j->f, j->phase);
    in_operation = 0;
    uint64_t end = cpu_ns();
    if (status != OQS_SUCCESS || end <= begin) _exit(93);
    j->result->ns = end - begin;
    return NULL;
}

static void run_child(struct fixture *f, int phase, size_t stack_bytes, struct observation *result) {
    const size_t guard = 8u << 20;
    size_t total = stack_bytes + 2 * guard;
    uint8_t *map = mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (map == MAP_FAILED || mprotect(map + guard, stack_bytes, PROT_READ | PROT_WRITE)) _exit(94);
    mapping_start = (uintptr_t)map;
    stack_start = (uintptr_t)(map + guard);
    stack_end = stack_start + stack_bytes;
    mapping_end = mapping_start + total;
    struct sigaction action = {0};
    action.sa_sigaction = guard_signal;
    action.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigemptyset(&action.sa_mask);
    if (sigaction(SIGSEGV, &action, NULL)) _exit(95);
    size_t alt_bytes = (size_t)SIGSTKSZ + 65536;
    void *alt = malloc(alt_bytes);
    if (!alt) _exit(96);
    struct job job = {f, phase, alt, alt_bytes, result};
    pthread_attr_t attr;
    pthread_t tid;
    if (pthread_attr_init(&attr) || pthread_attr_setguardsize(&attr, 0) ||
        pthread_attr_setstack(&attr, map + guard, stack_bytes) ||
        pthread_create(&tid, &attr, worker, &job) || pthread_join(tid, NULL)) _exit(97);
    if (phase == ENROLL && operation(f, SIGN) != OQS_SUCCESS) _exit(98);
    if (!check_binding(f)) _exit(99);
    result->sig_len = f->sig_len;
    _exit(0);
}

static struct observation sample(struct fixture *f, int phase, size_t kib) {
    struct observation *shared = mmap(NULL, sizeof *shared, PROT_READ | PROT_WRITE,
                                      MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    require(shared != MAP_FAILED, "sample allocation");
    pid_t pid = fork();
    require(pid >= 0, "fork");
    if (pid == 0) run_child(f, phase, kib * 1024, shared);
    int status;
    pid_t got;
    do { got = waitpid(pid, &status, 0); } while (got < 0 && errno == EINTR);
    require(got == pid, "wait for sample");
    struct observation value = {0};
    if (WIFEXITED(status) && WEXITSTATUS(status) == 0) {
        value = *shared;
        require(value.ns > 0 && value.sig_len > 0, "missing positive observation");
    } else if (!(WIFEXITED(status) && WEXITSTATUS(status) == GUARD_EXIT && kib != cap_kib[0])) {
        fprintf(stderr, "%s %s %zu KiB wait status %d\n", f->alg->method_name, phase_name[phase], kib, status);
        require(0, "unexpected failure or failed wide-stack control");
    }
    require(munmap(shared, sizeof *shared) == 0, "sample cleanup");
    return value;
}

static size_t item_bytes(size_t n) {
    size_t prefix = n < 253 ? 1 : n <= UINT16_MAX ? 3 : n <= UINT32_MAX ? 5 : 9;
    return prefix + n;
}

static void profile(const char *name) {
    struct fixture f = {0};
    f.alg = open_scheme(name);
    f.pk = malloc(f.alg->length_public_key);
    f.sk = malloc(f.alg->length_secret_key);
    f.sig = malloc(f.alg->length_signature);
    require(f.pk && f.sk && f.sig, "fixture buffers");
    struct observation rows[CAPS][PHASES][KEYS];
    size_t wire[KEYS], signatures[KEYS];
    for (int k = 0; k < KEYS; ++k) {
        OQS_randombytes(f.msg, sizeof f.msg);
        require(operation(&f, ENROLL) == OQS_SUCCESS && operation(&f, SIGN) == OQS_SUCCESS &&
                check_binding(&f), "fresh stock fixture");
        signatures[k] = f.sig_len;
        wire[k] = item_bytes(f.alg->length_public_key) + item_bytes(f.sig_len);
        for (int step = 0; step < CAPS; ++step) {
            int c = step == 0 ? 0 : 1 + (step - 1 + k) % (CAPS - 1);
            for (int p = 0; p < PHASES; ++p) rows[c][p][k] = sample(&f, p, cap_kib[c]);
        }
    }
    printf("{\"scheme\":\"%s\",\"public_key_B\":%zu,\"fixture_sig_B\":[%zu,%zu,%zu],\"fixture_two_items_B\":[%zu,%zu,%zu],\"panels\":[",
           f.alg->method_name, f.alg->length_public_key, signatures[0], signatures[1], signatures[2], wire[0], wire[1], wire[2]);
    for (int c = 0; c < CAPS; ++c) {
        printf("%s{\"stack_KiB\":%zu", c ? "," : "", cap_kib[c]);
        for (int p = 0; p < PHASES; ++p) {
            printf(",\"%s\":[", phase_name[p]);
            for (int k = 0; k < KEYS; ++k) {
                const struct observation v = rows[c][p][k];
                if (k) putchar(',');
                if (v.ns) printf("%llu", (unsigned long long)v.ns);
                else printf("\"guard_fault\"");
            }
            putchar(']');
        }
        putchar('}');
    }
    printf("]}");
    OQS_MEM_secure_free(f.sk, f.alg->length_secret_key);
    free(f.pk); free(f.sig); OQS_SIG_free(f.alg);
}

int main(void) {
    const struct rlimit no_core = {0, 0};
    require(setrlimit(RLIMIT_CORE, &no_core) == 0, "disable core files");
    int cpu = pin_one_cpu();
    struct utsname host;
    require(uname(&host) == 0, "host architecture");
    OQS_init();
    printf("{\"liboqs\":\"%s\",\"machine\":\"%s\",\"logical_cpu\":%d,\"unit\":\"worker thread CPU ns or guard_fault\",\"schemes\":[", OQS_version(), host.machine, cpu);
    for (size_t i = 0; i < sizeof requested / sizeof requested[0]; ++i) {
        if (i) putchar(',');
        profile(requested[i]);
    }
    puts("],\"status\":\"passed\",\"scope\":\"Warm Linux host backends. Stack budgets include pthread overhead. Enrollment samples generate fresh keys at each cap. Signing and verification use matching fixture keys across caps. The two item sizes exclude the witness count, script, control block and any sighash suffix. Heap, firmware, leakage and a worst-case stack bound remain unmeasured.\"}");
    OQS_destroy();
    return 0;
}
