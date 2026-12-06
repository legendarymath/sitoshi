#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

/* Linux host benchmark. All key and signing tapes are public test vectors.
 * The callback copies precomputed bytes. Production entropy-source frames,
 * library heap, key generation and device firmware are outside this budget. */
#define TAPE_BYTES (4u << 20)
#define GUARD_BYTES (8u << 20)
#define MAX_STACK_BYTES (1u << 20)
enum { SETUP = 1, BUFFERS, SIGN, VERIFY, CHANGED };
enum { GUARD_EXIT = 40, ERROR_EXIT = 80 };
static const char *const phases[] = {"", "setup", "buffers", "sign", "verify", "changed_verify"};
static unsigned char tape[TAPE_BYTES], alt_mem[128u << 10];
static size_t cursor;
static uintptr_t guard_lo, guard_hi;
static volatile sig_atomic_t phase;
static size_t page_bytes;

struct fixture {
    OQS_SIG *alg;
    unsigned char *pk, *sk, *reference, *external;
    uint8_t msg[32], changed[32];
    size_t reference_len, sign_rng, buffer_bytes;
    int on_stack;
};
struct timing { uint64_t sign_ns, verify_ns; };
static struct timing *sample;

static void require(int ok, const char *what) {
    if (!ok) { fprintf(stderr, "benchmark error: %s\n", what); exit(ERROR_EXIT); }
}
static uint64_t thread_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread CPU clock");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
static void read_rng(uint8_t *out, size_t n) {
    if (n > TAPE_BYTES - cursor) { static const char s[] = "public RNG tape exhausted\n"; (void)write(2, s, sizeof(s)-1); _exit(ERROR_EXIT); }
    memcpy(out, tape + cursor, n);
    cursor += n;
}
static void load_tape(FILE *f, int slot) {
    require(fseek(f, (long)slot * TAPE_BYTES, SEEK_SET) == 0, "seek fixture tape");
    require(fread(tape, 1, sizeof(tape), f) == sizeof(tape), "read fixture tape");
    cursor = 0;
}
static void normalize(const char *src, char *dst, size_t cap) {
    size_t n = 0;
    while (*src) {
        unsigned char c = (unsigned char)*src++;
        if (isalnum(c)) { require(n + 1 < cap, "algorithm identifier length"); dst[n++] = (char)tolower(c); }
    }
    dst[n] = 0;
}
static const char *resolve(int family) {
    const char *match = NULL;
    for (int i = 0; i < OQS_SIG_alg_count(); ++i) {
        const char *name = OQS_SIG_alg_identifier((size_t)i);
        if (!name || !OQS_SIG_alg_is_enabled(name)) continue;
        char id[256]; normalize(name, id, sizeof(id));
        int wanted = family ? !strcmp(id, "sqisignp3243") :
            (!strcmp(id, "slhdsasha2128s") || !strcmp(id, "slhdsapuresha2128s"));
        if (wanted) {
            if (match) { fprintf(stderr, "ambiguous methods: %s and %s\n", match, name); return NULL; }
            match = name;
        }
    }
    if (!match) {
        fprintf(stderr, "missing %s; enabled related identifiers:", family ? "SQIsign-p324-3" : "pure SLH-DSA SHA2-128s");
        for (int i = 0; i < OQS_SIG_alg_count(); ++i) {
            const char *name = OQS_SIG_alg_identifier((size_t)i);
            if (!name || !OQS_SIG_alg_is_enabled(name)) continue;
            char id[256]; normalize(name, id, sizeof(id));
            if (family ? strstr(id, "sqi") != NULL : (strstr(id, "128s") && strstr(id, "sha2"))) fprintf(stderr, " %s", name);
        }
        fputc('\n', stderr);
    }
    return match;
}
static void fault(int sig, siginfo_t *info, void *context) {
    (void)context;
    uintptr_t addr = (uintptr_t)info->si_addr;
    if (sig == SIGSEGV && info->si_code == SEGV_ACCERR && addr >= guard_lo && addr < guard_hi && phase >= SETUP && phase <= CHANGED)
        _exit(GUARD_EXIT + phase);
    _exit(ERROR_EXIT + 1);
}
static __attribute__((noinline)) void spend(struct fixture *f) {
    phase = BUFFERS;
    unsigned char *pk = f->on_stack ? __builtin_alloca(f->buffer_bytes) : f->external;
    unsigned char *sk = pk + f->alg->length_public_key;
    unsigned char *sig = sk + f->alg->length_secret_key;
    memcpy(pk, f->pk, f->alg->length_public_key);
    memcpy(sk, f->sk, f->alg->length_secret_key);
    memset(sig, 0, f->alg->length_signature);
    size_t n = 0;
    phase = SIGN;
    uint64_t start = thread_ns();
    OQS_STATUS rc = OQS_SIG_sign(f->alg, sig, &n, f->msg, sizeof(f->msg), sk);
    sample->sign_ns = thread_ns() - start;
    require(rc == OQS_SUCCESS && n == f->reference_len && cursor == f->sign_rng, "signature length or randomness replay");
    require(memcmp(sig, f->reference, n) == 0, "signature byte replay");
    phase = VERIFY;
    start = thread_ns();
    rc = OQS_SIG_verify(f->alg, f->msg, sizeof(f->msg), sig, n, pk);
    sample->verify_ns = thread_ns() - start;
    require(rc == OQS_SUCCESS, "valid digest rejected");
    phase = CHANGED;
    require(OQS_SIG_verify(f->alg, f->changed, sizeof(f->changed), sig, n, pk) != OQS_SUCCESS, "changed digest accepted");
    phase = SETUP;
}
static void *worker(void *arg) {
    stack_t alt = {.ss_sp = alt_mem, .ss_size = sizeof(alt_mem)};
    require(sigaltstack(&alt, NULL) == 0, "worker alternate signal stack");
    spend(arg);
    return NULL;
}
/* Only a fault inside the mapped lower guard counts as a lower observation.
 * SIGALRM, unexpected addresses and pthread errors fail the whole measurement. */
static int probe(struct fixture *f, size_t pages) {
    fflush(NULL);
    pid_t child = fork(); require(child >= 0, "fork");
    if (child == 0) {
        alarm(20);
        cursor = 0; phase = SETUP;
        size_t bytes = pages * page_bytes;
        uint8_t *region = mmap(NULL, GUARD_BYTES + bytes + page_bytes, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        require(region != MAP_FAILED, "stack mapping");
        uint8_t *base = region + GUARD_BYTES;
        guard_lo = (uintptr_t)region; guard_hi = (uintptr_t)base;
        require(mprotect(base, bytes, PROT_READ | PROT_WRITE) == 0, "stack protection");
        struct sigaction sa = {.sa_sigaction = fault, .sa_flags = SA_SIGINFO | SA_ONSTACK};
        sigemptyset(&sa.sa_mask); require(sigaction(SIGSEGV, &sa, NULL) == 0, "guard handler");
        pthread_attr_t at; pthread_t th;
        require(pthread_attr_init(&at) == 0 && pthread_attr_setstack(&at, base, bytes) == 0, "requested pthread stack");
        int err = pthread_create(&th, &at, worker, f);
        if (err) fprintf(stderr, "pthread_create at %zu B: %s\n", bytes, strerror(err));
        require(err == 0 && pthread_join(th, NULL) == 0, "worker lifecycle");
        _exit(0);
    }
    int status; pid_t got;
    do { got = waitpid(child, &status, 0); } while (got < 0 && errno == EINTR);
    require(got == child, "wait for probe");
    if (!WIFEXITED(status)) { fprintf(stderr, "probe signal %d at %zu B\n", WTERMSIG(status), pages * page_bytes); exit(ERROR_EXIT); }
    int code = WEXITSTATUS(status);
    if (code == 0) return 0;
    if (code > GUARD_EXIT && code <= GUARD_EXIT + CHANGED) return code - GUARD_EXIT;
    fprintf(stderr, "unclassified probe error %d at %zu B\n", code, pages * page_bytes); exit(ERROR_EXIT);
}
static void boundary(struct fixture *f, int index) {
    long min_stack = sysconf(_SC_THREAD_STACK_MIN);
    require(min_stack > 0, "minimum pthread stack");
    size_t lo = ((size_t)min_stack + page_bytes - 1) / page_bytes, hi = lo;
    int lower_phase = probe(f, lo);
    if (lower_phase) {
        hi = MAX_STACK_BYTES / page_bytes;
        require(hi > lo && probe(f, hi) == 0, "no fit at maximum requested stack");
        while (hi - lo > 1) {
            size_t mid = lo + (hi - lo) / 2;
            int outcome = probe(f, mid);
            if (outcome) { lo = mid; lower_phase = outcome; } else hi = mid;
        }
        require(probe(f, lo) == lower_phase, "lower guard phase did not repeat");
    }
    require(probe(f, hi) == 0, "passing endpoint did not repeat");
    char lower[48] = "null";
    if (lower_phase) snprintf(lower, sizeof(lower), "%zu", lo * page_bytes);
    printf("{\"method\":\"%s\",\"fixture\":%d,\"buffers\":\"%s\",\"pk_B\":%zu,\"sk_B\":%zu,\"sig_B\":%zu,\"wallet_buffer_B\":%zu,\"page_B\":%zu,\"guard_stack_B\":%s,\"guard_phase\":\"%s\",\"fit_stack_B\":%zu,\"sign_rng_B\":%zu,\"replay_sign_thread_ns\":%" PRIu64 ",\"replay_verify_thread_ns\":%" PRIu64 "}\n", f->alg->method_name, index, f->on_stack ? "stack" : "caller", f->alg->length_public_key, f->alg->length_secret_key, f->reference_len, f->buffer_bytes, page_bytes, lower, lower_phase ? phases[lower_phase] : "none_at_minimum", hi * page_bytes, f->sign_rng, sample->sign_ns, sample->verify_ns);
    fflush(stdout);
}
static void run_fixture(FILE *input, OQS_SIG *alg, int family, int index) {
    struct fixture f = {.alg = alg};
    f.buffer_bytes = alg->length_public_key + alg->length_secret_key + alg->length_signature;
    f.pk = malloc(alg->length_public_key); f.sk = malloc(alg->length_secret_key);
    f.reference = malloc(alg->length_signature); f.external = malloc(f.buffer_bytes);
    require(f.pk && f.sk && f.reference && f.external, "fixture allocation");
    for (size_t i = 0; i < sizeof(f.msg); ++i) f.msg[i] = (uint8_t)(i + 32 * index + 64 * family);
    memcpy(f.changed, f.msg, sizeof(f.msg)); f.changed[31] ^= 1;
    int slot = 4 * family + 2 * index;
    load_tape(input, slot);
    require(OQS_SIG_keypair(alg, f.pk, f.sk) == OQS_SUCCESS, "public fixture keypair");
    load_tape(input, slot + 1);
    require(OQS_SIG_sign(alg, f.reference, &f.reference_len, f.msg, sizeof(f.msg), f.sk) == OQS_SUCCESS, "normal-stack reference sign");
    f.sign_rng = cursor;
    require(f.reference_len > 0 && f.reference_len <= alg->length_signature && OQS_SIG_verify(alg, f.msg, sizeof(f.msg), f.reference, f.reference_len, f.pk) == OQS_SUCCESS, "normal-stack reference verify");
    for (f.on_stack = 0; f.on_stack <= 1; ++f.on_stack) boundary(&f, index);
    free(f.external); free(f.reference); free(f.sk); free(f.pk);
}
int main(int argc, char **argv) {
    require(argc == 2, "expected public tape file argument");
    FILE *input = fopen(argv[1], "rb"); require(input != NULL, "open public tapes");
    long page = sysconf(_SC_PAGESIZE); require(page > 0 && GUARD_BYTES % (size_t)page == 0, "page size"); page_bytes = (size_t)page;
    setvbuf(stdout, NULL, _IOLBF, 0);
    OQS_init(); OQS_randombytes_custom_algorithm(read_rng);
    sample = mmap(NULL, sizeof(*sample), PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    require(sample != MAP_FAILED, "shared timing record");
    const char *names[] = {resolve(0), resolve(1)};
    printf("{\"liboqs\":\"%s\",\"selected_slh\":\"%s\",\"selected_sqisign\":\"%s\"}\n", OQS_version(), names[0] ? names[0] : "unresolved", names[1] ? names[1] : "unresolved");
    for (int family = 0; family < 2; ++family) {
        if (!names[family]) continue;
        OQS_SIG *alg = OQS_SIG_new(names[family]); require(alg != NULL, "construct selected signer");
        for (int index = 0; index < 2; ++index) run_fixture(input, alg, family, index);
        OQS_SIG_free(alg);
    }
    fclose(input); munmap(sample, sizeof(*sample)); OQS_destroy();
    require(names[0] && names[1], "both exact signer families required for PASS");
    puts("{\"status\":\"PASS\",\"verified_boundaries\":8}"); return 0;
}
