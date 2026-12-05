/* Linux/liboqs wallet approval benchmark. The cap includes the caller's live
 * buffers and the nested signing and self-verification calls. Each trial runs
 * in a child. Only a fault inside the reserved guard counts as a cap result.
 * The byte watermark records changed memory. Untouched stack reservations can
 * extend beyond it. External allocations, TLS and process memory are excluded. */
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <errno.h>
#include <inttypes.h>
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
#include <ucontext.h>
#include <unistd.h>

enum { DIGEST = 32, CALIBRATION = 12288, GUARD_EXIT = 81 };
static const size_t guard_size = 2u * 1024u * 1024u;
static OQS_SIG *scheme;
static uint8_t *fixture_pk, *fixture_sk, *released;
static uint8_t fixture_msg[DIGEST];
static size_t released_len;
static uint64_t sign_ns, check_ns;
static unsigned checksum_sink;
static uintptr_t mapping_lo, usable_lo, usable_hi, mapping_hi;
static ucontext_t harness, worker;

static uint64_t cpu_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) _exit(10);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static void fault(int sig, siginfo_t *info, void *ignored) {
    (void)ignored;
    uintptr_t addr = (uintptr_t)info->si_addr;
    if (sig == SIGSEGV && info->si_code == SEGV_ACCERR &&
        ((addr >= mapping_lo && addr < usable_lo) ||
         (addr >= usable_hi && addr < mapping_hi))) _exit(GUARD_EXIT);
    _exit(100 + sig);
}

static void calibrate(void) {
    volatile uint8_t probe[CALIBRATION];
    for (size_t i = 0; i < sizeof(probe); ++i) probe[i] = 0x39;
    checksum_sink = probe[0] + probe[sizeof(probe) - 1];
}

static void approve(void) {
    uint8_t pk[scheme->length_public_key], sk[scheme->length_secret_key];
    uint8_t msg[DIGEST], signature[scheme->length_signature];
    size_t length = 0;
    memcpy(pk, fixture_pk, sizeof(pk));
    memcpy(sk, fixture_sk, sizeof(sk));
    memcpy(msg, fixture_msg, sizeof(msg));
    memset(signature, 0, sizeof(signature));
    uint64_t start = cpu_ns();
    OQS_STATUS signed_ok = OQS_SIG_sign(scheme, signature, &length, msg, sizeof(msg), sk);
    uint64_t signed_at = cpu_ns();
    if (signed_ok != OQS_SUCCESS || length != sizeof(signature)) _exit(11);
    OQS_STATUS checked = OQS_SIG_verify(scheme, msg, sizeof(msg), signature, length, pk);
    uint64_t checked_at = cpu_ns();
    if (checked != OQS_SUCCESS) _exit(12);
    sign_ns = signed_at - start;
    check_ns = checked_at - signed_at;
    OQS_MEM_cleanse(sk, sizeof(sk));
    memcpy(released, signature, length);
    released_len = length;
}

static size_t measure(uint8_t *base, size_t cap, uint8_t fill, void (*entry)(void)) {
    memset(base, fill, cap);
    if (getcontext(&worker)) _exit(13);
    worker.uc_stack.ss_sp = base;
    worker.uc_stack.ss_size = cap;
    worker.uc_stack.ss_flags = 0;
    worker.uc_link = &harness;
    makecontext(&worker, entry, 0);
    if (swapcontext(&harness, &worker)) _exit(14);
    size_t untouched = 0;
    while (untouched < cap && base[untouched] == fill) ++untouched;
    return cap - untouched;
}

static void child(size_t cap, unsigned fill, unsigned wallet, unsigned shard) {
    size_t total = cap + 2 * guard_size;
    uint8_t *region = mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (region == MAP_FAILED) _exit(15);
    uint8_t *base = region + guard_size;
    if (mprotect(base, cap, PROT_READ | PROT_WRITE)) _exit(16);
    mapping_lo = (uintptr_t)region;
    usable_lo = (uintptr_t)base;
    usable_hi = usable_lo + cap;
    mapping_hi = mapping_lo + total;
    stack_t alternate = {0};
    alternate.ss_size = (size_t)SIGSTKSZ + 65536u;
    alternate.ss_sp = malloc(alternate.ss_size);
    if (!alternate.ss_sp || sigaltstack(&alternate, NULL)) _exit(17);
    struct sigaction handler = {0};
    handler.sa_sigaction = fault;
    handler.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigemptyset(&handler.sa_mask);
    if (sigaction(SIGSEGV, &handler, NULL)) _exit(18);
    size_t calibration = measure(base, cap, (uint8_t)fill, calibrate);
    if (calibration < CALIBRATION || checksum_sink != 114) _exit(19);
    size_t changed = measure(base, cap, (uint8_t)fill, approve);
    if (!changed || !released_len || !sign_ns || !check_ns) _exit(20);
    /* Recheck the released bytes on the ordinary harness stack. A wrong-digest
     * rejection here does not contribute to the wallet stack watermark. */
    if (OQS_SIG_verify(scheme, fixture_msg, DIGEST, released, released_len, fixture_pk) != OQS_SUCCESS) _exit(21);
    uint8_t other[DIGEST];
    memcpy(other, fixture_msg, sizeof(other));
    other[0] ^= 1;
    if (OQS_SIG_verify(scheme, other, DIGEST, released, released_len, fixture_pk) == OQS_SUCCESS) _exit(22);
    printf("{\"result\":\"VERIFIED\",\"algorithm\":\"%s\",\"shard\":%u,\"key\":%u,\"cap_bytes\":%zu,\"fill\":%u,\"calibration_changed_depth\":%zu,\"approval_changed_depth\":%zu,\"caller_buffer_bytes\":%zu,\"signature_bytes\":%zu,\"sign_thread_ns\":%" PRIu64 ",\"self_verify_thread_ns\":%" PRIu64 "}\n", scheme->method_name, shard, wallet, cap, fill, calibration, changed, scheme->length_public_key + scheme->length_secret_key + DIGEST + scheme->length_signature, released_len, sign_ns, check_ns);
    if (fflush(stdout)) _exit(23);
    _exit(0);
}

static int run_trial(size_t cap, unsigned fill, unsigned wallet, unsigned shard) {
    if (fflush(NULL)) return -1;
    pid_t pid = fork();
    if (pid < 0) return -1;
    if (pid == 0) child(cap, fill, wallet, shard);
    int status;
    pid_t result;
    do { result = waitpid(pid, &status, 0); } while (result < 0 && errno == EINTR);
    if (result != pid || !WIFEXITED(status)) return -1;
    int code = WEXITSTATUS(status);
    if (code == GUARD_EXIT) {
        printf("{\"result\":\"STACK_GUARD\",\"algorithm\":\"%s\",\"shard\":%u,\"key\":%u,\"cap_bytes\":%zu,\"fill\":%u}\n", scheme->method_name, shard, wallet, cap, fill);
        return 1;
    }
    if (code) fprintf(stderr, "%s key %u cap %zu fill %u: child exit %d\n", scheme->method_name, wallet, cap, fill, code);
    return code ? -1 : 0;
}

static int pin_one(void) {
    cpu_set_t allowed, chosen;
    if (sched_getaffinity(0, sizeof(allowed), &allowed)) return -1;
    for (int core = 0; core < CPU_SETSIZE; ++core) {
        if (!CPU_ISSET(core, &allowed)) continue;
        CPU_ZERO(&chosen);
        CPU_SET(core, &chosen);
        return sched_setaffinity(0, sizeof(chosen), &chosen) ? -1 : core;
    }
    return -1;
}

int main(int argc, char **argv) {
    unsigned shard = 0;
    if (argc > 2) return 2;
    if (argc == 2) {
        char *end;
        errno = 0;
        unsigned long value = strtoul(argv[1], &end, 10);
        if (errno || end == argv[1] || *end || value >= 100) return 2;
        shard = (unsigned)value;
    }
    long page = sysconf(_SC_PAGESIZE);
    int core = pin_one();
    struct utsname host;
    if (page <= 0 || 65536u % (size_t)page || core < 0 || uname(&host)) return 3;
    OQS_init();
    printf("{\"arch\":\"%s\",\"liboqs\":\"%s\",\"core\":%d,\"page_bytes\":%ld,\"shard\":%u}\n", host.machine, OQS_version(), core, page, shard);
    const char *names[][3] = {{"ML-DSA-44", NULL, NULL}, {"Falcon-padded-512", NULL, NULL}, {"SLH_DSA_PURE_SHA2_128S", "SLH-DSA-SHA2-128s", NULL}};
    const size_t expected_pk[] = {1312, 897, 32}, expected_sig[] = {2420, 666, 7856};
    unsigned verified = 0, guards = 0;
    for (unsigned a = 0; a < 3; ++a) {
        scheme = NULL;
        for (unsigned j = 0; names[a][j] && !scheme; ++j) scheme = OQS_SIG_new(names[a][j]);
        if (!scheme || scheme->length_public_key != expected_pk[a] || scheme->length_signature != expected_sig[a]) {
            fprintf(stderr, "Missing or unexpected liboqs profile: %s\n", names[a][0]);
            return 4;
        }
        fixture_pk = malloc(scheme->length_public_key);
        fixture_sk = malloc(scheme->length_secret_key);
        released = malloc(scheme->length_signature);
        if (!fixture_pk || !fixture_sk || !released) return 5;
        for (unsigned wallet = 0; wallet < 2; ++wallet) {
            if (OQS_SIG_keypair(scheme, fixture_pk, fixture_sk) != OQS_SUCCESS) return 6;
            memset(fixture_msg, 0, sizeof(fixture_msg));
            memcpy(fixture_msg, "Sitoshi approval stack", 22);
            fixture_msg[29] = (uint8_t)shard;
            fixture_msg[30] = (uint8_t)a;
            fixture_msg[31] = (uint8_t)wallet;
            for (unsigned pass = 0; pass < 2; ++pass) {
                unsigned fill = pass ? 0x5a : 0xa5;
                for (unsigned slot = 0; slot < 2; ++slot) {
                    size_t cap = ((slot ^ pass ^ wallet) ? 256u : 64u) * 1024u;
                    int result = run_trial(cap, fill, wallet, shard);
                    if (result < 0 || (result == 1 && cap != 65536u)) return 7;
                    verified += result == 0;
                    guards += result == 1;
                }
            }
        }
        OQS_MEM_cleanse(fixture_sk, scheme->length_secret_key);
        free(fixture_sk); free(fixture_pk); free(released);
        OQS_SIG_free(scheme);
    }
    OQS_destroy();
    if (verified + guards != 24 || verified < 12) return 8;
    printf("{\"status\":\"PASS\",\"verified\":%u,\"guarded_out_at_64k\":%u,\"scope\":\"PASS covers the harness and all 256 KiB references. Read individual 64 KiB outcomes. Stack watermark includes context entry and caller buffers. Heap, TLS, physical-device RAM and leakage unmeasured.\"}\n", verified, guards);
    return 0;
}
