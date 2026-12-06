#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <openssl/evp.h>
#include <errno.h>
#include <fenv.h>
#include <inttypes.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/utsname.h>
#include <time.h>

/* Linux host benchmark. All keys and coin tapes are public disposable fixtures.
 * The process is single-threaded. Never install this RNG in a wallet process. */
#pragma STDC FENV_ACCESS ON

enum { KEYS = 8, MESSAGES = 8, MODES = 4, CASES = MODES + 1, SAMPLES = KEYS * MESSAGES };
enum operation { GENERATE, SIGN, RETURN_ERROR };
static const int rounding[CASES] = { FE_TONEAREST, FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
static const char *mode_name[CASES] = { "plain_nearest", "scoped_nearest", "scoped_down", "scoped_up", "scoped_zero" };
static unsigned char tape[65536];
static size_t cursor;

static void require(int ok, const char *message) {
    if (!ok) { fprintf(stderr, "FAIL: %s\n", message); exit(EXIT_FAILURE); }
}

static void coins(unsigned char *dst, size_t n) {
    require(n <= sizeof(tape) - cursor, "public fixture coin tape exhausted");
    memcpy(dst, tape + cursor, n);
    cursor += n;
}

static void prepare_tape(unsigned shard, unsigned key, unsigned message, const char *purpose) {
    char label[128];
    int n = snprintf(label, sizeof(label), "sitoshi/falcon-fenv/v1/%u/%u/%u/%s", shard, key, message, purpose);
    require(n > 0 && (size_t)n < sizeof(label), "fixture label length");
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    require(ctx != NULL, "SHAKE context");
    require(EVP_DigestInit_ex(ctx, EVP_shake256(), NULL) == 1 &&
            EVP_DigestUpdate(ctx, label, (size_t)n) == 1 &&
            EVP_DigestFinalXOF(ctx, tape, sizeof(tape)) == 1, "fixture SHAKE256");
    EVP_MD_CTX_free(ctx);
    cursor = 0;
}

static int pin_core(void) {
    cpu_set_t allowed, chosen;
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "read CPU affinity");
    for (int cpu = 0; cpu < CPU_SETSIZE; ++cpu) {
        if (!CPU_ISSET(cpu, &allowed)) continue;
        CPU_ZERO(&chosen);
        CPU_SET(cpu, &chosen);
        require(sched_setaffinity(0, sizeof(chosen), &chosen) == 0 && sched_getcpu() == cpu, "pin CPU");
        return cpu;
    }
    require(0, "no allowed CPU");
    return -1;
}

static int64_t cpu_ns(void) {
    struct timespec ts;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts) == 0, "thread CPU clock");
    return (int64_t)ts.tv_sec * INT64_C(1000000000) + ts.tv_nsec;
}

struct fixture {
    unsigned char *pk, *sk, *signature;
    size_t sig_len;
};

static OQS_STATUS wallet_call(const OQS_SIG *alg, enum operation op, int scoped,
                              struct fixture *f, const unsigned char *msg, size_t len) {
    fenv_t saved;
    if (scoped) {
        require(feholdexcept(&saved) == 0, "save environment and mask exceptions");
        if (fesetround(FE_TONEAREST) != 0) {
            require(fesetenv(&saved) == 0, "restore after rounding setup failure");
            return OQS_ERROR;
        }
    }
    OQS_STATUS result = OQS_ERROR;
    switch (op) {
        case GENERATE: result = OQS_SIG_keypair(alg, f->pk, f->sk); break;
        case SIGN: result = OQS_SIG_sign(alg, f->signature, &f->sig_len, msg, len, f->sk); break;
        case RETURN_ERROR: break; /* exercise the ordinary unsuccessful return path */
    }
    if (scoped) require(fesetenv(&saved) == 0, "restore caller environment");
    return result;
}

static int64_t measured_call(const OQS_SIG *alg, enum operation op, int panel,
                             struct fixture *f, const unsigned char *msg, size_t len, int flag) {
    require(fesetenv(FE_DFL_ENV) == 0 && fesetround(rounding[panel]) == 0, "set incoming environment");
    if (panel && flag) require(feraiseexcept(FE_DIVBYZERO) == 0, "set caller sticky flag");
    int before = fetestexcept(FE_ALL_EXCEPT);
    require(fegetround() == rounding[panel], "read incoming rounding mode");
    if (panel && flag) require((before & FE_DIVBYZERO) != 0, "caller flag missing on entry");
    int64_t start = cpu_ns();
    OQS_STATUS result = wallet_call(alg, op, panel != 0, f, msg, len);
    int64_t elapsed = cpu_ns() - start;
    int after = fetestexcept(FE_ALL_EXCEPT);
    if (panel) require(fegetround() == rounding[panel] && after == before, "caller rounding or flags changed");
    require(fesetenv(FE_DFL_ENV) == 0 && fegetround() == FE_TONEAREST, "reset before verification");
    require(result == (op == RETURN_ERROR ? OQS_ERROR : OQS_SUCCESS), "unexpected operation result");
    return elapsed;
}

static int compare_i64(const void *a, const void *b) {
    int64_t x = *(const int64_t *)a, y = *(const int64_t *)b;
    return (x > y) - (x < y);
}

static int64_t median(int64_t *values) {
    qsort(values, SAMPLES, sizeof(*values), compare_i64);
    return (values[SAMPLES / 2 - 1] + values[SAMPLES / 2]) / 2;
}

int main(int argc, char **argv) {
    unsigned shard = 0;
    if (argc == 2) {
        char *end = NULL;
        errno = 0;
        unsigned long n = strtoul(argv[1], &end, 10);
        require(errno == 0 && end != argv[1] && *end == '\0' && n < 1000000, "invalid shard");
        shard = (unsigned)n;
    } else require(argc == 1, "usage: falcon_wallet_rounding_scope [shard]");
    int cpu = pin_core();
    struct utsname host;
    require(uname(&host) == 0, "read host architecture");
    OQS_init();
    OQS_SIG *alg = OQS_SIG_new("Falcon-padded-512");
    require(alg != NULL && alg->length_signature == 666, "liboqs Falcon-padded-512 unavailable or unexpected framing");
    OQS_randombytes_custom_algorithm(coins);
    struct fixture f[CASES] = {0};
    for (int p = 0; p < CASES; ++p) {
        f[p].pk = malloc(alg->length_public_key);
        f[p].sk = malloc(alg->length_secret_key);
        f[p].signature = malloc(alg->length_signature);
        require(f[p].pk && f[p].sk && f[p].signature, "allocate fixture");
    }
    int64_t durations[CASES][SAMPLES], deltas[MODES][SAMPLES];
    unsigned matched_keys = 0, matched_sigs = 0, rejected_changes = 0, error_returns = 0;
    EVP_MD_CTX *manifest = EVP_MD_CTX_new();
    require(manifest && EVP_DigestInit_ex(manifest, EVP_sha256(), NULL) == 1, "start reference manifest");
    for (unsigned k = 0; k < KEYS; ++k) {
        for (int j = 0; j < CASES; ++j) {
            int p = (j + k + shard) % CASES;
            prepare_tape(shard, k, 0, "key");
            measured_call(alg, GENERATE, p, &f[p], NULL, 0, k % 2);
            require(cursor > 0, "keygen bypassed fixture RNG");
        }
        for (int p = 1; p < CASES; ++p) {
            require(memcmp(f[p].pk, f[0].pk, alg->length_public_key) == 0, "public key differs from reference");
            ++matched_keys;
            measured_call(alg, RETURN_ERROR, p, &f[p], NULL, 0, k % 2);
            ++error_returns;
        }
        require(EVP_DigestUpdate(manifest, f[0].pk, alg->length_public_key) == 1, "hash reference key");
        for (unsigned m = 0; m < MESSAGES; ++m) {
            unsigned row = k * MESSAGES + m;
            unsigned char msg[32], changed[32];
            prepare_tape(shard, k, m, "message");
            memcpy(msg, tape, sizeof(msg));
            memcpy(changed, msg, sizeof(msg));
            changed[0] ^= 1;
            for (int j = 0; j < CASES; ++j) {
                int p = (j + row + shard) % CASES;
                prepare_tape(shard, k, m, "sign");
                f[p].sig_len = 0;
                durations[p][row] = measured_call(alg, SIGN, p, &f[p], msg, sizeof(msg), m % 2);
                require(cursor > 0 && f[p].sig_len == alg->length_signature, "signature randomness or framing");
                require(OQS_SIG_verify(alg, msg, sizeof(msg), f[p].signature, f[p].sig_len, f[0].pk) == OQS_SUCCESS, "ordinary verification");
                require(OQS_SIG_verify(alg, changed, sizeof(changed), f[p].signature, f[p].sig_len, f[0].pk) != OQS_SUCCESS, "changed message accepted");
                ++rejected_changes;
            }
            for (int p = 1; p < CASES; ++p) {
                require(memcmp(f[p].signature, f[0].signature, f[0].sig_len) == 0, "signature differs with matched coins");
                deltas[p - 1][row] = durations[p][row] - durations[0][row];
                ++matched_sigs;
            }
            require(EVP_DigestUpdate(manifest, f[0].signature, f[0].sig_len) == 1, "hash reference signature");
        }
    }
    unsigned char digest[EVP_MAX_MD_SIZE];
    unsigned int digest_len = 0;
    require(EVP_DigestFinal_ex(manifest, digest, &digest_len) == 1 && digest_len == 32, "finish reference manifest");
    EVP_MD_CTX_free(manifest);
    printf("{\"status\":\"PASS\",\"algorithm\":\"Falcon-padded-512\",\"liboqs\":\"%s\",\"arch\":\"%s\",\"cpu\":%d,\"shard\":%u,\"reference_sha256\":\"", OQS_version(), host.machine, cpu, shard);
    for (unsigned int i = 0; i < digest_len; ++i) printf("%02x", (unsigned)digest[i]);
    printf("\",\"matched_keys\":%u,\"matched_signatures\":%u,\"changed_messages_rejected\":%u,\"injected_error_returns\":%u,\"signing\":[", matched_keys, matched_sigs, rejected_changes, error_returns);
    for (int p = 0; p < CASES; ++p) {
        printf("%s{\"mode\":\"%s\",\"samples\":%d,\"median_cpu_ns\":%" PRId64, p ? "," : "", mode_name[p], SAMPLES, median(durations[p]));
        if (p) printf(",\"median_paired_delta_ns\":%" PRId64, median(deltas[p - 1]));
        printf("}");
    }
    puts("]}");
    for (int p = 0; p < CASES; ++p) {
        free(f[p].pk);
        OQS_MEM_secure_free(f[p].sk, alg->length_secret_key);
        free(f[p].signature);
    }
    OQS_SIG_free(alg);
    OQS_destroy();
    return 0;
}
