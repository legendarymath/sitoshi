/* Host wallet regression for Falcon-padded-512. All keygen seeds are public.
 * The deterministic RNG hook is process-global and confined to this single-threaded test. */
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <fenv.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/utsname.h>
#include <time.h>
#include <openssl/sha.h>
#include <oqs/oqs.h>

#pragma STDC FENV_ACCESS ON

enum { PK = 897, SK = 1281, SIG = 666, CASES = 4 };
enum result { OK, ENV_ERROR, WALLET_OQS_ERROR, KEY_MISMATCH, CHECK_FAILED };
static const uint8_t payment[] = "Sitoshi/Falcon/recovery/fixture/payment-A";
static const uint8_t changed[] = "Sitoshi/Falcon/recovery/fixture/payment-B";
static const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
static const char *mode_names[] = {"nearest", "downward", "upward", "toward_zero"};
static unsigned case_seed;
static const char *case_mode = "setup";
#define REQUIRE(x) do { if (!(x)) { fprintf(stderr, "FAIL seed=%u mode=%s line=%d check=%s\n", case_seed, case_mode, __LINE__, #x); exit(1); } } while (0)

static enum result begin_nearest(fenv_t *caller) {
    if (feholdexcept(caller) != 0) return ENV_ERROR;
    if (fesetround(FE_TONEAREST) == 0 && fegetround() == FE_TONEAREST) return OK;
    (void)fesetenv(caller);
    return ENV_ERROR;
}

/* Publish only after the entire operation, including environment restoration, succeeds. */
static enum result recover_key(const OQS_SIG *alg, const uint8_t expected[PK], uint8_t recovered[SK]) {
    uint8_t pk[PK], candidate[SK];
    fenv_t caller;
    enum result r = begin_nearest(&caller);
    if (r != OK) return r;
    if (OQS_SIG_keypair(alg, pk, candidate) != OQS_SUCCESS) r = WALLET_OQS_ERROR;
    else if (memcmp(pk, expected, PK) != 0) r = KEY_MISMATCH;
    if (fesetenv(&caller) != 0) r = ENV_ERROR;
    if (r == OK) memcpy(recovered, candidate, SK);
    OQS_MEM_cleanse(candidate, sizeof(candidate));
    return r;
}

static enum result authorize(const OQS_SIG *alg, const uint8_t sk[SK], const uint8_t funded[PK],
                             const uint8_t *msg, size_t msg_len, uint8_t out[SIG], size_t *out_len) {
    uint8_t candidate[SIG];
    size_t n = 0;
    fenv_t caller;
    *out_len = 0;
    enum result r = begin_nearest(&caller);
    if (r != OK) return r;
    if (OQS_SIG_sign(alg, candidate, &n, msg, msg_len, sk) != OQS_SUCCESS) r = WALLET_OQS_ERROR;
    else if (n != SIG || OQS_SIG_verify(alg, msg, msg_len, candidate, n, funded) != OQS_SUCCESS) r = CHECK_FAILED;
    if (fesetenv(&caller) != 0) r = ENV_ERROR;
    if (r == OK) { memcpy(out, candidate, n); *out_len = n; }
    OQS_MEM_cleanse(candidate, sizeof(candidate));
    return r;
}

/* Fixture entropy stream: SHA256("SITFAL01" || uint32_be(seed) || uint32_be(counter)). */
static uint32_t rng_seed, rng_counter;
static uint8_t rng_block[SHA256_DIGEST_LENGTH];
static size_t rng_pos;
static void put32(uint8_t *dst, uint32_t value) {
    for (unsigned i = 0; i < 4; ++i) dst[i] = (uint8_t)(value >> (24 - 8 * i));
}
static void fixture_bytes(uint8_t *out, size_t left) {
    while (left) {
        if (rng_pos == sizeof(rng_block)) {
            uint8_t input[16] = {'S','I','T','F','A','L','0','1'};
            put32(input + 8, rng_seed);
            put32(input + 12, rng_counter++);
            REQUIRE(SHA256(input, sizeof(input), rng_block) != NULL);
            rng_pos = 0;
        }
        size_t n = sizeof(rng_block) - rng_pos;
        if (n > left) n = left;
        memcpy(out, rng_block + rng_pos, n);
        out += n; left -= n; rng_pos += n;
    }
}
static void select_fixture(uint32_t seed) {
    rng_seed = seed; rng_counter = 0; rng_pos = sizeof(rng_block);
    OQS_randombytes_custom_algorithm(fixture_bytes);
}

static int prepare_caller(int mode, unsigned pattern) {
    REQUIRE(fesetround(mode) == 0);
    REQUIRE(feclearexcept(FE_ALL_EXCEPT) == 0);
    if (pattern & 1) REQUIRE(feraiseexcept(FE_INEXACT) == 0);
    int flags = fetestexcept(FE_ALL_EXCEPT);
    REQUIRE(flags == ((pattern & 1) ? FE_INEXACT : 0));
    return flags;
}
static void check_caller(int mode, int flags) {
    REQUIRE(fegetround() == mode);
    REQUIRE(fetestexcept(FE_ALL_EXCEPT) == flags);
}
static uint64_t cpu_ns(void) {
    struct timespec t;
    REQUIRE(clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t) == 0);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
static void stock_check(const OQS_SIG *verifier, const uint8_t pk[PK], const uint8_t sig[SIG], size_t n) {
    REQUIRE(fesetround(FE_TONEAREST) == 0);
    REQUIRE(n == SIG);
    REQUIRE(OQS_SIG_verify(verifier, payment, sizeof(payment)-1, sig, n, pk) == OQS_SUCCESS);
    REQUIRE(OQS_SIG_verify(verifier, changed, sizeof(changed)-1, sig, n, pk) != OQS_SUCCESS);
}
struct fixture { uint32_t seed; uint8_t pk[PK], sk[SK], digest[32]; };
struct timings { uint64_t recover, from_seed, from_archive; };

static struct timings exercise(const OQS_SIG *alg, const OQS_SIG *verifier, const struct fixture *f,
                               const uint8_t wrong_pk[PK], unsigned m, unsigned index) {
    uint8_t recovered[SK], sig[SIG], untouched[SIG], untouched_key[SK];
    size_t n;
    struct timings t;
    const int mode = modes[m];
    unsigned pattern = index + m;
    case_seed = f->seed; case_mode = mode_names[m];
    REQUIRE(memcmp(f->pk, wrong_pk, PK) != 0);
    select_fixture(f->seed);
    int flags = prepare_caller(mode, pattern);
    uint64_t start = cpu_ns();
    REQUIRE(recover_key(alg, f->pk, recovered) == OK);
    t.recover = cpu_ns() - start;
    check_caller(mode, flags);
    REQUIRE(OQS_randombytes_switch_algorithm("system") == OQS_SUCCESS);
    for (unsigned path = 0; path < 2; ++path) {
        flags = prepare_caller(mode, pattern + path);
        start = cpu_ns();
        REQUIRE(authorize(alg, path ? f->sk : recovered, f->pk, payment, sizeof(payment)-1, sig, &n) == OK);
        uint64_t elapsed = cpu_ns() - start;
        check_caller(mode, flags);
        if (path) t.from_archive = elapsed; else t.from_seed = elapsed;
        stock_check(verifier, f->pk, sig, n);
    }
    memset(untouched, 0xa5, sizeof(untouched));
    memcpy(sig, untouched, sizeof(sig)); n = SIG;
    flags = prepare_caller(mode, pattern);
    REQUIRE(authorize(alg, f->sk, wrong_pk, payment, sizeof(payment)-1, sig, &n) == CHECK_FAILED);
    check_caller(mode, flags);
    REQUIRE(n == 0 && memcmp(sig, untouched, SIG) == 0);
    select_fixture(f->seed);
    memset(untouched_key, 0xa5, sizeof(untouched_key));
    OQS_MEM_cleanse(recovered, sizeof(recovered));
    memcpy(recovered, untouched_key, SK);
    flags = prepare_caller(mode, pattern + 1);
    REQUIRE(recover_key(alg, wrong_pk, recovered) == KEY_MISMATCH);
    check_caller(mode, flags);
    REQUIRE(memcmp(recovered, untouched_key, SK) == 0);
    REQUIRE(OQS_randombytes_switch_algorithm("system") == OQS_SUCCESS);
    return t;
}

int main(int argc, char **argv) {
    unsigned long shard = 0;
    if (argc > 2) return 2;
    if (argc == 2) {
        char *end;
        errno = 0; shard = strtoul(argv[1], &end, 10);
        if (errno || end == argv[1] || *end || shard > 127) return 2;
    }
    fenv_t initial;
    REQUIRE(feholdexcept(&initial) == 0);
    REQUIRE(fesetround(FE_TONEAREST) == 0);
    OQS_init();
    OQS_SIG *alg = OQS_SIG_new("Falcon-padded-512"), *verifier = OQS_SIG_new("Falcon-padded-512");
    REQUIRE(alg && verifier && alg->length_public_key == PK && alg->length_secret_key == SK && alg->length_signature == SIG);
    struct fixture f[CASES];
    struct timings rows[CASES][CASES];
    for (unsigned i = 0; i < CASES; ++i) {
        f[i].seed = i ? (uint32_t)(3 * shard + i) : 0;
        case_seed = f[i].seed;
        select_fixture(f[i].seed);
        REQUIRE(fesetround(FE_TONEAREST) == 0);
        REQUIRE(OQS_SIG_keypair(alg, f[i].pk, f[i].sk) == OQS_SUCCESS);
        REQUIRE(SHA256(f[i].pk, PK, f[i].digest) != NULL);
    }
    for (unsigned i = 0; i < CASES; ++i)
        for (unsigned m = 0; m < CASES; ++m)
            rows[i][m] = exercise(alg, verifier, &f[i], f[(i+1) % CASES].pk, m, i);
    for (unsigned i = 0; i < CASES; ++i) OQS_MEM_cleanse(f[i].sk, SK);
    struct utsname host;
    REQUIRE(uname(&host) == 0);
    OQS_SIG_free(alg); OQS_SIG_free(verifier);
    const char *version = OQS_version();
    OQS_destroy();
    REQUIRE(fesetenv(&initial) == 0);
    printf("{\"status\":\"PASS\",\"shard\":%lu,\"arch\":\"%s\",\"liboqs\":\"%s\",\"rows\":[", shard, host.machine, version);
    for (unsigned i = 0; i < CASES; ++i) {
        for (unsigned m = 0; m < CASES; ++m) {
            struct timings t = rows[i][m];
            printf("%s{\"seed\":%u,\"caller_mode\":\"%s\",\"funding_pk_sha256\":\"", (i || m) ? "," : "", f[i].seed, mode_names[m]);
            for (unsigned j = 0; j < 32; ++j) printf("%02x", (unsigned)f[i].digest[j]);
            printf("\",\"recover_cpu_ns\":%" PRIu64 ",\"regenerated_sign_check_cpu_ns\":%" PRIu64 ",\"archived_sign_check_cpu_ns\":%" PRIu64 "}", t.recover, t.from_seed, t.from_archive);
        }
    }
    puts("],\"scope\":\"Host liboqs regression. Funding fingerprints permit build comparisons. CPU samples include wallet checks. Both verifiers use the same library. Device RAM, leakage and cross-firmware spends remain open.\"}");
    return 0;
}
