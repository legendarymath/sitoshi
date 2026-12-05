#define _GNU_SOURCE
#include <fenv.h>
#include <oqs/oqs.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/utsname.h>
#include <time.h>

/* GNU/Linux host fixture. Only the signing thread owns its pending response. */
enum { THREADS = 2, CASES = 16, SIG_BYTES = 666, DIGEST_BYTES = 32 };
enum outcome { RELEASED, ENROLLMENT_REJECTED, PROVIDER_ERROR, ENV_ERROR };
static const int rounds[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
static const char *const names[] = {"nearest", "down", "up", "toward_zero"};
static pthread_barrier_t start_case;

struct record {
    unsigned char digest[DIGEST_BYTES];
    unsigned char signature[SIG_BYTES];
    size_t length;
    uint64_t release_ns;
    int configuration;
};

struct wallet {
    OQS_SIG *provider;
    unsigned char *pk, *sk;
    const unsigned char *other_pk;
    int index;
    struct record records[CASES];
};

static void require(int ok, const char *message) {
    if (!ok) {
        fprintf(stderr, "Falcon verified release failed: %s\n", message);
        exit(EXIT_FAILURE);
    }
}

static uint64_t now_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_MONOTONIC, &t) == 0, "monotonic clock");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static int provider_environment(void) {
    return fesetenv(FE_DFL_ENV) == 0 && fegetround() == FE_TONEAREST &&
           fegetexcept() == 0 && fetestexcept(FE_ALL_EXCEPT) == 0;
}

/* The caller supplies a private destination of SIG_BYTES. A zero published
 * length means no response. Restore before publishing even the first byte. */
static enum outcome verified_release(const struct wallet *wallet,
                                     const unsigned char *enrolled_pk,
                                     const unsigned char digest[DIGEST_BYTES],
                                     unsigned char destination[SIG_BYTES],
                                     size_t *published) {
    unsigned char pending[SIG_BYTES];
    size_t length = 0;
    fenv_t caller;
    enum outcome result = ENV_ERROR;
    *published = 0;
    if (feholdexcept(&caller) != 0) return ENV_ERROR;
    if (!provider_environment()) goto restore;
    if (OQS_SIG_sign(wallet->provider, pending, &length, digest, DIGEST_BYTES,
                     wallet->sk) != OQS_SUCCESS || length != sizeof(pending)) {
        result = PROVIDER_ERROR;
        goto restore;
    }
    /* Give verification its own clean environment after the signer returns. */
    if (!provider_environment()) goto restore;
    result = OQS_SIG_verify(wallet->provider, digest, DIGEST_BYTES, pending,
                            length, enrolled_pk) == OQS_SUCCESS
             ? RELEASED : ENROLLMENT_REJECTED;
restore:
    if (fesetenv(&caller) != 0) result = ENV_ERROR;
    if (result == RELEASED) {
        memcpy(destination, pending, length);
        *published = length;
    }
    OQS_MEM_cleanse(pending, sizeof(pending));
    return result;
}

static void check_caller(int round, int flags, int traps) {
    require(fegetround() == round, "caller rounding changed");
    require(fetestexcept(FE_ALL_EXCEPT) == flags, "caller accrued flags changed");
    require(fegetexcept() == traps, "caller trap mask changed");
}

static void *exercise(void *arg) {
    struct wallet *wallet = arg;
    fenv_t original;
    require(fegetenv(&original) == 0, "read initial thread environment");
    for (int i = 0; i < CASES; ++i) {
        struct record *row = &wallet->records[i];
        int configuration = wallet->index ? CASES - 1 - i : i;
        int round = rounds[configuration % 4];
        int flags = (configuration & 4) ? FE_INEXACT : 0;
        int traps = (configuration & 8) ? FE_DIVBYZERO : 0;
        row->configuration = configuration;
        row->digest[0] = (unsigned char)wallet->index;
        row->digest[1] = (unsigned char)i;
        require(provider_environment(), "reset fixture environment");
        require(fesetround(round) == 0, "set caller rounding");
        if (flags) require(feraiseexcept(flags) == 0, "seed accrued flag");
        if (traps) require(feenableexcept(traps) >= 0, "enable caller trap");
        int barrier = pthread_barrier_wait(&start_case);
        require(barrier == 0 || barrier == PTHREAD_BARRIER_SERIAL_THREAD, "case barrier");
        check_caller(round, flags, traps);

        uint64_t start = now_ns();
        enum outcome ok = verified_release(wallet, wallet->pk, row->digest,
                                           row->signature, &row->length);
        row->release_ns = now_ns() - start;
        check_caller(round, flags, traps);
        require(ok == RELEASED && row->length == SIG_BYTES, "enrolled release");

        unsigned char held[SIG_BYTES], sentinel[SIG_BYTES];
        memset(sentinel, 0xa5, sizeof(sentinel));
        memcpy(held, sentinel, sizeof(held));
        size_t published = SIG_BYTES;
        enum outcome denied = verified_release(wallet, wallet->other_pk,
                                               row->digest, held, &published);
        check_caller(round, flags, traps);
        require(denied == ENROLLMENT_REJECTED && published == 0,
                "wrong enrollment must reach verification and withhold publication");
        require(memcmp(held, sentinel, sizeof(held)) == 0, "rejected response copied bytes");
    }
    require(fesetenv(&original) == 0, "restore initial thread environment");
    return NULL;
}

int main(void) {
    struct wallet wallets[THREADS] = {0};
    pthread_t threads[THREADS];
    struct utsname host;
    require(uname(&host) == 0, "host identity");
    OQS_init();
    for (int t = 0; t < THREADS; ++t) {
        struct wallet *wallet = &wallets[t];
        wallet->index = t;
        wallet->provider = OQS_SIG_new("Falcon-padded-512");
        require(wallet->provider != NULL, "Falcon-padded-512 unavailable");
        require(wallet->provider->length_signature == SIG_BYTES, "provider signature capacity");
        wallet->pk = malloc(wallet->provider->length_public_key);
        wallet->sk = malloc(wallet->provider->length_secret_key);
        require(wallet->pk && wallet->sk, "key allocation");
        require(provider_environment(), "key generation environment");
        require(OQS_SIG_keypair(wallet->provider, wallet->pk, wallet->sk) == OQS_SUCCESS,
                "key generation");
    }
    require(memcmp(wallets[0].pk, wallets[1].pk, wallets[0].provider->length_public_key) != 0,
            "enrollment keys must differ");
    require(pthread_barrier_init(&start_case, NULL, THREADS) == 0, "initialize barrier");
    for (int t = 0; t < THREADS; ++t) {
        wallets[t].other_pk = wallets[1-t].pk;
        require(pthread_create(&threads[t], NULL, exercise, &wallets[t]) == 0, "start worker");
    }
    for (int t = 0; t < THREADS; ++t) require(pthread_join(threads[t], NULL) == 0, "join worker");
    require(pthread_barrier_destroy(&start_case) == 0, "destroy barrier");

    /* Consumer replay on the main thread uses the same library and fresh fenv. */
    unsigned int replayed = 0;
    for (int t = 0; t < THREADS; ++t) {
        for (int i = 0; i < CASES; ++i) {
            const struct record *row = &wallets[t].records[i];
            require(provider_environment(), "consumer environment");
            require(OQS_SIG_verify(wallets[t].provider, row->digest, DIGEST_BYTES,
                                   row->signature, row->length, wallets[t].pk) == OQS_SUCCESS,
                    "consumer rejected released bytes");
            ++replayed;
        }
    }
    printf("{\"schema\":\"sitoshi/falcon-verified-release-fenv/1\",\"result\":\"PASS\","
           "\"machine\":\"%s\",\"liboqs\":\"%s\",\"consumer_verified\":%u,\"rows\":[",
           host.machine, OQS_version(), replayed);
    for (int t = 0; t < THREADS; ++t) {
        for (int i = 0; i < CASES; ++i) {
            const struct record *row = &wallets[t].records[i];
            int c = row->configuration;
            printf("%s{\"worker\":%d,\"caller_round\":\"%s\",\"inexact_accrued\":%s,"
                   "\"divbyzero_trap_enabled\":%s,\"released_B\":%zu,"
                   "\"wrong_enrollment_published_B\":0,\"release_ns\":%llu}",
                   t || i ? "," : "", t, names[c % 4], (c & 4) ? "true" : "false",
                   (c & 8) ? "true" : "false", row->length, (unsigned long long)row->release_ns);
        }
        OQS_MEM_secure_free(wallets[t].sk, wallets[t].provider->length_secret_key);
        free(wallets[t].pk);
        OQS_SIG_free(wallets[t].provider);
    }
    puts("],\"scope\":\"GNU/Linux host threads and one liboqs provider. Each time covers guarded signing, verification, restoration, copy and scratch cleanup under concurrent scheduling. Checks cover C rounding, accrued exception flags and the GNU trap mask. Physical RAM, power leakage, device firmware and FN-DSA conformance remain unmeasured.\"}");
    OQS_destroy();
    return 0;
}
