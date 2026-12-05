/* Same-build signer restoration experiment. All keys and entropy in this
 * executable are public test fixtures. Run only as a standalone process.
 * The fixture RNG is process-global and deliberately single-threaded. */
#define _POSIX_C_SOURCE 200809L
#include <fenv.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/utsname.h>
#include <time.h>
#include <oqs/oqs.h>
#include <openssl/evp.h>

#pragma STDC FENV_ACCESS ON

enum { SEEDS = 8, MODES = 4, CASES = SEEDS * MODES };
static const int modes[MODES] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
static unsigned char entropy[65536];
static size_t cursor;
static const char *where_alg = "setup";
static int where_seed = -1, where_mode = -1;

static void require(int ok, const char *what) {
    if (!ok) {
        fprintf(stderr, "%s seed=%d mode_index=%d: %s\n", where_alg, where_seed, where_mode, what);
        exit(EXIT_FAILURE);
    }
}

static void fixture_rng(uint8_t *dst, size_t n) {
    require(n <= sizeof entropy - cursor, "fixture entropy exhausted");
    memcpy(dst, entropy + cursor, n);
    cursor += n;
}

/* Distinct tapes for keygen and signing. Rewinding reproduces the same
 * byte stream even when the library reads it in different chunk sizes. */
static void make_tape(const char *alg, int seed, const char *purpose) {
    char label[128];
    int n = snprintf(label, sizeof label, "Sitoshi/signer-fenv/v1/%s/%d/%s", alg, seed, purpose);
    require(n > 0 && (size_t)n < sizeof label, "fixture label");
    EVP_MD_CTX *md = EVP_MD_CTX_new();
    require(md != NULL && EVP_DigestInit_ex(md, EVP_shake256(), NULL) == 1 &&
            EVP_DigestUpdate(md, label, (size_t)n) == 1 &&
            EVP_DigestFinalXOF(md, entropy, sizeof entropy) == 1, "fixture SHAKE256");
    EVP_MD_CTX_free(md);
    cursor = 0;
}

static uint64_t thread_ns(void) {
    struct timespec now;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &now) == 0, "thread clock");
    return (uint64_t)now.tv_sec * UINT64_C(1000000000) + (uint64_t)now.tv_nsec;
}

typedef struct {
    OQS_SIG *scheme;
    uint8_t *pk, *sk, *sig;
    size_t siglen;
    uint8_t msg[32];
} Payment;

typedef int (*operation)(Payment *);
static int keygen(Payment *p) {
    return OQS_SIG_keypair(p->scheme, p->pk, p->sk);
}
static int sign_payment(Payment *p) {
    return OQS_SIG_sign(p->scheme, p->sig, &p->siglen, p->msg, sizeof p->msg, p->sk);
}

/* A caller may use an operation's outputs only on success. A failure to
 * restore the thread environment is fatal even if the operation succeeded. */
static int scoped(operation op, Payment *p) {
    fenv_t saved;
    if (fegetenv(&saved) != 0) return -2;
    int rc = -2;
    if (fesetenv(FE_DFL_ENV) == 0 && fegetround() == FE_TONEAREST &&
        fetestexcept(FE_ALL_EXCEPT) == 0) rc = op(p);
    require(fesetenv(&saved) == 0, "could not restore caller environment");
    return rc;
}

static int forced_error(Payment *unused) {
    (void)unused;
    require(fegetround() == FE_TONEAREST && fetestexcept(FE_ALL_EXCEPT) == 0,
            "error callback did not enter clean environment");
    require(fesetround(FE_UPWARD) == 0 && feraiseexcept(FE_INVALID) == 0,
            "error callback could not change environment");
    return -17;
}

static uint64_t exercise(operation op, Payment *p, int mode, int flag, int expected) {
    require(fesetenv(FE_DFL_ENV) == 0 && fesetround(mode) == 0, "caller rounding setup");
    if (flag) require(feraiseexcept(flag) == 0, "caller sticky flag setup");
    int before = fetestexcept(FE_ALL_EXCEPT);
    require((before & flag) == flag && fegetround() == mode, "caller precondition");
    uint64_t begin = thread_ns();
    int rc = scoped(op, p);
    int after_mode = fegetround();
    int after_flags = fetestexcept(FE_ALL_EXCEPT);
    uint64_t elapsed = thread_ns() - begin;
    require(rc == expected, "unexpected scoped return code");
    require(after_mode == mode && before == after_flags, "caller environment changed");
    require(fesetenv(FE_DFL_ENV) == 0, "reset for independent verifier");
    return elapsed;
}

static Payment allocate_payment(OQS_SIG *scheme) {
    Payment p = {.scheme = scheme};
    p.pk = calloc(1, scheme->length_public_key);
    p.sk = calloc(1, scheme->length_secret_key);
    p.sig = calloc(1, scheme->length_signature);
    require(p.pk && p.sk && p.sig, "fixture allocation");
    return p;
}

static void release_payment(Payment *p) {
    OQS_MEM_secure_free(p->sk, p->scheme->length_secret_key);
    free(p->pk);
    free(p->sig);
}

typedef struct {
    uint64_t key_ns[CASES], sign_ns[CASES];
    size_t pk_bytes, sig_min, sig_max;
} Result;

static void run_scheme(const char *name, Result *out) {
    where_alg = name;
    OQS_SIG *scheme = OQS_SIG_new(name);
    require(scheme != NULL, "algorithm unavailable");
    out->pk_bytes = scheme->length_public_key;
    out->sig_min = SIZE_MAX;
    for (int seed = 0; seed < SEEDS; ++seed) {
        where_seed = seed;
        where_mode = -1;
        Payment original = allocate_payment(scheme);
        original.msg[0] = 0xa5;
        original.msg[31] = (uint8_t)seed;
        make_tape(name, seed, "keygen");
        require(fesetenv(FE_DFL_ENV) == 0 && keygen(&original) == OQS_SUCCESS && cursor > 0,
                "unguarded baseline keygen");
        make_tape(name, seed, "sign");
        require(fesetenv(FE_DFL_ENV) == 0 && sign_payment(&original) == OQS_SUCCESS && cursor > 0,
                "unguarded baseline sign");
        require(original.siglen > 0 && original.siglen <= scheme->length_signature, "baseline length");
        require(OQS_SIG_verify(scheme, original.msg, sizeof original.msg, original.sig,
                               original.siglen, original.pk) == OQS_SUCCESS, "baseline verify");
        for (int j = 0; j < MODES; ++j) {
            int m = (seed + j) % MODES;
            int index = seed * MODES + m;
            where_mode = m;
            int flag = seed % 2 ? FE_INEXACT : 0;
            Payment restored = allocate_payment(scheme);
            memcpy(restored.msg, original.msg, sizeof restored.msg);
            make_tape(name, seed, "keygen");
            out->key_ns[index] = exercise(keygen, &restored, modes[m], flag, OQS_SUCCESS);
            require(cursor > 0 && memcmp(restored.pk, original.pk, out->pk_bytes) == 0,
                    "restored public key differs");
            make_tape(name, seed, "sign");
            out->sign_ns[index] = exercise(sign_payment, &restored, modes[m], flag, OQS_SUCCESS);
            require(cursor > 0 && restored.siglen == original.siglen &&
                    memcmp(restored.sig, original.sig, original.siglen) == 0, "signature replay differs");
            require(OQS_SIG_verify(scheme, restored.msg, sizeof restored.msg, restored.sig,
                                   restored.siglen, original.pk) == OQS_SUCCESS, "original key rejected spend");
            restored.msg[0] ^= 1;
            require(OQS_SIG_verify(scheme, restored.msg, sizeof restored.msg, restored.sig,
                                   restored.siglen, original.pk) != OQS_SUCCESS, "changed payment accepted");
            exercise(forced_error, &restored, modes[m], flag, -17);
            if (restored.siglen < out->sig_min) out->sig_min = restored.siglen;
            if (restored.siglen > out->sig_max) out->sig_max = restored.siglen;
            release_payment(&restored);
        }
        release_payment(&original);
    }
    OQS_SIG_free(scheme);
}

static void print_times(const uint64_t samples[CASES]) {
    putchar('[');
    for (int i = 0; i < CASES; ++i) printf("%s%" PRIu64, i ? "," : "", samples[i]);
    putchar(']');
}

int main(void) {
    const char *names[] = {"Falcon-padded-512", "ML-DSA-44"};
    Result results[2] = {0};
    struct utsname host;
    require(uname(&host) == 0, "host architecture");
    OQS_init();
    OQS_randombytes_custom_algorithm(fixture_rng);
    for (int a = 0; a < 2; ++a) run_scheme(names[a], &results[a]);
    printf("{\"status\":\"PASS\",\"liboqs\":\"%s\",\"arch\":\"%s\",", OQS_version(), host.machine);
    printf("\"sample_order\":\"seed ascending, then nearest/downward/upward/toward_zero\",");
    printf("\"timing_scope\":\"thread ns including guard and two caller-state reads, fixture RNG, tape generation excluded\",\"schemes\":{");
    for (int a = 0; a < 2; ++a) {
        Result *r = &results[a];
        printf("%s\"%s\":{\"restored_spends\":%d,\"changed_message_rejections\":%d,\"error_path_restores\":%d,", a ? "," : "", names[a], CASES, CASES, CASES);
        printf("\"public_key_bytes\":%zu,\"signature_bytes_range\":[%zu,%zu],\"guarded_keygen_ns\":", r->pk_bytes, r->sig_min, r->sig_max);
        print_times(r->key_ns);
        printf(",\"guarded_sign_ns\":");
        print_times(r->sign_ns);
        putchar('}');
    }
    puts("}}");
    OQS_destroy();
    return 0;
}
