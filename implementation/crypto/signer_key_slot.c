#define _POSIX_C_SOURCE 200809L
#include <oqs/oqs.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Host fixture for a signer with trusted, reloadable key storage. Only fresh test
 * keys enter the anonymous temporary files. The reported allocation covers the
 * expanded-key slot, payment digest and quarantined signature. Provider stack,
 * heap, storage driver, alignment imposed by firmware and transport are separate. */
enum { DIGEST_BYTES = 32, GUARD = 32, ROUNDS = 3 };
enum outcome { RELEASED, SHORT_BUFFER, STORAGE_ERROR, SIGN_ERROR, SELF_CHECK_ERROR };
struct profile {
    const char *provider;
    size_t pk, sk, signature;
};
struct receipt {
    size_t released_bytes;
    unsigned sign_calls, verify_calls;
    uint64_t sign_ns, verify_ns;
};
static const struct profile profiles[] = {
    {"ML-DSA-44", 1312, 2560, 2420},
    {"Falcon-padded-512", 897, 1281, 666},
    {"SLH_DSA_PURE_SHA2_128S", 32, 64, 7856}
};

static void require(int condition, const char *message) {
    if (!condition) {
        fprintf(stderr, "FAIL %s\n", message);
        exit(EXIT_FAILURE);
    }
}
static uint64_t now_ns(void) {
    struct timespec ts;
    require(clock_gettime(CLOCK_MONOTONIC, &ts) == 0, "monotonic clock");
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}
static int filled(const uint8_t *p, size_t n, uint8_t value) {
    for (size_t i = 0; i < n; ++i) if (p[i] != value) return 0;
    return 1;
}
static FILE *fixture_file(void) {
    FILE *f = tmpfile();
    require(f != NULL, "temporary storage");
    require(setvbuf(f, NULL, _IONBF, 0) == 0, "unbuffered fixture storage");
    return f;
}
static int load_key(FILE *f, uint8_t *out, size_t n) {
    return f && fseek(f, 0, SEEK_SET) == 0 && fread(out, 1, n, f) == n;
}
static void provision(const OQS_SIG *alg, FILE *secret, FILE *public_key) {
    uint8_t *sk = malloc(alg->length_secret_key);
    uint8_t *pk = malloc(alg->length_public_key);
    require(sk && pk, "provisioning allocation");
    require(OQS_SIG_keypair(alg, pk, sk) == OQS_SUCCESS, "provisioning keypair");
    if (secret) require(fwrite(sk, 1, alg->length_secret_key, secret) == alg->length_secret_key, "store secret");
    require(fwrite(pk, 1, alg->length_public_key, public_key) == alg->length_public_key, "store public key");
    OQS_MEM_cleanse(sk, alg->length_secret_key);
    free(sk);
    free(pk);
}
static size_t key_width(const OQS_SIG *alg) {
    return alg->length_secret_key > alg->length_public_key ? alg->length_secret_key : alg->length_public_key;
}

/* run_profile admits only the fixed widths listed above. The caller keeps the
 * entire arena private until RELEASED. On success only the signature survives. */
static enum outcome sign_checked(const OQS_SIG *alg, FILE *secret, FILE *public_key,
                                 const uint8_t payment[DIGEST_BYTES], uint8_t *arena,
                                 size_t capacity, struct receipt *r) {
    const size_t slot = key_width(alg);
    const size_t total = slot + DIGEST_BYTES + alg->length_signature;
    *r = (struct receipt){0};
    if (capacity < total) return SHORT_BUFFER;
    uint8_t *digest = arena + slot;
    uint8_t *signature = digest + DIGEST_BYTES;
    enum outcome result = STORAGE_ERROR;
    size_t signed_bytes = 0;
    memcpy(digest, payment, DIGEST_BYTES);
    if (!load_key(secret, arena, alg->length_secret_key)) goto cleanup;
    ++r->sign_calls;
    uint64_t before = now_ns();
    OQS_STATUS status = OQS_SIG_sign(alg, signature, &signed_bytes, digest, DIGEST_BYTES, arena);
    r->sign_ns = now_ns() - before;
    OQS_MEM_cleanse(arena, slot);
    if (status != OQS_SUCCESS || signed_bytes != alg->length_signature) {
        result = SIGN_ERROR;
        goto cleanup;
    }
    if (!load_key(public_key, arena, alg->length_public_key)) goto cleanup;
    ++r->verify_calls;
    before = now_ns();
    status = OQS_SIG_verify(alg, digest, DIGEST_BYTES, signature, signed_bytes, arena);
    r->verify_ns = now_ns() - before;
    if (status != OQS_SUCCESS) {
        result = SELF_CHECK_ERROR;
        goto cleanup;
    }
    result = RELEASED;
    r->released_bytes = signed_bytes;
cleanup:
    OQS_MEM_cleanse(arena, result == RELEASED ? slot + DIGEST_BYTES : total);
    return result;
}

static void run_profile(const struct profile *p) {
    fprintf(stderr, "checking provider %s\n", p->provider);
    OQS_SIG *alg = OQS_SIG_new(p->provider);
    require(alg != NULL, "requested provider unavailable");
    require(alg->length_public_key == p->pk && alg->length_secret_key == p->sk &&
            alg->length_signature == p->signature, "provider width mismatch");
    const size_t prefix = key_width(alg) + DIGEST_BYTES;
    const size_t cap = prefix + p->signature;
    const size_t previous = p->pk + p->sk + DIGEST_BYTES + p->signature;
    FILE *secret = fixture_file(), *pub = fixture_file(), *other = fixture_file();
    FILE *partial = fixture_file();
    provision(alg, secret, pub);
    provision(alg, NULL, other);
    require(fputc(0x42, partial) != EOF, "partial reload fixture");
    uint8_t *backing = malloc(cap + 2 * GUARD);
    require(backing != NULL, "guarded arena allocation");
    memset(backing, 0xa5, cap + 2 * GUARD);
    uint8_t *arena = backing + GUARD;
    uint8_t payment[DIGEST_BYTES] = {0};
    struct receipt r;
    require(sign_checked(alg, NULL, NULL, payment, arena, cap - 1, &r) == SHORT_BUFFER,
            "one byte short must fail before storage or provider access");
    require(!r.sign_calls && !r.verify_calls && !r.released_bytes &&
            filled(backing, cap + 2 * GUARD, 0xa5), "short-buffer side effects");
    struct receipt samples[ROUNDS];
    for (unsigned i = 0; i < ROUNDS; ++i) {
        payment[0] = (uint8_t)(i + 1);
        require(sign_checked(alg, secret, pub, payment, arena, cap, &samples[i]) == RELEASED,
                "exact-fit signing and self-check");
        require(samples[i].released_bytes == p->signature && samples[i].sign_calls == 1 &&
                samples[i].verify_calls == 1 && filled(arena, prefix, 0), "release boundary");
        /* The recipient checks the actual surviving bytes after cleanup. */
        uint8_t *recipient_pk = malloc(p->pk);
        require(recipient_pk && load_key(pub, recipient_pk, p->pk), "recipient public key");
        require(OQS_SIG_verify(alg, payment, DIGEST_BYTES, arena + prefix, p->signature,
                               recipient_pk) == OQS_SUCCESS, "released bytes failed recipient verification");
        free(recipient_pk);
    }
    require(sign_checked(alg, secret, other, payment, arena, cap, &r) == SELF_CHECK_ERROR,
            "wrong independently generated public key must fail");
    require(r.sign_calls == 1 && r.verify_calls == 1 && !r.released_bytes && filled(arena, cap, 0),
            "wrong key must erase quarantined signature");
    require(sign_checked(alg, secret, partial, payment, arena, cap, &r) == STORAGE_ERROR,
            "partial public-key reload must fail");
    require(r.sign_calls == 1 && !r.verify_calls && !r.released_bytes && filled(arena, cap, 0),
            "partial reload must erase quarantined signature");
    require(filled(backing, GUARD, 0xa5) && filled(arena + cap, GUARD, 0xa5), "arena guard changed");
    printf("{\"provider\":\"%s\",\"liboqs\":\"%s\",\"separate_key_bytes_total\":%zu,"
           "\"shared_key_bytes_total\":%zu,\"saved_caller_bytes\":%zu,\"sign_then_verify_ms\":[",
           alg->method_name, OQS_version(), previous, cap, previous - cap);
    for (unsigned i = 0; i < ROUNDS; ++i) {
        printf("%s[%.6f,%.6f]", i ? "," : "", (double)samples[i].sign_ns / 1e6,
               (double)samples[i].verify_ns / 1e6);
    }
    puts("],\"one_short_rejected\":true,\"wrong_key_withheld\":true,\"partial_reload_withheld\":true,\"recipient_verified\":true}");
    free(backing);
    fclose(partial);
    fclose(other);
    fclose(pub);
    fclose(secret);
    OQS_SIG_free(alg);
}
int main(void) {
    OQS_init();
    for (size_t i = 0; i < sizeof(profiles) / sizeof(profiles[0]); ++i) run_profile(&profiles[i]);
    OQS_destroy();
    return EXIT_SUCCESS;
}
