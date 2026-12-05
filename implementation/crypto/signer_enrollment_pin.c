/* Wallet-local enrollment check. No consensus or signature encoding changes.
 * The wallet provisions the pin over an authenticated enrollment channel.
 * An account selects its pin and provider from trusted storage. The digest
 * to sign is supplied by the wallet's transaction review. A recovery host
 * supplies the public key. Only the fixture owns both candidate key pairs.
 */
#define _POSIX_C_SOURCE 200809L
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define CHECK(x) do { if (!(x)) { fprintf(stderr, "FAIL line %d: %s\n", __LINE__, #x); exit(1); } } while (0)

typedef struct {
    uint8_t *key_slot;
    uint8_t *signature;
    size_t slot_capacity;
} Workspace;

typedef struct {
    size_t calls;
    size_t bytes;
    const uint8_t *expected_pk;
} Recipient;

/* Each ASCII string includes its terminating zero as a field delimiter.
 * The provider labels below are fixed labels for this wallet-format test.
 */
static void make_pin(const char *label, const uint8_t *pk, size_t size, uint8_t out[32]) {
    static const char domain[] = "Sitoshi/WalletEnrollment/v1";
    SHA256_CTX ctx;
    CHECK(SHA256_Init(&ctx) == 1);
    CHECK(SHA256_Update(&ctx, domain, sizeof(domain)) == 1);
    CHECK(SHA256_Update(&ctx, label, strlen(label) + 1) == 1);
    CHECK(SHA256_Update(&ctx, pk, size) == 1);
    CHECK(SHA256_Final(out, &ctx) == 1);
}

static void deliver(Recipient *sink, const OQS_SIG *alg, const uint8_t digest[32],
                    const uint8_t *sig, size_t size) {
    CHECK(OQS_SIG_verify(alg, digest, 32, sig, size, sink->expected_pk) == OQS_SUCCESS);
    sink->calls++;
    sink->bytes += size;
}

enum Result { RELEASED, BAD_LENGTH, BAD_PIN, SIGN_FAILURE, VERIFY_FAILURE };

/* The slot and signature buffer are private to the signer until deliver().
 * Hash and verify the same private copy. Caller-owned reload data may change
 * after the copy. An exact-length framing check precedes any public-key read.
 */
static enum Result sign_and_release(const OQS_SIG *alg, const char *label,
        Workspace *w, const uint8_t enrolled[32], const uint8_t *restored_sk,
        const uint8_t *reload, size_t reload_size, const uint8_t digest[32], Recipient *sink) {
    enum Result result = SIGN_FAILURE;
    uint8_t actual_pin[32];
    size_t sig_size = 0;
    CHECK(w->slot_capacity >= alg->length_secret_key && w->slot_capacity >= alg->length_public_key);
    if (reload_size != alg->length_public_key) {
        result = BAD_LENGTH;
        goto done;
    }
    memcpy(w->key_slot, restored_sk, alg->length_secret_key);
    if (OQS_SIG_sign(alg, w->signature, &sig_size, digest, 32, w->key_slot) != OQS_SUCCESS ||
        sig_size != alg->length_signature) goto done;
    OQS_MEM_cleanse(w->key_slot, w->slot_capacity);
    memcpy(w->key_slot, reload, reload_size);
    make_pin(label, w->key_slot, reload_size, actual_pin);
    if (memcmp(actual_pin, enrolled, sizeof(actual_pin)) != 0) {
        result = BAD_PIN;
        goto done;
    }
    if (OQS_SIG_verify(alg, digest, 32, w->signature, sig_size, w->key_slot) != OQS_SUCCESS) {
        result = VERIFY_FAILURE;
        goto done;
    }
    deliver(sink, alg, digest, w->signature, sig_size);
    result = RELEASED;
 done:
    OQS_MEM_cleanse(w->key_slot, w->slot_capacity);
    OQS_MEM_cleanse(w->signature, alg->length_signature);
    return result;
}

static uint8_t *buffer(size_t n) {
    uint8_t *p = calloc(n, 1);
    CHECK(p != NULL);
    return p;
}

static int cleared(const uint8_t *p, size_t n) {
    for (size_t i = 0; i < n; i++) if (p[i] != 0) return 0;
    return 1;
}

static uint64_t now_ns(void) {
    struct timespec ts;
    CHECK(clock_gettime(CLOCK_MONOTONIC, &ts) == 0);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

static void exercise(const char *label) {
    OQS_SIG *alg = OQS_SIG_new(label);
    CHECK(alg != NULL);
    size_t pk_len = alg->length_public_key, sk_len = alg->length_secret_key;
    size_t capacity = sk_len > pk_len ? sk_len : pk_len;
    Workspace w = {buffer(capacity), buffer(alg->length_signature), capacity};
    uint8_t *pk_a = buffer(pk_len + 1), *pk_b = buffer(pk_len);
    uint8_t *sk_a = buffer(sk_len), *sk_b = buffer(sk_len);
    uint8_t digest[32] = {0}, pin_a[32], pin_b[32], other_label_pin[32], timed_pin[32];
    digest[31] = 0x81;
    CHECK(OQS_SIG_keypair(alg, pk_a, sk_a) == OQS_SUCCESS);
    CHECK(OQS_SIG_keypair(alg, pk_b, sk_b) == OQS_SUCCESS);
    make_pin(label, pk_a, pk_len, pin_a);
    make_pin(label, pk_b, pk_len, pin_b);
    make_pin("different-enrollment-label", pk_a, pk_len, other_label_pin);
    CHECK(memcmp(pin_a, pin_b, 32) != 0);
    Recipient sink = {0, 0, pk_a};
    CHECK(sign_and_release(alg, label, &w, pin_a, sk_a, pk_a, pk_len, digest, &sink) == RELEASED);
    CHECK(sink.calls == 1 && sink.bytes == alg->length_signature);
    /* Positive control: B is a functioning account in its own right. */
    sink.expected_pk = pk_b;
    CHECK(sign_and_release(alg, label, &w, pin_b, sk_b, pk_b, pk_len, digest, &sink) == RELEASED);
    CHECK(sink.calls == 2 && sink.bytes == 2 * alg->length_signature);
    sink.expected_pk = pk_a;
    /* Consistent backup B under enrollment A; stale secret under the right
     * public key; right pair under a pin enrolled with a different label. */
    CHECK(sign_and_release(alg, label, &w, pin_a, sk_b, pk_b, pk_len, digest, &sink) == BAD_PIN);
    CHECK(sign_and_release(alg, label, &w, pin_a, sk_b, pk_a, pk_len, digest, &sink) == VERIFY_FAILURE);
    CHECK(sign_and_release(alg, label, &w, other_label_pin, sk_a, pk_a, pk_len, digest, &sink) == BAD_PIN);
    CHECK(sign_and_release(alg, label, &w, pin_a, sk_a, pk_a, pk_len - 1, digest, &sink) == BAD_LENGTH);
    CHECK(sign_and_release(alg, label, &w, pin_a, sk_a, pk_a, pk_len + 1, digest, &sink) == BAD_LENGTH);
    CHECK(sink.calls == 2 && sink.bytes == 2 * alg->length_signature);
    CHECK(cleared(w.key_slot, capacity) && cleared(w.signature, alg->length_signature));
    const unsigned rounds = 4096;
    uint64_t start = now_ns();
    for (unsigned i = 0; i < rounds; i++) make_pin(label, pk_a, pk_len, timed_pin);
    uint64_t elapsed = now_ns() - start;
    CHECK(memcmp(timed_pin, pin_a, 32) == 0);
    printf("{\"provider\":\"%s\",\"liboqs\":\"%s\",\"pk_bytes\":%zu,\"pin_bytes\":%zu,\"valid_releases\":%zu,\"rejected_cases\":5,\"rejected_bytes_released\":0,\"host_pin_hash_rounds\":%u,\"host_pin_hash_total_ns\":%llu}\n", label, OQS_version(), pk_len, sizeof(pin_a), sink.calls, rounds, (unsigned long long)elapsed);
    OQS_MEM_secure_free(sk_a, sk_len);
    OQS_MEM_secure_free(sk_b, sk_len);
    free(pk_a); free(pk_b); free(w.key_slot); free(w.signature);
    OQS_SIG_free(alg);
}

int main(void) {
    const char *labels[] = {"ML-DSA-44", "Falcon-padded-512", "SLH_DSA_PURE_SHA2_128S"};
    for (size_t i = 0; i < sizeof(labels) / sizeof(labels[0]); i++) exercise(labels[i]);
    return 0;
}
