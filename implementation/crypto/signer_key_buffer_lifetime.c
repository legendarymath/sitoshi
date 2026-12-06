/* Can signing and local self-verification share a wallet's key buffer?
 *
 * Model: the wallet can read both keys from its provisioned key store. A signing
 * request stages the secret key, signs a payment digest, erases the staged key,
 * stages the intended public key, and verifies before returning the signature.
 * The two layouts perform those same operations in the same order. Only the
 * offset of the public-key buffer changes. This is a wallet implementation
 * experiment and requires no change to keys, signatures, backups or consensus.
 *
 * The disposable keypair models the backing store and lives outside the measured
 * arena. Reported arena bytes exclude that store, message buffers, allocator
 * metadata, native signer stack and internal library allocations. A device that
 * already signs directly from its key store has a different baseline. Linux
 * thread CPU time covers both key copies, signing, secret erasure and verification.
 */
#define _POSIX_C_SOURCE 200809L
#include <oqs/oqs.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { KEYS = 2, PAYMENTS = 8, SAMPLES = KEYS * PAYMENTS };
enum layout { SEPARATE, SHARED, LAYOUTS };

static void require(int ok, const char *message) {
    if (!ok) {
        fprintf(stderr, "FAIL: %s\n", message);
        exit(EXIT_FAILURE);
    }
}

static uint64_t thread_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static int compare_times(const void *left, const void *right) {
    uint64_t a = *(const uint64_t *)left;
    uint64_t b = *(const uint64_t *)right;
    return (a > b) - (a < b);
}

static double median(uint64_t samples[SAMPLES]) {
    qsort(samples, SAMPLES, sizeof(*samples), compare_times);
    return samples[SAMPLES / 2 - 1] / 2.0 + samples[SAMPLES / 2] / 2.0;
}

static uint64_t request(const OQS_SIG *alg, uint8_t *arena, size_t key_space,
                        enum layout layout, const uint8_t *stored_sk,
                        const uint8_t *stored_pk, const uint8_t digest[32]) {
    const size_t sk_bytes = alg->length_secret_key;
    const size_t pk_bytes = alg->length_public_key;
    uint8_t *pk_slot = arena + (layout == SHARED ? 0 : sk_bytes);
    uint8_t *sig = arena + key_space;
    size_t sig_bytes = 0;
    uint64_t start = thread_ns();
    memcpy(arena, stored_sk, sk_bytes);
    OQS_STATUS signed_ok = OQS_SIG_sign(alg, sig, &sig_bytes, digest, 32, arena);
    OQS_MEM_cleanse(arena, sk_bytes);
    require(signed_ok == OQS_SUCCESS, "sign");
    require(sig_bytes > 0 && sig_bytes <= alg->length_signature, "signature length");
    memcpy(pk_slot, stored_pk, pk_bytes);
    require(OQS_SIG_verify(alg, digest, 32, sig, sig_bytes, pk_slot) == OQS_SUCCESS,
            "local self-verification");
    uint64_t elapsed = thread_ns() - start;

    /* Both controls are outside the measured interval. The backing-store key
     * independently checks what the wallet would release to its caller. */
    require(OQS_SIG_verify(alg, digest, 32, sig, sig_bytes, stored_pk) == OQS_SUCCESS,
            "released signature did not match intended key");
    uint8_t other[32];
    memcpy(other, digest, sizeof(other));
    other[31] ^= 1;
    require(OQS_SIG_verify(alg, other, sizeof(other), sig, sig_bytes, stored_pk) != OQS_SUCCESS,
            "changed payment accepted");
    return elapsed;
}

static void profile(const char *name) {
    OQS_SIG *alg = OQS_SIG_new(name);
    require(alg != NULL, name);
    const size_t sk = alg->length_secret_key, pk = alg->length_public_key;
    const size_t sig = alg->length_signature;
    require(sk && pk && sig && sk <= SIZE_MAX - pk && sk + pk <= SIZE_MAX - sig,
            "invalid arena dimensions");
    const size_t key_space[LAYOUTS] = {sk + pk, sk > pk ? sk : pk};
    size_t bytes[LAYOUTS];
    uint8_t *arena[LAYOUTS];
    for (int i = 0; i < LAYOUTS; ++i) {
        bytes[i] = key_space[i] + sig;
        arena[i] = calloc(1, bytes[i]);
        require(arena[i] != NULL, "allocate request arena");
    }
    require(bytes[SEPARATE] - bytes[SHARED] == (sk < pk ? sk : pk), "layout accounting");
    uint8_t *stored_sk = malloc(sk), *stored_pk = malloc(pk);
    require(stored_sk && stored_pk, "allocate disposable key store");
    uint64_t ns[LAYOUTS][SAMPLES];
    for (int key = 0; key < KEYS; ++key) {
        require(OQS_SIG_keypair(alg, stored_pk, stored_sk) == OQS_SUCCESS, "key generation");
        for (int payment = 0; payment < PAYMENTS; ++payment) {
            uint8_t digest[32] = {0};
            digest[0] = (uint8_t)key;
            digest[1] = (uint8_t)payment;
            int sample = key * PAYMENTS + payment;
            for (int position = 0; position < LAYOUTS; ++position) {
                enum layout layout = (enum layout)((key + payment + position) % LAYOUTS);
                ns[layout][sample] = request(alg, arena[layout], key_space[layout], layout,
                                             stored_sk, stored_pk, digest);
            }
        }
        OQS_MEM_cleanse(stored_sk, sk);
    }
    printf("{\"method\":\"%s\",\"samples_per_layout\":%d,\"sk_B\":%zu,\"pk_B\":%zu,"
           "\"sig_capacity_B\":%zu,\"separate_arena_B\":%zu,\"shared_arena_B\":%zu,"
           "\"caller_arena_saved_B\":%zu,\"separate_request_median_thread_ns\":%.1f,"
           "\"shared_request_median_thread_ns\":%.1f}\n", name, SAMPLES, sk, pk, sig,
           bytes[SEPARATE], bytes[SHARED], bytes[SEPARATE] - bytes[SHARED],
           median(ns[SEPARATE]), median(ns[SHARED]));
    for (int i = 0; i < LAYOUTS; ++i) OQS_MEM_secure_free(arena[i], bytes[i]);
    OQS_MEM_secure_free(stored_sk, sk);
    free(stored_pk);
    OQS_SIG_free(alg);
}

int main(void) {
    const char *methods[] = {"ML-DSA-44", "Falcon-padded-512", "SLH_DSA_PURE_SHA2_128S", "SQIsign-p324-3"};
    OQS_init();
    for (size_t i = 0; i < sizeof(methods) / sizeof(methods[0]); ++i) profile(methods[i]);
    OQS_destroy();
    puts("{\"status\":\"PASS\",\"scope\":\"caller-owned volatile key and signature buffers\"}");
    return EXIT_SUCCESS;
}
