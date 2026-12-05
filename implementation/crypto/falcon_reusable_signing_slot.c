/* Measure one reusable slot for Falcon's observed aligned_alloc(32, 224).
 * Host build interposes on dynamically linked glibc. SLOT_STATIC_WRAP builds
 * the same probe for a single-threaded firmware test with GNU ld --wrap.
 * Caller buffers, other allocators, stack and the probe itself are outside
 * the reported slot capacity. Run firmware tests with disposable keys.
 */
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifdef SLOT_STATIC_WRAP
#define LOCAL
#define HOOK_ALLOC __wrap_aligned_alloc
#define HOOK_FREE __wrap_free
extern void *__real_aligned_alloc(size_t, size_t);
extern void __real_free(void *);
#define NATIVE_ALLOC __real_aligned_alloc
#define NATIVE_FREE __real_free
#else
#include <oqs/oqs.h>
#include <stdio.h>
#define LOCAL _Thread_local
#define HOOK_ALLOC aligned_alloc
#define HOOK_FREE free
extern void *__libc_memalign(size_t, size_t);
extern void __libc_free(void *);
#define NATIVE_ALLOC __libc_memalign
#define NATIVE_FREE __libc_free
#endif

enum { ALIGNMENT = 32, PAYLOAD = 224, GUARD = 32 };
enum { BORROWS, RETURNS, TOO_SMALL, OCCUPIED, OTHER_REQUESTS, ROW_FIELDS };
_Alignas(ALIGNMENT) static LOCAL unsigned char arena[2 * GUARD + 2 * ALIGNMENT + PAYLOAD];
static LOCAL unsigned char *slot;
static LOCAL unsigned capacity, padding, row[ROW_FIELDS];
static LOCAL int active, in_use, corrupt;

static void wipe(void *ptr, size_t length) {
    volatile unsigned char *p = ptr;
    while (length--) *p++ = 0;
}

int falcon_slot_begin(unsigned residue, unsigned short_by_one) {
    if (active || residue >= ALIGNMENT || short_by_one > 1) return 0;
    unsigned char *base = arena + GUARD + residue;
    padding = (ALIGNMENT - residue) % ALIGNMENT;
    capacity = padding + PAYLOAD - short_by_one;
    slot = base + padding;
    if ((uintptr_t)slot % ALIGNMENT != 0) return 0;
    memset(arena, 0xa5, sizeof arena);
    memset(row, 0, sizeof row);
    corrupt = in_use = 0;
    active = 1;
    return 1;
}

void *HOOK_ALLOC(size_t alignment, size_t bytes) {
    if (active) {
        if (alignment != ALIGNMENT || bytes != PAYLOAD) ++row[OTHER_REQUESTS];
        else if (capacity - padding < bytes) ++row[TOO_SMALL];
        else if (in_use) ++row[OCCUPIED];
        else {
            if (row[RETURNS]) {
                for (size_t i = 0; i < bytes; ++i) if (slot[i] != 0) corrupt = 1;
            }
            in_use = 1;
            ++row[BORROWS];
            return slot;
        }
    }
    return NATIVE_ALLOC(alignment, bytes);
}

void HOOK_FREE(void *ptr) {
    if (active && ptr == slot) {
        if (!in_use) { corrupt = 1; return; }
        wipe(slot, PAYLOAD);
        in_use = 0;
        ++row[RETURNS];
        return;
    }
    NATIVE_FREE(ptr);
}

/* out = borrows, returns, capacity misses, busy misses, other requests. */
int falcon_slot_end(unsigned out[ROW_FIELDS]) {
    if (!active) return 0;
    active = 0;
    for (size_t i = 0; i < sizeof arena; ++i) {
        unsigned char *p = arena + i;
        int used = row[BORROWS] && p >= slot && p < slot + PAYLOAD;
        if (*p != (used ? 0 : 0xa5)) corrupt = 1;
    }
    memcpy(out, row, sizeof row);
    return !corrupt && !in_use && row[BORROWS] == row[RETURNS];
}

int falcon_slot_calibrate(void) {
    unsigned out[ROW_FIELDS];
    if (!falcon_slot_begin(1, 0)) return 0;
    unsigned char *first = HOOK_ALLOC(ALIGNMENT, PAYLOAD);
    void *second = HOOK_ALLOC(ALIGNMENT, PAYLOAD);
    if (first != slot || !second || second == first) return 0;
    memset(first, 0x61, PAYLOAD);
    HOOK_FREE(second);
    HOOK_FREE(first);
    unsigned char *third = HOOK_ALLOC(ALIGNMENT, PAYLOAD);
    /* The saved slot address belongs to static storage throughout the test. */
    if (third != slot) return 0;
    for (size_t i = 0; i < PAYLOAD; ++i) if (third[i]) return 0;
    memset(third, 0x62, PAYLOAD);
    HOOK_FREE(third);
    return falcon_slot_end(out) && out[BORROWS] == 2 && out[RETURNS] == 2 &&
           out[OCCUPIED] == 1 && !out[TOO_SMALL] && !out[OTHER_REQUESTS];
}

#ifndef SLOT_STATIC_WRAP
static int run_trials(OQS_SIG *alg, const uint8_t *pk, const uint8_t *sk, uint8_t *signature) {
    unsigned verified = 0;
    for (unsigned residue = 0; residue < ALIGNMENT; ++residue) {
        for (unsigned short_by_one = 0; short_by_one <= 1; ++short_by_one) {
            uint8_t message[] = {'S','L','O','T',1,(uint8_t)residue,(uint8_t)short_by_one};
            size_t length = 0;
            unsigned out[ROW_FIELDS];
            if (!falcon_slot_begin(residue, short_by_one)) return 0;
            OQS_STATUS signed_ok = OQS_SIG_sign(alg, signature, &length, message, sizeof message, sk);
            int guards_ok = falcon_slot_end(out);
            if (!guards_ok || signed_ok != OQS_SUCCESS || length != 666) return 0;
            if (OQS_SIG_verify(alg, message, sizeof message, signature, length, pk) != OQS_SUCCESS) return 0;
            message[0] ^= 1;
            if (OQS_SIG_verify(alg, message, sizeof message, signature, length, pk) == OQS_SUCCESS) return 0;
            unsigned grant = PAYLOAD + (ALIGNMENT - residue) % ALIGNMENT - short_by_one;
            printf("{\"residue\":%u,\"grant_bytes\":%u,\"borrows\":%u,\"returns\":%u,\"capacity_misses\":%u,\"busy_misses\":%u,\"other_aligned_requests\":%u}\n", residue, grant, out[BORROWS], out[RETURNS], out[TOO_SMALL], out[OCCUPIED], out[OTHER_REQUESTS]);
            unsigned expected = short_by_one ? 0 : 2;
            if (out[BORROWS] != expected || out[RETURNS] != expected || out[TOO_SMALL] != 2 - expected || out[OCCUPIED] || out[OTHER_REQUESTS]) return 0;
            ++verified;
        }
    }
    printf("{\"result\":\"PASS\",\"algorithm\":\"Falcon-padded-512\",\"liboqs\":\"%s\",\"signatures_verified\":%u,\"modified_messages_rejected\":%u,\"aligned_grant_bytes\":%u,\"worst_grant_bytes\":%u,\"physical_wallet\":false}\n", OQS_version(), verified, verified, PAYLOAD, PAYLOAD + ALIGNMENT - 1);
    return 1;
}

int main(void) {
    if (!falcon_slot_calibrate()) { fputs("slot calibration failed\n", stderr); return 1; }
    OQS_init();
    OQS_SIG *alg = OQS_SIG_new("Falcon-padded-512");
    if (!alg) { fputs("Falcon-padded-512 unavailable\n", stderr); return 1; }
    uint8_t *pk = malloc(alg->length_public_key), *sk = malloc(alg->length_secret_key);
    uint8_t *signature = malloc(alg->length_signature);
    int ok = pk && sk && signature && OQS_SIG_keypair(alg, pk, sk) == OQS_SUCCESS && run_trials(alg, pk, sk, signature);
    if (sk) wipe(sk, alg->length_secret_key);
    free(signature); free(sk); free(pk); OQS_SIG_free(alg); OQS_destroy();
    if (!ok) fputs("signing, verification, guard or provider allocation check failed\n", stderr);
    return ok ? 0 : 1;
}
#endif
