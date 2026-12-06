#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Public synthetic wallet fixtures. The RNG hook is process-global. This
 * standalone, single-threaded executable restores the system RNG before signing.
 * The fixture stream specifies no production wallet derivation convention. */
#define FIXTURES 16
#define METHODS 2
static const char *names[METHODS] = {"Falcon-512", "Falcon-padded-512"};
static uint8_t fixture_seed[32];
static uint64_t stream_pos;
static unsigned rng_calls;

static void require(int ok, const char *reason) {
    if (!ok) {
        fprintf(stderr, "FAIL: %s\n", reason);
        exit(EXIT_FAILURE);
    }
}

static void make_seed(unsigned index, uint8_t seed[32]) {
    static const char tag[] = "Sitoshi/FalconRestore/public-fixture/v1";
    uint8_t input[sizeof(tag) - 1 + 1];
    memcpy(input, tag, sizeof(tag) - 1);
    input[sizeof(tag) - 1] = (uint8_t)index;
    SHA256(input, sizeof(input), seed);
}

/* SHA256(tag || seed || big_endian_u64(block_number)). A caller taking
 * the same stream in different request sizes receives the same bytes. */
static void fixture_bytes(uint8_t *out, size_t remaining) {
    static const char tag[] = "Sitoshi/FalconRestore/keygen-stream/v1";
    uint8_t input[sizeof(tag) - 1 + 32 + 8], block[32];
    memcpy(input, tag, sizeof(tag) - 1);
    memcpy(input + sizeof(tag) - 1, fixture_seed, 32);
    ++rng_calls;
    while (remaining) {
        uint64_t counter = stream_pos / sizeof(block);
        for (unsigned i = 0; i < 8; ++i) {
            input[sizeof(input) - 1 - i] = (uint8_t)(counter >> (8 * i));
        }
        SHA256(input, sizeof(input), block);
        size_t offset = (size_t)(stream_pos % sizeof(block));
        size_t take = sizeof(block) - offset;
        if (take > remaining) take = remaining;
        memcpy(out, block + offset, take);
        out += take;
        remaining -= take;
        stream_pos += take;
    }
}

static void reset_stream(const uint8_t seed[32]) {
    memcpy(fixture_seed, seed, 32);
    stream_pos = 0;
    rng_calls = 0;
}

static void check_partition(const uint8_t seed[32]) {
    uint8_t whole[83], split[83];
    reset_stream(seed);
    fixture_bytes(whole, sizeof(whole));
    reset_stream(seed);
    fixture_bytes(split, 7);
    fixture_bytes(split + 7, 25);
    fixture_bytes(split + 32, 51);
    require(memcmp(whole, split, sizeof(whole)) == 0, "fixture stream partition");
}

typedef struct {
    uint8_t *pk;
    uint8_t *sk;
    size_t sk_len;
    uint64_t entropy_bytes;
    unsigned calls;
} Key;

static Key generate(const OQS_SIG *alg, const uint8_t seed[32]) {
    Key k = {0};
    k.sk_len = alg->length_secret_key;
    k.pk = malloc(alg->length_public_key);
    k.sk = malloc(k.sk_len);
    require(k.pk && k.sk, "key buffers");
    reset_stream(seed);
    OQS_randombytes_custom_algorithm(fixture_bytes);
    OQS_STATUS status = OQS_SIG_keypair(alg, k.pk, k.sk);
    require(OQS_randombytes_switch_algorithm("system") == OQS_SUCCESS, "restore system RNG");
    require(status == OQS_SUCCESS && stream_pos > 0, "keygen must consume fixture entropy");
    k.entropy_bytes = stream_pos;
    k.calls = rng_calls;
    return k;
}

static void discard(Key *k) {
    free(k->pk);
    OQS_MEM_secure_free(k->sk, k->sk_len);
}

typedef struct {
    int signed_ok;
    int authorized;
    size_t sig_bytes;
} Trial;

/* Use the destination signature format for both signing and verification.
 * The check always uses the public key retained at original enrollment. */
static Trial authorize(const OQS_SIG *dst, const Key *restored, const Key *enrolled,
                       const uint8_t digest[32]) {
    Trial t = {0};
    if (restored->sk_len != dst->length_secret_key) return t;
    uint8_t *sig = malloc(dst->length_signature);
    require(sig != NULL, "signature buffer");
    t.signed_ok = OQS_SIG_sign(dst, sig, &t.sig_bytes, digest, 32, restored->sk) == OQS_SUCCESS;
    if (t.signed_ok) {
        require(t.sig_bytes > 0 && t.sig_bytes <= dst->length_signature, "signature length");
        t.authorized = OQS_SIG_verify(dst, digest, 32, sig, t.sig_bytes, enrolled->pk) == OQS_SUCCESS;
        if (t.authorized) {
            uint8_t other[32];
            memcpy(other, digest, 32);
            other[0] ^= 1;
            require(OQS_SIG_verify(dst, other, 32, sig, t.sig_bytes, enrolled->pk) != OQS_SUCCESS,
                    "changed payment digest accepted");
        }
    } else {
        t.sig_bytes = 0;
    }
    free(sig);
    return t;
}

static void hex32(const uint8_t bytes[32]) {
    for (unsigned i = 0; i < 32; ++i) printf("%02x", (unsigned)bytes[i]);
}

int main(void) {
    OQS_init();
    OQS_SIG *alg[METHODS];
    unsigned seed_ok[METHODS][METHODS] = {{0}}, archive_ok[METHODS][METHODS] = {{0}};
    uint8_t fingerprints[METHODS][FIXTURES][32];
    for (unsigned m = 0; m < METHODS; ++m) {
        alg[m] = OQS_SIG_new(names[m]);
        require(alg[m] != NULL, names[m]);
    }
    require(alg[0]->length_public_key == alg[1]->length_public_key, "compatible public-key buffer widths");
    printf("{\"liboqs\":\"%s\",\"fixture_version\":1,\"methods\":[", OQS_version());
    for (unsigned m = 0; m < METHODS; ++m) {
        printf("%s{\"name\":\"%s\",\"pk_B\":%zu,\"archive_sk_B\":%zu}", m ? "," : "", names[m],
               alg[m]->length_public_key, alg[m]->length_secret_key);
    }
    printf("],\"trials\":[");
    for (unsigned i = 0; i < FIXTURES; ++i) {
        uint8_t seed[32];
        make_seed(i, seed);
        check_partition(seed);
        Key enrolled[METHODS], regenerated[METHODS];
        for (unsigned m = 0; m < METHODS; ++m) {
            enrolled[m] = generate(alg[m], seed);
            regenerated[m] = generate(alg[m], seed);
            require(memcmp(enrolled[m].pk, regenerated[m].pk, alg[m]->length_public_key) == 0,
                    "same-method public-key replay failed");
            require(memcmp(enrolled[m].sk, regenerated[m].sk, alg[m]->length_secret_key) == 0,
                    "same-method secret-key replay failed");
            SHA256(enrolled[m].pk, alg[m]->length_public_key, fingerprints[m][i]);
            for (unsigned j = 0; j < i; ++j) {
                require(memcmp(fingerprints[m][j], fingerprints[m][i], 32) != 0, "distinct fixture keys");
            }
        }
        for (unsigned src = 0; src < METHODS; ++src) {
            for (unsigned dst = 0; dst < METHODS; ++dst) {
                uint8_t msg[36], digest[32];
                memcpy(msg, fingerprints[src][i], 32);
                msg[32] = (uint8_t)i;
                msg[33] = (uint8_t)src;
                msg[34] = (uint8_t)dst;
                msg[35] = 0;
                SHA256(msg, sizeof(msg), digest);
                Trial a = authorize(alg[dst], &regenerated[dst], &enrolled[src], digest);
                msg[35] = 1;
                SHA256(msg, sizeof(msg), digest);
                Trial b = authorize(alg[dst], &enrolled[src], &enrolled[src], digest);
                int same_pk = memcmp(enrolled[src].pk, regenerated[dst].pk, alg[src]->length_public_key) == 0;
                int same_sk = enrolled[src].sk_len == regenerated[dst].sk_len &&
                    memcmp(enrolled[src].sk, regenerated[dst].sk, enrolled[src].sk_len) == 0;
                require(a.signed_ok && a.authorized == same_pk, "regenerated-key authorization control");
                if (src == dst) require(a.authorized && b.authorized, "same-method restore control");
                seed_ok[src][dst] += (unsigned)a.authorized;
                archive_ok[src][dst] += (unsigned)b.authorized;
                printf("%s{\"fixture\":%u,\"src\":%u,\"dst\":%u,\"enrolled_pk_sha256\":\"",
                       (i || src || dst) ? "," : "", i, src, dst);
                hex32(fingerprints[src][i]);
                printf("\",\"dst_entropy_B\":%llu,\"dst_rng_calls\":%u,\"same_pk\":%d,\"same_sk\":%d,"
                       "\"seed_authorized\":%d,\"seed_sig_B\":%zu,\"archive_signed\":%d,"
                       "\"archive_authorized\":%d,\"archive_sig_B\":%zu}",
                       (unsigned long long)regenerated[dst].entropy_bytes, regenerated[dst].calls,
                       same_pk, same_sk, a.authorized, a.sig_bytes, b.signed_ok, b.authorized, b.sig_bytes);
            }
        }
        for (unsigned m = 0; m < METHODS; ++m) {
            discard(&enrolled[m]);
            discard(&regenerated[m]);
        }
    }
    printf("],\"fixtures_per_cell\":%d,\"seed_authorized\":[[%u,%u],[%u,%u]],"
           "\"archive_authorized\":[[%u,%u],[%u,%u]],\"controls\":\"PASS\"}\n", FIXTURES,
           seed_ok[0][0], seed_ok[0][1], seed_ok[1][0], seed_ok[1][1],
           archive_ok[0][0], archive_ok[0][1], archive_ok[1][0], archive_ok[1][1]);
    for (unsigned m = 0; m < METHODS; ++m) OQS_SIG_free(alg[m]);
    OQS_destroy();
    return 0;
}
