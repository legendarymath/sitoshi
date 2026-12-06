/* Rebuild the SLH-DSA-SHA2-128s top XMSS root during wallet key restore.
 * Standalone research benchmark. The per-slot HMAC mapping is a test wallet
 * convention. Signatures and secret-key layout are checked against liboqs.
 */
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <openssl/rand.h>
#include <openssl/sha.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <inttypes.h>
#include <strings.h>

enum { N = 16, HEIGHT = 9, WOTS_LEN = 35, SLOTS = 8 };
typedef unsigned char byte;

static void require(int ok, const char *what) {
    if (!ok) { fprintf(stderr, "FAIL: %s\n", what); exit(EXIT_FAILURE); }
}

static uint64_t cpu_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread CPU clock");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static int pin_core(void) {
    cpu_set_t allowed, one;
    require(sched_getaffinity(0, sizeof allowed, &allowed) == 0, "read CPU affinity");
    for (int i = 0; i < CPU_SETSIZE; ++i) {
        if (!CPU_ISSET(i, &allowed)) continue;
        CPU_ZERO(&one); CPU_SET(i, &one);
        require(sched_setaffinity(0, sizeof one, &one) == 0, "pin CPU");
        return i;
    }
    require(0, "empty CPU affinity"); return -1;
}

static void be32(byte *p, uint32_t v) {
    p[0] = (byte)(v >> 24); p[1] = (byte)(v >> 16);
    p[2] = (byte)(v >> 8); p[3] = (byte)v;
}

/* For n=16 all three SHA2 tweakable hashes here use SHA-256. The shared
 * prefix is one full block, PK.seed padded with 48 zero bytes. */
static void tweak_hash(const SHA256_CTX *prefix, const byte address[22],
                       const byte *input, size_t len, byte out[N]) {
    byte digest[SHA256_DIGEST_LENGTH];
    SHA256_CTX ctx = *prefix;
    SHA256_Update(&ctx, address, 22);
    SHA256_Update(&ctx, input, len);
    SHA256_Final(digest, &ctx);
    memcpy(out, digest, N);
}

static void top_leaf(const SHA256_CTX *prefix, const byte secret_seed[N],
                     unsigned leaf, byte out[N]) {
    byte endpoints[WOTS_LEN * N];
    byte addr[22] = {0};
    addr[0] = 6; /* top layer, tree address zero */
    be32(addr + 10, leaf);
    for (unsigned chain = 0; chain < WOTS_LEN; ++chain) {
        byte *value = endpoints + chain * N;
        addr[9] = 5; /* WOTS_PRF */
        be32(addr + 14, chain); be32(addr + 18, 0);
        tweak_hash(prefix, addr, secret_seed, N, value);
        addr[9] = 0; /* WOTS_HASH */
        for (unsigned step = 0; step < 15; ++step) {
            be32(addr + 18, step);
            tweak_hash(prefix, addr, value, N, value);
        }
    }
    addr[9] = 1; /* WOTS_PK */
    memset(addr + 14, 0, 8);
    tweak_hash(prefix, addr, endpoints, sizeof endpoints, out);
}

static void rebuild_root(const byte seeds[3*N], byte root[N]) {
    byte block[64] = {0}, pending[HEIGHT + 1][N];
    SHA256_CTX prefix;
    memcpy(block, seeds + 2*N, N);
    SHA256_Init(&prefix); SHA256_Update(&prefix, block, sizeof block);
    for (unsigned leaf = 0; leaf < (1u << HEIGHT); ++leaf) {
        byte node[N], addr[22] = {0};
        unsigned height = 0;
        addr[0] = 6; addr[9] = 2; /* TREE */
        top_leaf(&prefix, seeds, leaf, node);
        while ((leaf >> height) & 1u) {
            byte children[2*N];
            memcpy(children, pending[height], N);
            memcpy(children + N, node, N);
            ++height;
            be32(addr + 14, height); be32(addr + 18, leaf >> height);
            tweak_hash(&prefix, addr, children, sizeof children, node);
        }
        memcpy(pending[height], node, N);
    }
    memcpy(root, pending[HEIGHT], N);
}

static OQS_SIG *open_slh(void) {
    for (size_t i = 0; i < OQS_SIG_alg_count(); ++i) {
        const char *name = OQS_SIG_alg_identifier(i);
        if (strcasecmp(name, "SLH_DSA_PURE_SHA2_128S") &&
            strcasecmp(name, "SLH-DSA-PURE-SHA2-128s") &&
            strcasecmp(name, "SLH-DSA-SHA2-128s")) continue;
        OQS_SIG *alg = OQS_SIG_new(name);
        if (alg) return alg;
    }
    require(0, "pure SLH-DSA-SHA2-128s unavailable"); return NULL;
}

static void derive(const byte master[32], uint32_t slot, byte seeds[3*N]) {
    static const byte label[] = "Sitoshi/SLH128s/escape-restore/experiment-v1";
    byte input[sizeof label - 1 + 4], digest[64];
    unsigned len = 0;
    memcpy(input, label, sizeof label - 1);
    be32(input + sizeof label - 1, slot);
    require(HMAC(EVP_sha512(), master, 32, input, sizeof input, digest, &len) != NULL && len == 64, "derive slot");
    memcpy(seeds, digest, 3*N);
    OPENSSL_cleanse(digest, sizeof digest);
}

/* expected_pin represents an independently authenticated enrollment record.
 * Checking the funded script tree and discovering its sibling are upstream. */
static int restore(const byte master[32], unsigned slot, const byte *cache,
                   const byte expected_pin[32], byte sk[4*N]) {
    byte pin[32];
    derive(master, slot, sk);
    if (cache) memcpy(sk + 3*N, cache, N);
    else rebuild_root(sk, sk + 3*N);
    SHA256(sk + 2*N, 2*N, pin);
    return CRYPTO_memcmp(pin, expected_pin, sizeof pin) == 0;
}

struct timing { uint64_t restore, sign, check, total; };
static struct timing payment(OQS_SIG *alg, const byte master[32], unsigned slot,
                             const byte *cache, const byte pin[32], const byte pk[2*N],
                             const byte payment_digest[32], byte *signature) {
    byte sk[4*N]; size_t length = 0;
    uint64_t start = cpu_ns();
    require(restore(master, slot, cache, pin, sk), "restored key pin");
    uint64_t ready = cpu_ns();
    require(OQS_SIG_sign(alg, signature, &length, payment_digest, 32, sk) == OQS_SUCCESS, "sign");
    uint64_t signed_at = cpu_ns();
    require(length == 7856 && OQS_SIG_verify(alg, payment_digest, 32, signature, length, pk) == OQS_SUCCESS, "self-verify under enrolled key");
    uint64_t checked = cpu_ns();
    OPENSSL_cleanse(sk, sizeof sk);
    return (struct timing){ready-start, signed_at-ready, checked-signed_at, checked-start};
}

static void print_timing(struct timing t) {
    printf("{\"restore_ns\":%" PRIu64 ",\"sign_ns\":%" PRIu64 ",\"verify_ns\":%" PRIu64 ",\"total_ns\":%" PRIu64 "}", t.restore, t.sign, t.check, t.total);
}

static int cmp_i64(const void *a, const void *b) {
    int64_t x = *(const int64_t *)a, y = *(const int64_t *)b;
    return (x > y) - (x < y);
}

int main(void) {
    int cpu = pin_core();
    OQS_init();
    OQS_SIG *alg = open_slh();
    require(alg->length_secret_key == 64 && alg->length_public_key == 32 && alg->length_signature == 7856, "mechanism sizes");
    for (unsigned i = 0; i < 3; ++i) {
        byte stock_sk[4*N], stock_pk[2*N], root[N];
        require(OQS_SIG_keypair(alg, stock_pk, stock_sk) == OQS_SUCCESS, "native reference keygen");
        rebuild_root(stock_sk, root);
        require(!memcmp(stock_pk, stock_sk + 2*N, 2*N) && !memcmp(root, stock_pk + N, N), "independent native root comparison");
        OPENSSL_cleanse(stock_sk, sizeof stock_sk);
    }
    byte master[32], *signature = malloc(alg->length_signature);
    struct timing runs[SLOTS][2]; int64_t delta[SLOTS];
    require(signature != NULL && RAND_bytes(master, sizeof master) == 1, "initialize panel");
    for (unsigned slot = 0; slot < SLOTS; ++slot) {
        byte enrolled[4*N], pin[32], wrong[N], temp[4*N], message[32];
        derive(master, slot, enrolled);
        rebuild_root(enrolled, enrolled + 3*N);
        SHA256(enrolled + 2*N, 2*N, pin);
        memcpy(wrong, enrolled + 3*N, N); wrong[0] ^= 1;
        require(!restore(master, slot, wrong, pin, temp), "reject changed root");
        require(!restore(master, slot + 1, enrolled + 3*N, pin, temp), "reject wrong slot");
        require(RAND_bytes(message, sizeof message) == 1, "payment digest fixture");
        for (unsigned j = 0; j < 2; ++j) {
            unsigned cached = (slot + j) % 2;
            runs[slot][cached] = payment(alg, master, slot, cached ? enrolled + 3*N : NULL,
                                        pin, enrolled + 2*N, message, signature);
            byte changed[32]; memcpy(changed, message, 32); changed[0] ^= 1;
            require(OQS_SIG_verify(alg, changed, 32, signature, alg->length_signature, enrolled + 2*N) != OQS_SUCCESS, "reject changed payment");
        }
        delta[slot] = (int64_t)runs[slot][0].total - (int64_t)runs[slot][1].total;
        OPENSSL_cleanse(temp, sizeof temp); OPENSSL_cleanse(enrolled, sizeof enrolled);
    }
    qsort(delta, SLOTS, sizeof delta[0], cmp_i64);
    printf("{\"status\":\"PASS\",\"liboqs\":\"%s\",\"mechanism\":\"%s\",\"cpu\":%d,\"reference_roots\":3,\"extra_cache_bytes_per_slot\":16,\"paired_median_total_ns_saved\":%.1f,\"rows\":[", OQS_version(), alg->method_name, cpu, ((double)delta[3] + (double)delta[4])/2);
    for (unsigned slot = 0; slot < SLOTS; ++slot) {
        printf("%s{\"slot\":%u,\"rebuilt\":", slot ? "," : "", slot);
        print_timing(runs[slot][0]); printf(",\"cached\":"); print_timing(runs[slot][1]); printf("}");
    }
    puts("],\"scope\":\"Lost expanded signing state, warm host process. Cache cost is incremental to the shared seed and authenticated key pin. Excludes storage IO, Bitcoin sighash calculation, sibling recovery, funded-output discovery and physical-device measurements.\"}");
    OPENSSL_cleanse(master, sizeof master); free(signature); OQS_SIG_free(alg); OQS_destroy();
    return 0;
}
