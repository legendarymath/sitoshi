#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <openssl/crypto.h>
#include <openssl/sha.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* FIPS 205 SHA2-128s. Capture the height-3 nodes as the height-9
 * top tree is built. A cut is an optional public wallet artifact. */
enum { N = 16, CHAINS = 35, HEIGHT = 9, TOP_LAYER = 6, CUT_HEIGHT = 3,
       CUT_COUNT = 64, LEAVES = 512, SIG_BYTES = 7856, ROUNDS = 6 };
typedef unsigned char Node[N];
typedef struct { unsigned leaves, parents, saved; } Work;
typedef enum { ROOT_ONLY, SEPARATE, FUSED } Mode;

static void require(int ok, const char *reason) {
    if (!ok) { fprintf(stderr, "FAIL: %s\n", reason); exit(1); }
}

static int pin_cpu(void) {
    cpu_set_t allowed, one;
    require(sched_getaffinity(0, sizeof allowed, &allowed) == 0, "read CPU affinity");
    for (int i = 0; i < CPU_SETSIZE; ++i) {
        if (!CPU_ISSET(i, &allowed)) continue;
        CPU_ZERO(&one); CPU_SET(i, &one);
        require(sched_setaffinity(0, sizeof one, &one) == 0, "pin CPU");
        return i;
    }
    require(0, "empty CPU set"); return -1;
}

static int64_t cpu_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return (int64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static void be32(unsigned char *p, uint32_t x) {
    p[0] = (unsigned char)(x >> 24); p[1] = (unsigned char)(x >> 16);
    p[2] = (unsigned char)(x >> 8); p[3] = (unsigned char)x;
}

static SHA256_CTX public_prefix(const unsigned char *pk_seed) {
    unsigned char block[64] = {0};
    SHA256_CTX ctx;
    memcpy(block, pk_seed, N); SHA256_Init(&ctx); SHA256_Update(&ctx, block, sizeof block);
    return ctx;
}

/* In the top layer the tree address is zero. All remaining ADRSc fields
 * are explicitly set for each call, including the cleared type-specific fields. */
static void addressed_hash(const SHA256_CTX *prefix, unsigned type, unsigned keypair,
                           unsigned field1, unsigned field2, const void *msg,
                           size_t size, Node result) {
    unsigned char addr[22] = {0}, full[32];
    SHA256_CTX ctx = *prefix;
    addr[0] = TOP_LAYER; addr[9] = (unsigned char)type;
    be32(addr + 10, keypair); be32(addr + 14, field1); be32(addr + 18, field2);
    SHA256_Update(&ctx, addr, sizeof addr); SHA256_Update(&ctx, msg, size);
    SHA256_Final(full, &ctx); memcpy(result, full, N);
}

static void wots_leaf(const SHA256_CTX *prefix, const unsigned char *sk_seed,
                      unsigned leaf, Node out) {
    Node tips[CHAINS];
    for (unsigned chain = 0; chain < CHAINS; ++chain) {
        addressed_hash(prefix, 5, leaf, chain, 0, sk_seed, N, tips[chain]);
        for (unsigned j = 0; j < 15; ++j)
            addressed_hash(prefix, 0, leaf, chain, j, tips[chain], N, tips[chain]);
    }
    addressed_hash(prefix, 1, leaf, 0, 0, tips, sizeof tips, out);
}

static void parent(const SHA256_CTX *prefix, unsigned height, unsigned index,
                   const Node left, const Node right, Node out) {
    unsigned char pair[2 * N];
    memcpy(pair, left, N); memcpy(pair + N, right, N);
    addressed_hash(prefix, 2, 0, height, index, pair, sizeof pair, out);
}

static void derive_root(const SHA256_CTX *prefix, const unsigned char *sk_seed,
                        Node *cut, Node root, Work *work) {
    Node stack[HEIGHT + 1], cur;
    for (unsigned leaf = 0; leaf < LEAVES; ++leaf) {
        unsigned index = leaf, height = 0;
        wots_leaf(prefix, sk_seed, leaf, cur); ++work->leaves;
        for (;;) {
            if (cut && height == CUT_HEIGHT) {
                memcpy(cut[index], cur, N); ++work->saved;
            }
            if ((index & 1u) == 0) break;
            index >>= 1;
            parent(prefix, height + 1, index, stack[height], cur, cur);
            ++height; ++work->parents;
        }
        memcpy(stack[height], cur, N);
    }
    memcpy(root, stack[HEIGHT], N);
}

/* Given a public cut and the top leaf index, recover the six upper siblings
 * in wire order and authenticate the cut against the wallet's public root. */
static void open_cut(const SHA256_CTX *prefix, const Node *cut, unsigned leaf,
                     Node path[HEIGHT - CUT_HEIGHT], Node root) {
    Node level[CUT_COUNT];
    unsigned width = CUT_COUNT, index = leaf >> CUT_HEIGHT;
    memcpy(level, cut, sizeof level);
    for (unsigned h = CUT_HEIGHT; h < HEIGHT; ++h) {
        memcpy(path[h - CUT_HEIGHT], level[index ^ 1u], N);
        width >>= 1; index >>= 1;
        for (unsigned j = 0; j < width; ++j)
            parent(prefix, h + 1, j, level[2*j], level[2*j + 1], level[j]);
    }
    memcpy(root, level[0], N);
}

/* Pure SLH-DSA with an empty context. The 30-byte H_msg output occupies
 * one MGF1 block. Its seven-byte tree field starts after 21 FORS bytes. */
static unsigned signature_top_leaf(const unsigned char *sig, const unsigned char *pk,
                                   const unsigned char *message, size_t len) {
    const unsigned char domain[2] = {0, 0}, counter[4] = {0};
    unsigned char inner[32], mask[32];
    SHA256_CTX h;
    SHA256_Init(&h); SHA256_Update(&h, sig, N); SHA256_Update(&h, pk, 2*N);
    SHA256_Update(&h, domain, sizeof domain); SHA256_Update(&h, message, len);
    SHA256_Final(inner, &h);
    SHA256_Init(&h); SHA256_Update(&h, sig, N); SHA256_Update(&h, pk, N);
    SHA256_Update(&h, inner, sizeof inner); SHA256_Update(&h, counter, sizeof counter);
    SHA256_Final(mask, &h);
    uint64_t tree = 0;
    for (unsigned i = 21; i < 28; ++i) tree = (tree << 8) | mask[i];
    return (unsigned)((tree >> 45) & 511u);
}

static void check_payment(OQS_SIG *alg, const unsigned char *sk, const unsigned char *pk,
                          const Node *cut, const SHA256_CTX *prefix, unsigned payment) {
    unsigned char msg[32], sig[SIG_BYTES];
    Node path[HEIGHT - CUT_HEIGHT], root;
    size_t len = 0;
    memset(msg, 0, sizeof msg); be32(msg + 28, payment);
    require(OQS_SIG_sign(alg, sig, &len, msg, sizeof msg, sk) == OQS_SUCCESS &&
            len == sizeof sig, "native signature length");
    require(OQS_SIG_verify(alg, msg, sizeof msg, sig, len, pk) == OQS_SUCCESS, "original signature");
    unsigned leaf = signature_top_leaf(sig, pk, msg, sizeof msg);
    open_cut(prefix, cut, leaf, path, root);
    require(memcmp(root, pk + N, N) == 0, "imported cut root");
    require(memcmp(sig + len - sizeof path, path, sizeof path) == 0, "native payment path");
    memcpy(sig + len - sizeof path, path, sizeof path);
    require(OQS_SIG_verify(alg, msg, sizeof msg, sig, len, pk) == OQS_SUCCESS, "rebuilt signature");
    sig[len - 1] ^= 1;
    require(OQS_SIG_verify(alg, msg, sizeof msg, sig, len, pk) != OQS_SUCCESS, "altered path accepted");
}

static int64_t measure(Mode mode, const SHA256_CTX *prefix, const unsigned char *sk,
                       const unsigned char *pk, Node *cut) {
    Node first, second;
    Work work = {0};
    const int64_t start = cpu_ns();
    derive_root(prefix, sk, mode == FUSED ? cut : NULL, first, &work);
    if (mode == SEPARATE) derive_root(prefix, sk, cut, second, &work);
    const int64_t elapsed = cpu_ns() - start;
    unsigned passes = mode == SEPARATE ? 2u : 1u;
    require(work.leaves == LEAVES * passes && work.parents == (LEAVES-1) * passes,
            "tree operation count");
    require(work.saved == (mode == ROOT_ONLY ? 0u : CUT_COUNT), "cut node count");
    require(memcmp(first, pk + N, N) == 0, "root differs from independent liboqs keygen");
    if (mode == SEPARATE) require(memcmp(first, second, N) == 0, "rebuilt root");
    return elapsed;
}

static double median_ms(const int64_t values[ROUNDS]) {
    int64_t a[ROUNDS]; memcpy(a, values, sizeof a);
    for (unsigned i = 1; i < ROUNDS; ++i) {
        int64_t v = a[i]; unsigned j = i;
        while (j && a[j-1] > v) { a[j] = a[j-1]; --j; }
        a[j] = v;
    }
    return (a[2] + a[3]) / 2000000.0;
}

int main(void) {
    static const Mode orders[ROUNDS][3] = {
        {ROOT_ONLY, SEPARATE, FUSED}, {FUSED, SEPARATE, ROOT_ONLY},
        {SEPARATE, FUSED, ROOT_ONLY}, {ROOT_ONLY, FUSED, SEPARATE},
        {FUSED, ROOT_ONLY, SEPARATE}, {SEPARATE, ROOT_ONLY, FUSED}
    };
    int cpu = pin_cpu(); OQS_init();
    OQS_SIG *alg = OQS_SIG_new("SLH_DSA_PURE_SHA2_128S");
    if (!alg) alg = OQS_SIG_new("SLH-DSA-SHA2-128s");
    require(alg && alg->length_secret_key == 64 && alg->length_public_key == 32 &&
            alg->length_signature == SIG_BYTES, "pure SHA2-128s implementation");
    printf("{\"scheme\":\"%s\",\"oqs\":\"%s\",\"openssl\":\"%s\",\"cpu\":%d}\n",
           alg->method_name, OQS_version(), OpenSSL_version(OPENSSL_VERSION), cpu);
    for (unsigned key = 0; key < 3; ++key) {
        unsigned char sk[64], pk[32]; Node separate[CUT_COUNT], fused[CUT_COUNT];
        int64_t extra[ROUNDS], saved[ROUNDS];
        require(OQS_SIG_keypair(alg, pk, sk) == OQS_SUCCESS, "native fresh keygen");
        require(memcmp(sk + 2*N, pk, 2*N) == 0, "native key layout");
        SHA256_CTX prefix = public_prefix(pk);
        /* Warm both paths and initialize the public buffers before timing. */
        (void)measure(ROOT_ONLY, &prefix, sk, pk, NULL);
        (void)measure(FUSED, &prefix, sk, pk, fused);
        memset(separate, 0, sizeof separate);
        for (unsigned r = 0; r < ROUNDS; ++r) {
            int64_t t[3]; unsigned order = (r + 2*key) % ROUNDS;
            for (unsigned slot = 0; slot < 3; ++slot) {
                Mode m = orders[order][slot];
                t[m] = measure(m, &prefix, sk, pk, m == SEPARATE ? separate : fused);
            }
            require(memcmp(separate, fused, sizeof fused) == 0, "public cut mismatch");
            extra[r] = t[FUSED] - t[ROOT_ONLY]; saved[r] = t[SEPARATE] - t[FUSED];
            printf("{\"key\":%u,\"order\":%u,\"root_ns\":%lld,\"separate_ns\":%lld,\"fused_ns\":%lld}\n",
                   key, order, (long long)t[0], (long long)t[1], (long long)t[2]);
        }
        for (unsigned p = 0; p < 2; ++p) check_payment(alg, sk, pk, fused, &prefix, 2*key+p);
        Node path[HEIGHT - CUT_HEIGHT], root;
        for (unsigned i = 0; i < CUT_COUNT; ++i) {
            fused[i][0] ^= 1; open_cut(&prefix, fused, i << CUT_HEIGHT, path, root);
            require(memcmp(root, pk+N, N) != 0, "damaged cache authenticated"); fused[i][0] ^= 1;
        }
        printf("{\"key\":%u,\"median_paired_capture_overhead_ms\":%.6f,\"median_paired_provisioning_saving_ms\":%.6f}\n",
               key, median_ms(extra), median_ms(saved));
        OQS_MEM_cleanse(sk, sizeof sk);
    }
    OQS_SIG_free(alg); OQS_destroy();
    puts("{\"status\":\"PASS\",\"fresh_keys\":3,\"native_payment_paths\":6,\"damaged_cache_imports_rejected\":192,\"public_cache_bytes_per_key\":1024,\"scope\":\"Same-seed root derivation on one host CPU. Timing excludes seed generation, flash persistence, import, and first-payment signing. Hardware-wallet latency and leakage remain open.\"}");
    return 0;
}
