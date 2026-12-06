#define _POSIX_C_SOURCE 200809L
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Rebuild only layer 6 of SHA2-128s. The independent signature provider
 * supplies the signed payment. No signature bytes enter the path builder. */
enum { N = 16, H = 9, CHAINS = 35, PATH_B = H*N, SIG_B = 7856,
       ARMS = 4, PAYMENTS = 6, MESSAGE_B = 32 };
typedef unsigned char Byte;
typedef Byte Node[N];
static const unsigned cuts[ARMS] = {H, 6, 3, 0};

typedef struct {
    SHA256_CTX prefix;
    const Byte *secret_seed;
    unsigned leaves;
} Tree;

typedef struct {
    unsigned height;
    unsigned count;
    Node *nodes;
    uint64_t provision_ns;
    uint64_t authenticate_ns;
} Cache;

static void require(int ok, const char *what) {
    if (!ok) { fprintf(stderr, "FAIL %s\n", what); exit(EXIT_FAILURE); }
}

static uint64_t cpu_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread CPU clock");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static void put32(Byte *p, unsigned x) {
    p[0] = (Byte)(x >> 24); p[1] = (Byte)(x >> 16);
    p[2] = (Byte)(x >> 8);  p[3] = (Byte)x;
}

static void tree_init(Tree *t, const Byte *secret_seed, const Byte *public_seed) {
    Byte block[64] = {0};
    memcpy(block, public_seed, N);
    SHA256_Init(&t->prefix);
    SHA256_Update(&t->prefix, block, sizeof block);
    t->secret_seed = secret_seed;
    t->leaves = 0;
}

static void tweak_hash(const Tree *t, const Byte address[22], const Byte *data,
                       size_t size, Node out) {
    Byte digest[SHA256_DIGEST_LENGTH];
    SHA256_CTX ctx = t->prefix;
    SHA256_Update(&ctx, address, 22);
    SHA256_Update(&ctx, data, size);
    SHA256_Final(digest, &ctx);
    memcpy(out, digest, N);
}

static void wots_leaf(Tree *t, unsigned index, Node out) {
    Byte addr[22] = {0};
    Byte endpoints[CHAINS*N];
    addr[0] = 6; /* Top layer, tree address zero. */
    put32(addr + 10, index);
    for (unsigned chain = 0; chain < CHAINS; ++chain) {
        Byte *value = endpoints + chain*N;
        put32(addr + 14, chain);
        addr[9] = 5; /* WOTS_PRF */
        put32(addr + 18, 0);
        tweak_hash(t, addr, t->secret_seed, N, value);
        addr[9] = 0; /* WOTS_HASH */
        for (unsigned step = 0; step < 15; ++step) {
            put32(addr + 18, step);
            tweak_hash(t, addr, value, N, value);
        }
    }
    addr[9] = 1; /* WOTS_PK */
    memset(addr + 14, 0, 8);
    tweak_hash(t, addr, endpoints, sizeof endpoints, out);
    ++t->leaves;
}

/* A cache stores every public node at one height. Fold higher nodes as
 * needed, and regenerate lower nodes only inside the selected subtree. */
static void subtree(Tree *t, const Cache *cache, unsigned height,
                    unsigned index, Node out) {
    if (cache && height == cache->height) {
        require(index < cache->count, "cache index");
        memcpy(out, cache->nodes[index], N);
        return;
    }
    if (height == 0) { wots_leaf(t, index, out); return; }
    Byte children[2*N];
    Byte addr[22] = {0};
    subtree(t, cache, height - 1, 2*index, children);
    subtree(t, cache, height - 1, 2*index + 1, children + N);
    addr[0] = 6;
    addr[9] = 2; /* TREE */
    put32(addr + 14, height);
    put32(addr + 18, index);
    tweak_hash(t, addr, children, sizeof children, out);
}

static int authentic(Tree *t, const Cache *cache, const Byte *public_root) {
    Node root;
    subtree(t, cache, H, 0, root);
    return memcmp(root, public_root, N) == 0;
}

static void provision(Tree *t, Cache *cache, unsigned cut, const Byte *public_root) {
    cache->height = cut;
    if (cut == H) return; /* Baseline keeps no nodes. */
    cache->count = 1u << (H - cut);
    cache->nodes = calloc(cache->count, sizeof(Node));
    require(cache->nodes != NULL, "cache allocation");
    uint64_t start = cpu_ns();
    for (unsigned i = 0; i < cache->count; ++i)
        subtree(t, NULL, cut, i, cache->nodes[i]);
    cache->provision_ns = cpu_ns() - start;
    start = cpu_ns();
    require(authentic(t, cache, public_root), "provisioned cache matches liboqs public root");
    cache->authenticate_ns = cpu_ns() - start;
    cache->nodes[cache->count / 2][0] ^= 1;
    require(!authentic(t, cache, public_root), "reject damaged cache on import");
    cache->nodes[cache->count / 2][0] ^= 1;
}

/* FIPS 205 pure interface with empty context. For SHA2-128s the first
 * MGF1 block contains the full digest. Bytes 21..27 encode the tree
 * index, of which the low 54 bits are used. Layer 6 consumes bits 45..53. */
static unsigned payment_top_index(const Byte *sig, const Byte *pk, const Byte *msg) {
    Byte inner[32], expanded[32];
    const Byte frame[2] = {0, 0}, counter[4] = {0, 0, 0, 0};
    SHA256_CTX h;
    SHA256_Init(&h);
    SHA256_Update(&h, sig, N);
    SHA256_Update(&h, pk, 2*N);
    SHA256_Update(&h, frame, sizeof frame);
    SHA256_Update(&h, msg, MESSAGE_B);
    SHA256_Final(inner, &h);
    SHA256_Init(&h);
    SHA256_Update(&h, sig, N);
    SHA256_Update(&h, pk, N);
    SHA256_Update(&h, inner, sizeof inner);
    SHA256_Update(&h, counter, sizeof counter);
    SHA256_Final(expanded, &h);
    uint64_t tree = 0;
    for (unsigned i = 21; i < 28; ++i) tree = (tree << 8) | expanded[i];
    return (unsigned)((tree >> 45) & 511u);
}

static int compare_ns(const void *p, const void *q) {
    uint64_t a = *(const uint64_t *)p, b = *(const uint64_t *)q;
    return (a > b) - (a < b);
}

static double median_ns(const uint64_t samples[PAYMENTS]) {
    uint64_t sorted[PAYMENTS];
    memcpy(sorted, samples, sizeof sorted);
    qsort(sorted, PAYMENTS, sizeof sorted[0], compare_ns);
    return ((double)sorted[PAYMENTS/2 - 1] + sorted[PAYMENTS/2]) / 2.0;
}

static void run_key(OQS_SIG *alg, unsigned key) {
    Byte pk[2*N], sk[4*N], msg[MESSAGE_B], sig[SIG_B];
    Tree tree;
    Cache caches[ARMS] = {0};
    uint64_t times[ARMS][PAYMENTS];
    require(OQS_SIG_keypair(alg, pk, sk) == OQS_SUCCESS, "keypair");
    require(memcmp(sk + 2*N, pk, sizeof pk) == 0, "public key in expanded secret");
    tree_init(&tree, sk, pk);
    for (unsigned a = 0; a < ARMS; ++a) provision(&tree, &caches[a], cuts[a], pk + N);
    for (unsigned p = 0; p < PAYMENTS; ++p) {
        for (unsigned i = 0; i < sizeof msg; ++i) msg[i] = (Byte)(31*i + 11*p + key);
        size_t sig_size = 0;
        require(OQS_SIG_sign(alg, sig, &sig_size, msg, sizeof msg, sk) == OQS_SUCCESS, "sign");
        require(sig_size == SIG_B, "signature length");
        require(OQS_SIG_verify(alg, msg, sizeof msg, sig, sig_size, pk) == OQS_SUCCESS, "original payment");
        unsigned index = payment_top_index(sig, pk, msg);
        Byte original_path[PATH_B];
        Byte *suffix = sig + sig_size - PATH_B;
        memcpy(original_path, suffix, PATH_B);
        for (unsigned j = 0; j < ARMS; ++j) {
            unsigned a = (j + p + key) % ARMS;
            const Cache *cache = caches[a].nodes ? &caches[a] : NULL;
            tree.leaves = 0;
            Byte path[PATH_B];
            uint64_t start = cpu_ns();
            for (unsigned h = 0; h < H; ++h)
                subtree(&tree, cache, h, (index >> h) ^ 1u, path + h*N);
            times[a][p] = cpu_ns() - start;
            require(tree.leaves == (1u << cuts[a]) - 1, "regenerated leaf count");
            require(memcmp(path, original_path, PATH_B) == 0, "byte-exact native authentication path");
            memcpy(suffix, path, PATH_B);
            require(OQS_SIG_verify(alg, msg, sizeof msg, sig, sig_size, pk) == OQS_SUCCESS, "rebuilt payment");
            printf("{\"key\":%u,\"payment\":%u,\"top_index\":%u,\"cache_B\":%u,\"leaves\":%u,\"path_cpu_ns\":%" PRIu64 "}\n", key, p, index, caches[a].count*N, tree.leaves, times[a][p]);
        }
        suffix[0] ^= 1;
        require(OQS_SIG_verify(alg, msg, sizeof msg, sig, sig_size, pk) != OQS_SUCCESS, "reject altered path");
    }
    double baseline = median_ns(times[0]);
    for (unsigned a = 0; a < ARMS; ++a) {
        double path = median_ns(times[a]);
        unsigned faster = 0;
        for (unsigned p = 0; p < PAYMENTS; ++p) faster += times[a][p] < times[0][p];
        printf("{\"key\":%u,\"cache_B\":%u,\"provision_ns\":%" PRIu64 ",\"import_check_ns\":%" PRIu64 ",\"median_top_path_us\":%.3f,\"paired_faster\":%u,\"modeled_payments_to_repay_one_setup_and_import\":", key, caches[a].count*N, caches[a].provision_ns, caches[a].authenticate_ns, path/1000.0, faster);
        if (a && baseline > path) {
            double cost = (double)caches[a].provision_ns + caches[a].authenticate_ns;
            double saving = baseline - path;
            uint64_t payments = (uint64_t)(cost / saving);
            if (payments * saving < cost) ++payments;
            printf("%" PRIu64, payments);
        } else { fputs("null", stdout); }
        puts("}");
        free(caches[a].nodes);
    }
    OQS_MEM_cleanse(sk, sizeof sk);
}

int main(void) {
    OQS_init();
    OQS_SIG *alg = OQS_SIG_new("SLH_DSA_PURE_SHA2_128S");
    if (!alg) alg = OQS_SIG_new("SLH-DSA-SHA2-128s");
    require(alg != NULL, "pure SHA2-128s provider");
    require(alg->length_public_key == 2*N && alg->length_secret_key == 4*N && alg->length_signature == SIG_B, "provider layout");
    printf("{\"liboqs\":\"%s\",\"scheme\":\"%s\"}\n", OQS_version(), alg->method_name);
    for (unsigned k = 0; k < 2; ++k) run_key(alg, k);
    OQS_SIG_free(alg);
    OQS_destroy();
    puts("{\"status\":\"PASS\",\"reconstructed_signatures_verified\":48,\"damaged_cache_imports_rejected\":6,\"altered_payments_rejected\":12,\"scope\":\"Native top authentication path only. Cache bytes count persisted node payload. Setup and one import are timed separately. Flash I/O, whole-signer latency, peak RAM and device leakage are unmeasured.\"}");
    return 0;
}
