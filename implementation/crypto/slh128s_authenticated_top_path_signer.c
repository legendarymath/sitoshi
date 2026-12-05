/* Measure authenticated public path assistance for the top XMSS tree of
 * pure SLH-DSA-SHA2-128s. The host owns the cache. The signer owns its seed,
 * funded root, message-derived address and locally computed lower-tree root.
 * Compile with the verify_cmd. No private material or signatures are logged. */
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <ctype.h>
#include <inttypes.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define H 9
#define LEAVES (1u << H)
#define WOTS 35
#define SIG_BYTES 7856
#define PAYMENTS 4

typedef unsigned char Node[16];
typedef struct { Node wots[WOTS]; Node path[H]; } Tail;
typedef struct { Node nodes[2 * LEAVES - 2]; } HostCache;
typedef struct { SHA256_CTX seeded; Node secret_seed; Node public_root; } Signer;
_Static_assert(sizeof(Tail) == 704, "SLH-DSA top-layer encoding");
_Static_assert(sizeof(HostCache) == 16352, "host cache excludes the root");

static void require(int success, const char *message) {
    if (!success) { fprintf(stderr, "FAIL %s\n", message); exit(1); }
}
static uint64_t cpu_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
static int pin_cpu(void) {
    cpu_set_t mask;
    require(sched_getaffinity(0, sizeof(mask), &mask) == 0, "get affinity");
    int cpu = 0;
    while (cpu < CPU_SETSIZE && !CPU_ISSET(cpu, &mask)) ++cpu;
    require(cpu < CPU_SETSIZE, "empty CPU set");
    CPU_ZERO(&mask); CPU_SET(cpu, &mask);
    require(sched_setaffinity(0, sizeof(mask), &mask) == 0, "pin CPU");
    return cpu;
}
static const char *algorithm(void) {
    for (int i = 0; i < OQS_SIG_alg_count(); ++i) {
        const char *name = OQS_SIG_alg_identifier((size_t)i);
        if (!name || !OQS_SIG_alg_is_enabled(name)) continue;
        char normalized[160]; size_t n = 0;
        for (const unsigned char *p = (const unsigned char *)name; *p && n + 1 < sizeof(normalized); ++p)
            if (isalnum(*p)) normalized[n++] = (char)tolower(*p);
        normalized[n] = 0;
        if (!strcmp(normalized, "slhdsapuresha2128s") || !strcmp(normalized, "slhdsasha2128s")) return name;
    }
    return NULL;
}
static void init_signer(Signer *s, const unsigned char sk[64], const unsigned char pk[32]) {
    unsigned char prefix[64] = {0};
    require(!memcmp(sk + 32, pk, 32), "public half of secret key");
    memcpy(s->secret_seed, sk, 16); memcpy(s->public_root, pk + 16, 16);
    memcpy(prefix, pk, 16);
    SHA256_Init(&s->seeded); SHA256_Update(&s->seeded, prefix, sizeof(prefix));
}
static void be32(unsigned char *p, unsigned v) {
    p[0] = (unsigned char)(v >> 24); p[1] = (unsigned char)(v >> 16);
    p[2] = (unsigned char)(v >> 8); p[3] = (unsigned char)v;
}
/* FIPS 205 compressed SHA2 address. */
static void addressed(const Signer *s, unsigned layer, uint64_t tree, unsigned type,
                      unsigned keypair, unsigned height, unsigned index,
                      const void *input, size_t len, Node out) {
    unsigned char a[22] = {0}, digest[32];
    a[0] = (unsigned char)layer;
    for (unsigned i = 0; i < 8; ++i) a[8-i] = (unsigned char)(tree >> (8*i));
    a[9] = (unsigned char)type;
    be32(a + 10, keypair); be32(a + 14, height); be32(a + 18, index);
    SHA256_CTX c = s->seeded;
    SHA256_Update(&c, a, sizeof(a)); SHA256_Update(&c, input, len);
    SHA256_Final(digest, &c); memcpy(out, digest, 16);
}
static void digits(const Node root, unsigned out[WOTS]) {
    unsigned sum = 0;
    for (unsigned i = 0; i < 16; ++i) {
        out[2*i] = root[i] >> 4; out[2*i+1] = root[i] & 15;
        sum += 30 - out[2*i] - out[2*i+1];
    }
    out[32] = sum >> 8; out[33] = (sum >> 4) & 15; out[34] = sum & 15;
}
/* Compute one WOTS+ public leaf. At the target leaf, capture its standard
 * signature on the locally derived lower root along the same chain walks. */
static void leaf(const Signer *s, unsigned layer, uint64_t tree, unsigned idx,
                 const unsigned *digit, Node *signature, Node out) {
    Node ends[WOTS];
    for (unsigned chain = 0; chain < WOTS; ++chain) {
        Node x;
        addressed(s, layer, tree, 5, idx, chain, 0, s->secret_seed, 16, x);
        for (unsigned step = 0; ; ++step) {
            if (signature && step == digit[chain]) memcpy(signature[chain], x, 16);
            if (step == 15) break;
            addressed(s, layer, tree, 0, idx, chain, step, x, 16, x);
        }
        memcpy(ends[chain], x, 16);
    }
    addressed(s, layer, tree, 1, idx, 0, 0, ends, sizeof(ends), out);
}
static void parent(const Signer *s, unsigned layer, uint64_t tree, unsigned height,
                   unsigned idx, const Node left, const Node right, Node out) {
    Node pair[2]; memcpy(pair[0], left, 16); memcpy(pair[1], right, 16);
    addressed(s, layer, tree, 2, 0, height, idx, pair, sizeof(pair), out);
}
/* Bounded-stack tree traversal. The offline cache builder supplies cache.
 * An unassisted signer supplies tail and retains only its authentication path. */
static void tree_root(const Signer *s, unsigned layer, uint64_t tree, unsigned target,
                      const unsigned *digit, Tail *tail, HostCache *cache, Node root) {
    Node stack[H];
    for (unsigned i = 0; i < LEAVES; ++i) {
        Node x; unsigned pos = i;
        leaf(s, layer, tree, i, digit, tail && i == target ? tail->wots : NULL, x);
        for (unsigned h = 0; ; ++h) {
            if (h == H) { memcpy(root, x, 16); break; }
            if (cache) memcpy(cache->nodes[(LEAVES >> h) + pos - 2], x, 16);
            if (tail && pos == ((target >> h) ^ 1u)) memcpy(tail->path[h], x, 16);
            if (!(pos & 1u)) { memcpy(stack[h], x, 16); break; }
            pos >>= 1;
            parent(s, layer, tree, h + 1, pos, stack[h], x, x);
        }
    }
}
static void host_path(const HostCache *cache, unsigned target, Node path[H]) {
    for (unsigned h = 0; h < H; ++h) {
        unsigned sibling = (target >> h) ^ 1u;
        memcpy(path[h], cache->nodes[(LEAVES >> h) + sibling - 2], 16);
    }
}
/* Snapshot the untrusted bytes once. Publish only the exact path checked. */
static int assisted(const Signer *s, unsigned target, const unsigned digit[WOTS],
                    const Node supplied[H], Tail *released) {
    if (target >= LEAVES) return 0;
    Tail staged; Node x;
    memcpy(staged.path, supplied, sizeof(staged.path));
    leaf(s, 6, 0, target, digit, staged.wots, x);
    unsigned pos = target;
    for (unsigned h = 0; h < H; ++h) {
        if (pos & 1u) parent(s, 6, 0, h + 1, pos >> 1, staged.path[h], x, x);
        else parent(s, 6, 0, h + 1, pos >> 1, x, staged.path[h], x);
        pos >>= 1;
    }
    if (memcmp(x, s->public_root, 16)) return 0;
    memcpy(released, &staged, sizeof(staged)); return 1;
}
static int unassisted(const Signer *s, unsigned target, const unsigned digit[WOTS], Tail *released) {
    Tail staged; Node root;
    tree_root(s, 6, 0, target, digit, &staged, NULL, root);
    if (memcmp(root, s->public_root, 16)) return 0;
    memcpy(released, &staged, sizeof(staged)); return 1;
}
/* Pure SLH-DSA, empty context, 32-byte payment digest. The first 21 H_msg
 * bytes select FORS indices. The next seven contain the 54-bit tree address. */
static unsigned top_index(const unsigned char pk[32], const Node randomizer,
                          const unsigned char message[32]) {
    unsigned char inner[32], expanded[32], frame[2] = {0}, counter[4] = {0};
    SHA256_CTX c; SHA256_Init(&c); SHA256_Update(&c, randomizer, 16);
    SHA256_Update(&c, pk, 32); SHA256_Update(&c, frame, 2); SHA256_Update(&c, message, 32);
    SHA256_Final(inner, &c); SHA256_Init(&c); SHA256_Update(&c, randomizer, 16);
    SHA256_Update(&c, pk, 16); SHA256_Update(&c, inner, 32); SHA256_Update(&c, counter, 4);
    SHA256_Final(expanded, &c);
    uint64_t tree = 0;
    for (unsigned i = 21; i < 28; ++i) tree = (tree << 8) | expanded[i];
    return (unsigned)((tree >> 45) & 511u);
}
static void reject_unreleased(const Signer *s, unsigned idx, const unsigned *digit, const Node path[H]) {
    Tail output, sentinel; memset(&sentinel, 0xa5, sizeof(sentinel)); output = sentinel;
    require(!assisted(s, idx, digit, path, &output), "bad path accepted");
    require(!memcmp(&output, &sentinel, sizeof(output)), "tail released on bad path");
}
int main(void) {
    int cpu = pin_cpu(); OQS_init(); const char *name = algorithm();
    require(name != NULL, "pure SLH-DSA-SHA2-128s unavailable");
    OQS_SIG *alg = OQS_SIG_new(name);
    require(alg && alg->length_public_key == 32 && alg->length_secret_key == 64 &&
            alg->length_signature == SIG_BYTES, "algorithm dimensions");
    Signer wallets[2]; HostCache caches[2]; unsigned char pk[2][32], sk[2][64];
    uint64_t build_ns[2];
    for (unsigned k = 0; k < 2; ++k) {
        require(OQS_SIG_keypair(alg, pk[k], sk[k]) == OQS_SUCCESS, "key generation");
        init_signer(&wallets[k], sk[k], pk[k]); Node root;
        uint64_t start = cpu_ns(); tree_root(&wallets[k], 6, 0, 0, NULL, NULL, &caches[k], root);
        build_ns[k] = cpu_ns() - start;
        require(!memcmp(root, pk[k] + 16, 16), "cache builder disagrees with liboqs public root");
    }
    unsigned passed = 0, rejected = 0;
    for (unsigned k = 0; k < 2; ++k) for (unsigned m = 0; m < PAYMENTS; ++m) {
        unsigned char sig[SIG_BYTES], msg[32]; size_t len = 0;
        for (unsigned i = 0; i < sizeof(msg); ++i) msg[i] = (unsigned char)(47*k + 29*m + 7*i);
        require(OQS_SIG_sign(alg, sig, &len, msg, sizeof(msg), sk[k]) == OQS_SUCCESS && len == sizeof(sig), "stock sign");
        require(OQS_SIG_verify(alg, msg, sizeof(msg), sig, len, pk[k]) == OQS_SUCCESS, "stock control");
        unsigned idx = top_index(pk[k], sig, msg), digit[WOTS]; Node lower_root;
        tree_root(&wallets[k], 5, idx, 0, NULL, NULL, NULL, lower_root); digits(lower_root, digit);
        Node path[H]; host_path(&caches[k], idx, path);
        Tail direct, cached; uint64_t time_ns[2];
        for (unsigned j = 0; j < 2; ++j) {
            unsigned mode = (k + m + j) & 1u; uint64_t start = cpu_ns();
            int ok = mode ? assisted(&wallets[k], idx, digit, path, &cached)
                          : unassisted(&wallets[k], idx, digit, &direct);
            time_ns[mode] = cpu_ns() - start; require(ok, "valid top-layer operation");
        }
        size_t offset = len - sizeof(Tail);
        require(!memcmp(&direct, &cached, sizeof(Tail)) && !memcmp(sig + offset, &cached, sizeof(Tail)), "top signature bytes differ");
        memcpy(sig + offset, &cached, sizeof(Tail));
        require(OQS_SIG_verify(alg, msg, sizeof(msg), sig, len, pk[k]) == OQS_SUCCESS, "assembled signature");
        for (unsigned h = 0; h < H; ++h) {
            path[h][0] ^= 1; reject_unreleased(&wallets[k], idx, digit, path); path[h][0] ^= 1;
            size_t off = offset + sizeof(cached.wots) + 16*h;
            sig[off] ^= 1;
            require(OQS_SIG_verify(alg, msg, sizeof(msg), sig, len, pk[k]) != OQS_SUCCESS, "liboqs corruption control");
            sig[off] ^= 1; ++rejected;
        }
        host_path(&caches[k ^ 1u], idx, path); reject_unreleased(&wallets[k], idx, digit, path); ++rejected; ++passed;
        printf("{\"wallet\":%u,\"payment\":%u,\"top_leaf\":%u,\"direct_top_cpu_ns\":%" PRIu64 ",\"assisted_top_cpu_ns\":%" PRIu64 ",\"first_mode\":\"%s\"}\n", k, m, idx, time_ns[0], time_ns[1], ((k+m)&1u) ? "assisted" : "direct");
    }
    printf("{\"status\":\"PASS\",\"algorithm\":\"%s\",\"liboqs\":\"%s\",\"cpu\":%d,\"verified\":%u,\"bad_paths_withheld\":%u,\"host_cache_bytes_per_key\":%zu,\"path_bytes\":%zu,\"signature_bytes\":%d,\"cache_build_cpu_ns\":[%" PRIu64 ",%" PRIu64 "],\"scope\":\"Top-layer host CPU only. Host path retrieval, transport, lower layers, physical device RAM and leakage are outside the timed comparison.\"}\n", name, OQS_version(), cpu, passed, rejected, sizeof(HostCache), sizeof(((Tail *)0)->path), SIG_BYTES, build_ns[0], build_ns[1]);
    OQS_MEM_cleanse(sk, sizeof(sk)); OQS_MEM_cleanse(wallets, sizeof(wallets)); OQS_SIG_free(alg); OQS_destroy(); return 0;
}
