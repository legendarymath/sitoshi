/* Paired full-signing experiment for pure SLH-DSA-SHA2-128s.
 * Experimental host implementation. All keys are ephemeral benchmark keys.
 * Both arms implement the same signer and receive identical optional randomness.
 * Only public nodes of the top XMSS tree may come from the cache. */
#define _GNU_SOURCE
#define OPENSSL_SUPPRESS_DEPRECATED
#include <oqs/oqs.h>
#include <openssl/crypto.h>
#include <openssl/hmac.h>
#include <openssl/rand.h>
#include <openssl/sha.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { N = 16, HEIGHT = 9, LAYERS = 7, CHAINS = 35, FORS_A = 12, FORS_K = 14,
       CUT = 3, SIG_BYTES = 7856, PAYMENTS = 8 };
enum { WOTS_HASH, WOTS_PK, XMSS_TREE, FORS_TREE, FORS_ROOTS, WOTS_PRF, FORS_PRF };
typedef struct { unsigned char b[N]; } Node;
typedef struct { Node nodes[1 << (HEIGHT - CUT)]; } Cache;
typedef struct { unsigned char sk[64]; SHA256_CTX seeded; } Signer;
_Static_assert(sizeof(Cache) == 1024, "public payload size");
_Static_assert(N * (1 + FORS_K * (1 + FORS_A) + LAYERS * (CHAINS + HEIGHT)) == SIG_BYTES, "signature layout");

static void need(int ok, const char *what) {
    if (!ok) { fprintf(stderr, "FAIL: %s\n", what); exit(1); }
}
static long long cpu_ns(void) {
    struct timespec t;
    need(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread CPU clock");
    return 1000000000LL * t.tv_sec + t.tv_nsec;
}
static void put32(unsigned char *p, uint32_t v) {
    for (int i = 3; i >= 0; --i) { p[i] = (unsigned char)v; v >>= 8; }
}
/* SHA2 compressed address. x and y are the final two address words. */
static Node hash_at(const Signer *s, int layer, uint64_t tree, int type,
                    unsigned kp, unsigned x, unsigned y, const void *data, size_t len) {
    unsigned char addr[22] = {0}, digest[32];
    addr[0] = (unsigned char)layer;
    for (int i = 8; i >= 1; --i) { addr[i] = (unsigned char)tree; tree >>= 8; }
    addr[9] = (unsigned char)type;
    put32(addr + 10, kp); put32(addr + 14, x); put32(addr + 18, y);
    SHA256_CTX ctx = s->seeded;
    SHA256_Update(&ctx, addr, sizeof(addr)); SHA256_Update(&ctx, data, len);
    SHA256_Final(digest, &ctx);
    Node out; memcpy(out.b, digest, N); return out;
}
static Node parent(const Signer *s, int l, uint64_t t, int type, unsigned kp,
                   int height, unsigned idx, Node left, Node right) {
    Node pair[2] = {left, right};
    return hash_at(s, l, t, type, kp, height, idx, pair, sizeof(pair));
}
static Node ascend(const Signer *s, int l, uint64_t t, int type, unsigned kp,
                   int h, unsigned idx, Node child, Node sibling) {
    if (idx & 1) return parent(s, l, t, type, kp, h + 1, idx >> 1, sibling, child);
    return parent(s, l, t, type, kp, h + 1, idx >> 1, child, sibling);
}
/* With root requested, finish each chain and compress its endpoints. With only
 * a signature requested, stop each chain as soon as its digit is reached. */
static void wots(const Signer *s, int l, uint64_t t, unsigned kp,
                 const Node *message, unsigned char *sig, Node *root) {
    unsigned digits[CHAINS] = {0};
    if (sig) {
        unsigned sum = 0;
        for (int i = 0; i < N; ++i) {
            digits[2*i] = message->b[i] >> 4; digits[2*i+1] = message->b[i] & 15;
            sum += 30 - digits[2*i] - digits[2*i+1];
        }
        digits[32] = sum >> 8; digits[33] = (sum >> 4) & 15; digits[34] = sum & 15;
    }
    Node ends[CHAINS];
    for (unsigned c = 0; c < CHAINS; ++c) {
        Node v = hash_at(s, l, t, WOTS_PRF, kp, c, 0, s->sk, N);
        unsigned stop = root ? 15 : digits[c];
        for (unsigned j = 0; ; ++j) {
            if (sig && j == digits[c]) memcpy(sig + N*c, v.b, N);
            if (j == stop) break;
            v = hash_at(s, l, t, WOTS_HASH, kp, c, j, v.b, N);
        }
        if (root) ends[c] = v;
    }
    if (root) *root = hash_at(s, l, t, WOTS_PK, kp, 0, 0, ends, sizeof(ends));
}
static Node xm_node(const Signer *s, int l, uint64_t t, int h, unsigned idx, const Cache *cache) {
    if (cache && h == CUT) {
        need(l == LAYERS-1 && t == 0 && idx < sizeof(cache->nodes)/sizeof(Node), "cache address");
        return cache->nodes[idx];
    }
    if (!h) { Node leaf; wots(s, l, t, idx, NULL, NULL, &leaf); return leaf; }
    Node left = xm_node(s, l, t, h-1, 2*idx, cache);
    Node right = xm_node(s, l, t, h-1, 2*idx+1, cache);
    return parent(s, l, t, XMSS_TREE, 0, h, idx, left, right);
}
static Node fors_node(const Signer *s, uint64_t t, unsigned kp, int h, unsigned idx) {
    if (!h) {
        Node secret = hash_at(s, 0, t, FORS_PRF, kp, 0, idx, s->sk, N);
        return hash_at(s, 0, t, FORS_TREE, kp, 0, idx, secret.b, N);
    }
    Node left = fors_node(s, t, kp, h-1, 2*idx);
    Node right = fors_node(s, t, kp, h-1, 2*idx+1);
    return parent(s, 0, t, FORS_TREE, kp, h, idx, left, right);
}
static Node fors_sign(const Signer *s, const unsigned char md[21], uint64_t t,
                      unsigned kp, unsigned char *out) {
    Node roots[FORS_K];
    for (unsigned k = 0; k < FORS_K; ++k) {
        unsigned selected = 0;
        for (int b = 0; b < FORS_A; ++b) {
            unsigned bit = k*FORS_A + b;
            selected = 2*selected + ((md[bit/8] >> (7-bit%8)) & 1);
        }
        unsigned idx = (k << FORS_A) + selected;
        Node secret = hash_at(s, 0, t, FORS_PRF, kp, 0, idx, s->sk, N);
        memcpy(out, secret.b, N); out += N;
        Node v = hash_at(s, 0, t, FORS_TREE, kp, 0, idx, secret.b, N);
        for (int h = 0; h < FORS_A; ++h) {
            Node sib = fors_node(s, t, kp, h, idx ^ 1);
            memcpy(out, sib.b, N); out += N;
            v = ascend(s, 0, t, FORS_TREE, kp, h, idx, v, sib); idx >>= 1;
        }
        roots[k] = v;
    }
    return hash_at(s, 0, t, FORS_ROOTS, kp, 0, 0, roots, sizeof(roots));
}
static void sign_payment(const Signer *s, const unsigned char msg[32], const unsigned char rnd[N],
                         const Cache *cache, unsigned char sig[SIG_BYTES]) {
    /* Pure-mode message with empty context. MGF1 needs only its first block. */
    unsigned char framed[34] = {0}, mac_input[N+34], mac[32], inner[32];
    unsigned char mgf_input[2*N+32+4] = {0}, md[32]; unsigned mac_len = 0;
    memcpy(framed+2, msg, 32); memcpy(mac_input, rnd, N); memcpy(mac_input+N, framed, 34);
    need(HMAC(EVP_sha256(), s->sk+N, N, mac_input, sizeof(mac_input), mac, &mac_len) != NULL && mac_len == 32, "PRFmsg");
    memcpy(sig, mac, N);
    SHA256_CTX ctx; SHA256_Init(&ctx); SHA256_Update(&ctx, sig, N);
    SHA256_Update(&ctx, s->sk+2*N, 2*N); SHA256_Update(&ctx, framed, 34); SHA256_Final(inner, &ctx);
    memcpy(mgf_input, sig, N); memcpy(mgf_input+N, s->sk+2*N, N); memcpy(mgf_input+2*N, inner, 32);
    SHA256(mgf_input, sizeof(mgf_input), md);
    uint64_t tree = 0;
    for (int i = 21; i < 28; ++i) tree = (tree << 8) | md[i];
    tree &= (UINT64_C(1) << 54)-1;
    unsigned leaf = (((unsigned)md[28] << 8) | md[29]) & 511;
    unsigned char *out = sig + N;
    Node message = fors_sign(s, md, tree, leaf, out);
    out += N*FORS_K*(1+FORS_A);
    for (int l = 0; l < LAYERS; ++l) {
        int top = l == LAYERS-1; Node v;
        wots(s, l, tree, leaf, &message, out, top ? NULL : &v); out += CHAINS*N;
        unsigned idx = leaf;
        for (int h = 0; h < HEIGHT; ++h) {
            Node sib = xm_node(s, l, tree, h, idx ^ 1, top ? cache : NULL);
            memcpy(out, sib.b, N); out += N;
            if (!top) v = ascend(s, l, tree, XMSS_TREE, 0, h, idx, v, sib);
            idx >>= 1;
        }
        if (!top) message = v;
        leaf = (unsigned)(tree & 511); tree >>= HEIGHT;
    }
    need(out == sig + SIG_BYTES, "signature cursor");
}
static int valid_cache(const Signer *s, const Cache *c) {
    Node root = xm_node(s, LAYERS-1, 0, HEIGHT, 0, c);
    return memcmp(root.b, s->sk+3*N, N) == 0;
}
static int cmp_ns(const void *a, const void *b) {
    long long x = *(const long long *)a, y = *(const long long *)b;
    return (x > y) - (x < y);
}
static double median(long long *v) {
    qsort(v, PAYMENTS, sizeof(*v), cmp_ns);
    return 0.5*((double)v[PAYMENTS/2-1] + v[PAYMENTS/2]);
}
int main(void) {
    cpu_set_t mask; need(sched_getaffinity(0, sizeof(mask), &mask) == 0, "read affinity");
    int core = 0; while (core < CPU_SETSIZE && !CPU_ISSET(core, &mask)) ++core;
    need(core < CPU_SETSIZE, "available CPU"); CPU_ZERO(&mask); CPU_SET(core, &mask);
    need(sched_setaffinity(0, sizeof(mask), &mask) == 0, "pin CPU");
    OQS_init(); OQS_SIG *alg = OQS_SIG_new("SLH_DSA_PURE_SHA2_128S");
    need(alg && alg->length_secret_key == 64 && alg->length_public_key == 32 && alg->length_signature == SIG_BYTES, "liboqs SLH dimensions");
    printf("{\"cpu\":%d,\"oqs\":\"%s\",\"openssl\":\"%s\"}\n", core, OQS_version(), OpenSSL_version(OPENSSL_VERSION));
    Cache previous;
    for (int key = 0; key < 2; ++key) {
        Signer s; unsigned char pk[32], padded[64] = {0}; Cache c;
        need(OQS_SIG_keypair(alg, pk, s.sk) == OQS_SUCCESS && memcmp(pk, s.sk+2*N, 32) == 0, "native keypair layout");
        memcpy(padded, pk, N); SHA256_Init(&s.seeded); SHA256_Update(&s.seeded, padded, sizeof(padded));
        long long start = cpu_ns();
        for (unsigned i = 0; i < sizeof(c.nodes)/sizeof(Node); ++i) c.nodes[i] = xm_node(&s, LAYERS-1, 0, CUT, i, NULL);
        long long setup = cpu_ns()-start; start = cpu_ns();
        need(valid_cache(&s, &c), "import root"); long long import = cpu_ns()-start;
        c.nodes[3].b[5] ^= 1; need(!valid_cache(&s, &c), "damaged cache accepted"); c.nodes[3].b[5] ^= 1;
        if (key) need(!valid_cache(&s, &previous), "foreign cache accepted");
        previous = c;
        long long plain[PAYMENTS], cached[PAYMENTS], delta[PAYMENTS]; int faster = 0;
        unsigned char sig[2][SIG_BYTES], msg[32], rnd[N];
        need(RAND_bytes(msg, 32) == 1 && RAND_bytes(rnd, N) == 1, "warmup randomness");
        for (int mode = 0; mode < 2; ++mode) {
            sign_payment(&s, msg, rnd, mode ? &c : NULL, sig[mode]);
            need(OQS_SIG_verify(alg, msg, 32, sig[mode], SIG_BYTES, pk) == OQS_SUCCESS, "warmup native verification");
        }
        for (int p = 0; p < PAYMENTS; ++p) {
            need(RAND_bytes(msg, 32) == 1 && RAND_bytes(rnd, N) == 1, "payment digest and randomness");
            long long elapsed[2]; int first = (p+key)&1;
            for (int pass = 0; pass < 2; ++pass) {
                int mode = first ^ pass; start = cpu_ns();
                sign_payment(&s, msg, rnd, mode ? &c : NULL, sig[mode]); elapsed[mode] = cpu_ns()-start;
            }
            need(memcmp(sig[0], sig[1], SIG_BYTES) == 0, "payment signature byte mismatch");
            for (int i = 0; i < 2; ++i) need(OQS_SIG_verify(alg, msg, 32, sig[i], SIG_BYTES, pk) == OQS_SUCCESS, "independent verification");
            msg[0] ^= 1; need(OQS_SIG_verify(alg, msg, 32, sig[1], SIG_BYTES, pk) != OQS_SUCCESS, "changed payment accepted");
            plain[p] = elapsed[0]; cached[p] = elapsed[1]; delta[p] = plain[p]-cached[p]; faster += delta[p] > 0;
            printf("{\"key\":%d,\"payment\":%d,\"cached_first\":%d,\"plain_ns\":%lld,\"cached_ns\":%lld}\n", key, p, first, plain[p], cached[p]);
        }
        double saving = median(delta);
        printf("{\"key\":%d,\"setup_ns\":%lld,\"import_ns\":%lld,\"median_plain_ms\":%.5f,\"median_cached_ms\":%.5f,\"median_paired_saving_ms\":%.5f,\"cached_faster_pairs\":%d,\"modeled_payments_to_repay\":", key, setup, import, median(plain)/1e6, median(cached)/1e6, saving/1e6, faster);
        if (saving > 0) {
            double cost = (double)(setup+import); long long count = (long long)(cost/saving);
            printf("%lld", count + (count*saving < cost));
        } else printf("null");
        puts("}"); OPENSSL_cleanse(&s, sizeof(s));
    }
    OQS_SIG_free(alg); OQS_destroy();
    puts("{\"status\":\"PASS\",\"timed_native_verified_signatures\":32,\"identical_pairs\":16,\"scope\":\"Single pinned host CPU; complete experimental signer over synthetic 32-byte payment digests. Import authenticates the public payload against the restored key. Timing excludes transaction hashing, fresh randomness generation, verifier self-check and flash I/O. Board RAM, leakage and firmware latency remain unmeasured.\"}");
    return 0;
}
