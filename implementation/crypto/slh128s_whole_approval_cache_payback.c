#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <openssl/sha.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Research fixture for FIPS 205 pure SHA2-128s, empty context, 32-byte messages.
 * Both signing paths use deterministic additional randomness PK.seed. Each path
 * generates every FORS and hypertree signature component inside the timed call.
 * Keys, private intermediates and unsigned approvals stay inside this process. */
enum { N = 16, WOTS_LEN = 35, FORS_K = 14, FORS_A = 12, SUB_H = 9,
       LAYERS = 7, CACHE_H = 5, SIG_BYTES = 7856, PAYMENTS = 6 };
typedef uint8_t Node[N];
typedef struct { uint8_t sk[64], pk[32]; SHA256_CTX prefix; } Wallet;
typedef struct {
    const Wallet *wallet;
    uint64_t tree;
    unsigned layer, keypair, target, height, fors, leaves;
    const uint8_t *digits;
    uint8_t *one_sig, *path;
    const Node *cache;
    Node *build;
    int bad_cache;
} Tree;

static void require(int ok, const char *what) {
    if (!ok) { fprintf(stderr, "FAIL %s\n", what); exit(1); }
}
static uint64_t cpu_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread clock");
    return (uint64_t)t.tv_sec * 1000000000ULL + (uint64_t)t.tv_nsec;
}
static void put_be(uint8_t *p, unsigned bytes, uint64_t x) {
    while (bytes) { p[--bytes] = (uint8_t)x; x >>= 8; }
}
static uint64_t get_be(const uint8_t *p, unsigned bytes) {
    uint64_t x = 0;
    while (bytes--) x = (x << 8) | *p++;
    return x;
}
/* FIPS 205 compressed SHA2 address. The cached SHA state includes the full
 * 64-byte block PK.seed || zero padding. Input and output may overlap. */
static void tweak(const Tree *t, unsigned type, unsigned kp, unsigned a,
                  unsigned b, const uint8_t *in, size_t len, Node out) {
    uint8_t ad[22], digest[32];
    ad[0] = (uint8_t)t->layer;
    put_be(ad + 1, 8, t->tree);
    ad[9] = (uint8_t)type;
    put_be(ad + 10, 4, kp); put_be(ad + 14, 4, a); put_be(ad + 18, 4, b);
    SHA256_CTX ctx = t->wallet->prefix;
    SHA256_Update(&ctx, ad, sizeof(ad)); SHA256_Update(&ctx, in, len);
    SHA256_Final(digest, &ctx); memcpy(out, digest, N);
}
static void wots_digits(const Node msg, uint8_t d[WOTS_LEN]) {
    unsigned sum = 0;
    for (unsigned i = 0; i < 32; ++i) {
        d[i] = (msg[i / 2] >> ((i & 1) ? 0 : 4)) & 15;
        sum += 15 - d[i];
    }
    d[32] = (uint8_t)(sum >> 8); d[33] = (sum >> 4) & 15; d[34] = sum & 15;
}
static void leaf(Tree *t, unsigned index, Node out) {
    ++t->leaves;
    if (t->fors) {
        Node secret;
        tweak(t, 6, t->keypair, 0, index, t->wallet->sk, N, secret);
        if (index == t->target) memcpy(t->one_sig, secret, N);
        tweak(t, 3, t->keypair, 0, index, secret, N, out);
        return;
    }
    Node ends[WOTS_LEN];
    for (unsigned chain = 0; chain < WOTS_LEN; ++chain) {
        uint8_t *v = ends[chain];
        tweak(t, 5, index, chain, 0, t->wallet->sk, N, v);
        for (unsigned step = 0; ; ++step) {
            if (t->digits && index == t->target && step == t->digits[chain])
                memcpy(t->one_sig + N * chain, v, N);
            if (step == 15) break;
            tweak(t, 0, index, chain, step, v, N, v);
        }
    }
    tweak(t, 1, index, 0, 0, ends[0], sizeof(ends), out);
}
static void tree_node(Tree *t, unsigned h, unsigned index, Node out) {
    if (t->cache && h == CACHE_H && index != (t->target >> h)) {
        memcpy(out, t->cache[index], N);
    } else if (h == 0) {
        leaf(t, index, out);
    } else {
        uint8_t children[2 * N];
        tree_node(t, h - 1, 2 * index, children);
        tree_node(t, h - 1, 2 * index + 1, children + N);
        tweak(t, t->fors ? 3 : 2, t->fors ? t->keypair : 0,
              h, index, children, sizeof(children), out);
        if (h == CACHE_H && t->build) memcpy(t->build[index], out, N);
        if (h == CACHE_H && t->cache && memcmp(t->cache[index], out, N))
            t->bad_cache = 1;
    }
    if (t->path && h < t->height && index == ((t->target >> h) ^ 1u))
        memcpy(t->path + N * h, out, N);
}
static void message_hash(const Wallet *w, const uint8_t msg[32], Node r, uint8_t md[32]) {
    uint8_t framed[34] = {0}, prf_input[N + 34], inner[32], mgf[2*N + 32 + 4] = {0};
    uint8_t mac[EVP_MAX_MD_SIZE]; unsigned mac_len = 0;
    memcpy(framed + 2, msg, 32);
    memcpy(prf_input, w->pk, N); memcpy(prf_input + N, framed, sizeof(framed));
    require(HMAC(EVP_sha256(), w->sk + N, N, prf_input, sizeof(prf_input), mac, &mac_len) != NULL && mac_len == 32, "PRF_msg");
    memcpy(r, mac, N);
    SHA256_CTX ctx; SHA256_Init(&ctx); SHA256_Update(&ctx, r, N);
    SHA256_Update(&ctx, w->pk, 2*N); SHA256_Update(&ctx, framed, sizeof(framed));
    SHA256_Final(inner, &ctx);
    memcpy(mgf, r, N); memcpy(mgf + N, w->pk, N); memcpy(mgf + 2*N, inner, 32);
    SHA256(mgf, sizeof(mgf), md); /* 30 bytes used, MGF1 counter zero */
}
static int sign_digest(const Wallet *w, const uint8_t msg[32], const Node *cache,
                       uint8_t wire[SIG_BYTES], unsigned *top_leaves) {
    Node fors_roots[FORS_K], root;
    uint8_t md[32]; message_hash(w, msg, wire, md);
    uint64_t tree = get_be(md + 21, 7) & ((UINT64_C(1) << 54) - 1);
    unsigned index = (unsigned)get_be(md + 28, 2) & 511u;
    uint8_t *p = wire + N;
    Tree f = {.wallet=w, .tree=tree, .keypair=index, .height=FORS_A, .fors=1};
    for (unsigned i = 0; i < FORS_K; ++i) {
        unsigned selected = 0;
        for (unsigned j = i*FORS_A; j < (i+1)*FORS_A; ++j)
            selected = 2*selected + ((md[j/8] >> (7-j%8)) & 1u);
        f.target = (i << FORS_A) + selected; f.one_sig = p; f.path = p + N;
        tree_node(&f, FORS_A, i, fors_roots[i]); p += (1+FORS_A)*N;
    }
    tweak(&f, 4, index, 0, 0, fors_roots[0], sizeof(fors_roots), root);
    int bad = 0;
    for (unsigned layer = 0; layer < LAYERS; ++layer) {
        uint8_t digits[WOTS_LEN]; wots_digits(root, digits);
        Tree x = {.wallet=w, .tree=tree, .layer=layer, .target=index,
                  .height=SUB_H, .digits=digits, .one_sig=p, .path=p+WOTS_LEN*N};
        if (layer == LAYERS-1) x.cache = cache;
        tree_node(&x, SUB_H, 0, root);
        if (layer == LAYERS-1) { *top_leaves = x.leaves; bad = x.bad_cache; }
        p += (WOTS_LEN+SUB_H)*N; index = (unsigned)(tree & 511); tree >>= SUB_H;
    }
    require(p == wire + SIG_BYTES, "serialized length");
    if (bad || CRYPTO_memcmp(root, w->pk + N, N)) {
        OPENSSL_cleanse(wire, SIG_BYTES); return 0;
    }
    return 1;
}
static void provision(const Wallet *w, Node cache[16]) {
    Tree t = {.wallet=w, .layer=LAYERS-1, .height=SUB_H, .build=cache};
    Node root; tree_node(&t, SUB_H, 0, root);
    require(t.leaves == 512 && !memcmp(root, w->pk + N, N), "funded cache root");
}
static int order_i64(const void *a, const void *b) {
    int64_t x = *(const int64_t *)a, y = *(const int64_t *)b;
    return (x > y) - (x < y);
}
int main(void) {
    cpu_set_t allowed, pinned; CPU_ZERO(&allowed);
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "read affinity");
    int cpu = 0; while (cpu < CPU_SETSIZE && !CPU_ISSET(cpu, &allowed)) ++cpu;
    require(cpu < CPU_SETSIZE, "available CPU"); CPU_ZERO(&pinned); CPU_SET(cpu, &pinned);
    require(sched_setaffinity(0, sizeof(pinned), &pinned) == 0, "pin CPU");
    OQS_init();
    OQS_SIG *alg = OQS_SIG_new("SLH_DSA_PURE_SHA2_128S");
    if (!alg) alg = OQS_SIG_new("SLH-DSA-SHA2-128s");
    require(alg && alg->length_signature == SIG_BYTES && alg->length_public_key == 32 && alg->length_secret_key == 64, "standard SLH-DSA parameters");
    for (unsigned key = 0; key < 2; ++key) {
        Wallet w; Node cache[16]; uint8_t block[64] = {0};
        require(OQS_SIG_keypair(alg, w.pk, w.sk) == OQS_SUCCESS, "liboqs keygen");
        require(!memcmp(w.sk + 32, w.pk, 32), "FIPS key layout");
        memcpy(block, w.pk, N); SHA256_Init(&w.prefix); SHA256_Update(&w.prefix, block, sizeof(block));
        uint64_t t0 = cpu_ns(); provision(&w, cache); uint64_t setup = cpu_ns()-t0;
        int64_t savings[PAYMENTS]; uint8_t msg[32], sig[2][SIG_BYTES];
        /* Warm OpenSSL/HMAC and the independent verifier before collecting pairs. */
        memset(msg, 0xfe, sizeof(msg)); unsigned leaves = 0;
        require(sign_digest(&w, msg, cache, sig[0], &leaves) && OQS_SIG_verify(alg,msg,32,sig[0],SIG_BYTES,w.pk)==OQS_SUCCESS, "warmup interoperability");
        for (unsigned payment = 0; payment < PAYMENTS; ++payment) {
            uint8_t label[] = "Sitoshi/SLH/cache-payback/payment/00";
            label[sizeof(label)-3] += key; label[sizeof(label)-2] += payment;
            SHA256(label, sizeof(label)-1, msg);
            uint64_t sign[2], verify[2]; unsigned first = (key+payment)&1;
            for (unsigned pass = 0; pass < 2; ++pass) {
                unsigned mode = first ^ pass;
                t0 = cpu_ns(); int ok = sign_digest(&w,msg,mode ? cache : NULL,sig[mode],&leaves);
                uint64_t t1 = cpu_ns();
                OQS_STATUS checked = ok ? OQS_SIG_verify(alg,msg,32,sig[mode],SIG_BYTES,w.pk) : OQS_ERROR;
                uint64_t t2 = cpu_ns();
                require(ok && checked == OQS_SUCCESS, "complete liboqs approval");
                require(leaves == (mode ? 32u : 512u), "top work count");
                sign[mode]=t1-t0; verify[mode]=t2-t1;
            }
            require(!memcmp(sig[0],sig[1],SIG_BYTES), "deterministic wire equivalence");
            msg[0] ^= 1;
            require(OQS_SIG_verify(alg,msg,32,sig[1],SIG_BYTES,w.pk) != OQS_SUCCESS, "wrong payment withheld");
            msg[0] ^= 1;
            savings[payment] = (int64_t)(sign[0]+verify[0]) - (int64_t)(sign[1]+verify[1]);
            printf("{\"key\":%u,\"payment\":%u,\"cached_first\":%u,\"direct_sign_ns\":%llu,\"direct_verify_ns\":%llu,\"cached_sign_ns\":%llu,\"cached_verify_ns\":%llu,\"approval_saved_ns\":%lld}\n",key,payment,first,(unsigned long long)sign[0],(unsigned long long)verify[0],(unsigned long long)sign[1],(unsigned long long)verify[1],(long long)savings[payment]);
        }
        cache[0][0] ^= 1; memset(sig[1],0xa5,SIG_BYTES);
        require(!sign_digest(&w,msg,cache,sig[1],&leaves), "damaged cache withheld");
        for (unsigned i=0; i<SIG_BYTES; ++i) require(sig[1][i]==0, "withheld buffer cleared");
        qsort(savings,PAYMENTS,sizeof(savings[0]),order_i64);
        int64_t twice_median = savings[2]+savings[3];
        printf("{\"key\":%u,\"setup_cpu_ns\":%llu,\"median_paired_saved_ns\":%.1f,\"min_paired_saved_ns\":%lld,\"max_paired_saved_ns\":%lld,\"estimated_payback_approvals\":",key,(unsigned long long)setup,twice_median/2.0,(long long)savings[0],(long long)savings[5]);
        if (twice_median>0) printf("%llu",(unsigned long long)((2*setup+(uint64_t)twice_median-1)/(uint64_t)twice_median));
        else printf("null");
        puts("}"); OPENSSL_cleanse(&w,sizeof(w));
    }
    printf("{\"status\":\"PASS\",\"cpu\":%d,\"algorithm\":\"%s\",\"liboqs\":\"%s\",\"timed_approvals\":24,\"identical_pairs\":12,\"cache_bytes\":256,\"signature_bytes\":7856,\"scope\":\"Pinned host thread CPU, deterministic fixture signer and stock liboqs self-verification. Setup is charged in full. Payback is a sample estimate. Device latency, flash I/O, total RAM and leakage remain unmeasured.\"}\n",cpu,alg->method_name,OQS_version());
    OQS_SIG_free(alg); OQS_destroy(); return 0;
}
