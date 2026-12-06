#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <inttypes.h>
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

/* FIPS 205 pure SHA2-128s, empty application context, 32-byte payment digest.
 * Research implementation. The caller owns the private spool and releases it
 * only after independent verification. The signer never reads its output. */
enum { N = 16, FORS_H = 12, FORS_K = 14, XMSS_H = 9, LAYERS = 7,
       WOTS_LEN = 35, SIG_BYTES = 7856, THREAD_BYTES = 32768 };
enum { WOTS_HASH, WOTS_PK, XMSS_TREE, FORS_TREE, FORS_ROOTS, WOTS_PRF, FORS_PRF };
typedef unsigned char Byte;
typedef struct { Byte bytes[22]; } Address;
typedef struct {
    SHA256_CTX prefix;
    const Byte *sk;
    Byte stack[FORS_H + 1][N];
    Byte path[FORS_H][N];
} Workspace;
typedef struct {
    Byte restored[64], payment[32];
    int fd, ok;
    size_t items;
    uint64_t thread_ns;
} Job;

static void require(int ok, const char *message) {
    if (!ok) { fprintf(stderr, "FAIL %s\n", message); exit(EXIT_FAILURE); }
}
static void put32(Byte *out, uint32_t x) {
    for (int i = 3; i >= 0; --i) { out[i] = (Byte)x; x >>= 8; }
}
static uint64_t load_be(const Byte *p, size_t n) {
    uint64_t x = 0;
    for (size_t i = 0; i < n; ++i) x = (x << 8) | p[i];
    return x;
}
static Address address(unsigned layer, uint64_t tree, unsigned type,
                       unsigned keypair, unsigned field1, unsigned field2) {
    Address a = {{0}};
    a.bytes[0] = (Byte)layer;
    for (int i = 8; i > 0; --i) { a.bytes[i] = (Byte)tree; tree >>= 8; }
    a.bytes[9] = (Byte)type;
    put32(a.bytes + 10, keypair);
    put32(a.bytes + 14, field1);
    put32(a.bytes + 18, field2);
    return a;
}
static SHA256_CTX begin_hash(const Workspace *w, Address a) {
    SHA256_CTX ctx = w->prefix;
    SHA256_Update(&ctx, a.bytes, sizeof a.bytes);
    return ctx;
}
static void finish_node(SHA256_CTX *ctx, Byte out[N]) {
    Byte full[32];
    SHA256_Final(full, ctx);
    memcpy(out, full, N);
}
static void node_hash(const Workspace *w, Address a, const Byte *p, size_t len,
                      Byte out[N]) {
    SHA256_CTX ctx = begin_hash(w, a);
    SHA256_Update(&ctx, p, len);
    finish_node(&ctx, out);
}
static void parent_hash(const Workspace *w, Address a, const Byte left[N], Byte right[N]) {
    SHA256_CTX ctx = begin_hash(w, a);
    SHA256_Update(&ctx, left, N);
    SHA256_Update(&ctx, right, N);
    finish_node(&ctx, right);
}
static int emit(Job *job, const Byte item[N]) {
    ssize_t wrote;
    do { wrote = write(job->fd, item, N); } while (wrote < 0 && errno == EINTR);
    if (wrote != N) return 0;
    ++job->items;
    return 1;
}

/* The deterministic PRF_msg option takes PK.seed as opt_rand. */
static void message_fields(const Byte sk[64], const Byte payment[32], Byte r[N], Byte fields[30]) {
    Byte message[34] = {0};
    Byte pad[64], inner[32], digest[32], counter[4] = {0};
    SHA256_CTX ctx;
    memcpy(message + 2, payment, 32);
    memset(pad, 0x36, sizeof pad);
    for (unsigned i = 0; i < N; ++i) pad[i] ^= sk[N + i];
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, pad, sizeof pad);
    SHA256_Update(&ctx, sk + 2 * N, N);
    SHA256_Update(&ctx, message, sizeof message);
    SHA256_Final(inner, &ctx);
    for (size_t i = 0; i < sizeof pad; ++i) pad[i] ^= 0x36 ^ 0x5c;
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, pad, sizeof pad);
    SHA256_Update(&ctx, inner, sizeof inner);
    finish_node(&ctx, r);
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, r, N);
    SHA256_Update(&ctx, sk + 2 * N, 2 * N);
    SHA256_Update(&ctx, message, sizeof message);
    SHA256_Final(inner, &ctx);
    /* The 30-byte H_msg result fits in the first MGF1 block. */
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, r, N);
    SHA256_Update(&ctx, sk + 2 * N, N);
    SHA256_Update(&ctx, inner, sizeof inner);
    SHA256_Update(&ctx, counter, sizeof counter);
    SHA256_Final(digest, &ctx);
    memcpy(fields, digest, 30);
}
static unsigned fors_index(const Byte *fields, unsigned tree_number) {
    unsigned value = 0;
    for (unsigned j = 0; j < FORS_H; ++j) {
        unsigned bit = tree_number * FORS_H + j;
        value = 2 * value + ((fields[bit / 8] >> (7 - bit % 8)) & 1u);
    }
    return value;
}
static void wots_digits(const Byte message[N], Byte digit[WOTS_LEN]) {
    unsigned checksum = 0;
    for (unsigned i = 0; i < N; ++i) {
        digit[2 * i] = message[i] >> 4;
        digit[2 * i + 1] = message[i] & 15;
        checksum += 30 - digit[2 * i] - digit[2 * i + 1];
    }
    digit[32] = (Byte)(checksum >> 8);
    digit[33] = (Byte)((checksum >> 4) & 15);
    digit[34] = (Byte)(checksum & 15);
}
static void wots_chain(const Workspace *w, unsigned layer, uint64_t tree, unsigned leaf,
                       unsigned chain, unsigned steps, Byte value[N]) {
    node_hash(w, address(layer, tree, WOTS_PRF, leaf, chain, 0), w->sk, N, value);
    Address step_address = address(layer, tree, WOTS_HASH, leaf, chain, 0);
    for (unsigned j = 0; j < steps; ++j) {
        step_address.bytes[21] = (Byte)j;
        node_hash(w, step_address, value, N, value);
    }
}
static void xmss_leaf(const Workspace *w, unsigned layer, uint64_t tree, unsigned leaf,
                      Byte out[N]) {
    SHA256_CTX endpoints = begin_hash(w, address(layer, tree, WOTS_PK, leaf, 0, 0));
    for (unsigned chain = 0; chain < WOTS_LEN; ++chain) {
        Byte end[N];
        wots_chain(w, layer, tree, leaf, chain, 15, end);
        SHA256_Update(&endpoints, end, N);
    }
    finish_node(&endpoints, out);
}

/* One tree traversal computes its root and the selected leaf's authentication
 * path. FORS node addresses use global indices within the forest. */
static void build_tree(Workspace *w, unsigned layer, uint64_t tree, unsigned type,
                       unsigned keypair, unsigned base, unsigned selected, Byte root[N]) {
    unsigned height = type == FORS_TREE ? FORS_H : XMSS_H;
    for (unsigned leaf = 0; leaf < (1u << height); ++leaf) {
        Byte value[N];
        if (type == FORS_TREE) {
            node_hash(w, address(layer, tree, FORS_PRF, keypair, 0, base + leaf), w->sk, N, value);
            node_hash(w, address(layer, tree, FORS_TREE, keypair, 0, base + leaf), value, N, value);
        } else {
            xmss_leaf(w, layer, tree, leaf, value);
        }
        unsigned idx = leaf, h = 0;
        for (;;) {
            if (h < height && idx == ((selected >> h) ^ 1u)) memcpy(w->path[h], value, N);
            if ((idx & 1u) == 0) break;
            ++h;
            idx >>= 1;
            Address a = address(layer, tree, type, keypair, h, (base >> h) + idx);
            parent_hash(w, a, w->stack[h - 1], value);
        }
        memcpy(w->stack[h], value, N);
    }
    memcpy(root, w->stack[height], N);
}
static int emit_path(Job *job, const Workspace *w, unsigned height) {
    for (unsigned h = 0; h < height; ++h) if (!emit(job, w->path[h])) return 0;
    return 1;
}
static int sign_payment(Job *job) {
    Workspace w;
    Byte seed_block[64] = {0}, fields[30], value[N], root[N];
    w.sk = job->restored;
    memcpy(seed_block, w.sk + 2 * N, N);
    SHA256_Init(&w.prefix);
    SHA256_Update(&w.prefix, seed_block, sizeof seed_block);
    message_fields(w.sk, job->payment, value, fields);
    if (!emit(job, value)) return 0;
    uint64_t tree = load_be(fields + 21, 7) & ((UINT64_C(1) << 54) - 1);
    unsigned leaf = (unsigned)load_be(fields + 28, 2) & 511;
    SHA256_CTX roots = begin_hash(&w, address(0, tree, FORS_ROOTS, leaf, 0, 0));
    for (unsigned t = 0; t < FORS_K; ++t) {
        unsigned selected = fors_index(fields, t), base = t << FORS_H;
        node_hash(&w, address(0, tree, FORS_PRF, leaf, 0, base + selected), w.sk, N, value);
        if (!emit(job, value)) return 0;
        build_tree(&w, 0, tree, FORS_TREE, leaf, base, selected, value);
        if (!emit_path(job, &w, FORS_H)) return 0;
        SHA256_Update(&roots, value, N);
    }
    finish_node(&roots, root);
    for (unsigned layer = 0; layer < LAYERS; ++layer) {
        Byte digits[WOTS_LEN];
        wots_digits(root, digits);
        for (unsigned chain = 0; chain < WOTS_LEN; ++chain) {
            wots_chain(&w, layer, tree, leaf, chain, digits[chain], value);
            if (!emit(job, value)) return 0;
        }
        build_tree(&w, layer, tree, XMSS_TREE, 0, 0, leaf, root);
        if (!emit_path(job, &w, XMSS_H)) return 0;
        leaf = (unsigned)(tree & 511);
        tree >>= XMSS_H;
    }
    return job->items * N == SIG_BYTES && memcmp(root, w.sk + 3 * N, N) == 0;
}
static void *worker(void *arg) {
    Job *job = arg;
    struct timespec a, b;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &a)) return NULL;
    int valid = sign_payment(job);
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &b)) return NULL;
    job->thread_ns = (uint64_t)((int64_t)(b.tv_sec - a.tv_sec) * INT64_C(1000000000) + b.tv_nsec - a.tv_nsec);
    job->ok = valid;
    return NULL;
}
static void run_signer(Job *job, const pthread_attr_t *attr) {
    pthread_t thread;
    require(pthread_create(&thread, attr, worker, job) == 0, "signer thread creation");
    require(pthread_join(thread, NULL) == 0, "signer thread join");
}
static OQS_SIG *mechanism(void) {
    const char *names[] = {"SLH_DSA_PURE_SHA2_128S", "SLH-DSA-SHA2-128s"};
    for (size_t i = 0; i < sizeof names / sizeof names[0]; ++i) {
        OQS_SIG *s = OQS_SIG_new(names[i]);
        if (s) return s;
    }
    return NULL;
}
int main(void) {
    OQS_init();
    OQS_SIG *s = mechanism();
    require(s && s->length_public_key == 32 && s->length_secret_key == 64 &&
            s->length_signature == SIG_BYTES, "pure SLH-DSA-SHA2-128s required");
    pthread_attr_t attr;
    require(pthread_attr_init(&attr) == 0, "thread attributes");
    long page = sysconf(_SC_PAGESIZE);
    require(page > 0 && pthread_attr_setguardsize(&attr, (size_t)page) == 0, "stack guard");
    require(pthread_attr_setstacksize(&attr, THREAD_BYTES) == 0, "32 KiB stack request");
    Byte pk[2][32], backup[2][64];
    for (unsigned k = 0; k < 2; ++k)
        require(OQS_SIG_keypair(s, pk[k], backup[k]) == OQS_SUCCESS, "native keypair");
    require(memcmp(pk[0], pk[1], 32) != 0, "independent keys");
    for (unsigned k = 0; k < 2; ++k) for (unsigned p = 0; p < 2; ++p) {
        Byte previous[32];
        for (unsigned replay = 0; replay < 2; ++replay) {
            FILE *spool = tmpfile();
            require(spool != NULL, "private signature spool");
            Job job = {0};
            job.fd = fileno(spool);
            memcpy(job.restored, backup[k], 64);
            Byte intent[] = {'p','a','y',0,0};
            intent[3] = (Byte)k; intent[4] = (Byte)p;
            SHA256(intent, sizeof intent, job.payment);
            run_signer(&job, &attr);
            OQS_MEM_cleanse(job.restored, sizeof job.restored);
            require(job.ok && job.items == SIG_BYTES / N, "root and emitted item count");
            require(lseek(job.fd, 0, SEEK_END) == SIG_BYTES && lseek(job.fd, 0, SEEK_SET) == 0, "spool size and rewind");
            /* Only the independent verifier allocates a full signature buffer. */
            Byte *sig = malloc(SIG_BYTES);
            require(sig != NULL, "verifier input buffer");
            size_t pos = 0;
            while (pos < SIG_BYTES) {
                ssize_t n = read(job.fd, sig + pos, SIG_BYTES - pos);
                if (n < 0 && errno == EINTR) continue;
                require(n > 0, "read completed spool");
                pos += (size_t)n;
            }
            require(OQS_SIG_verify(s, job.payment, 32, sig, SIG_BYTES, pk[k]) == OQS_SUCCESS, "independent liboqs verification");
            Byte digest[32];
            SHA256(sig, SIG_BYTES, digest);
            if (replay) require(memcmp(previous, digest, 32) == 0, "deterministic restore replay");
            else memcpy(previous, digest, 32);
            require(OQS_SIG_verify(s, job.payment, 32, sig, SIG_BYTES, pk[1-k]) != OQS_SUCCESS, "wrong key rejection");
            job.payment[0] ^= 1;
            require(OQS_SIG_verify(s, job.payment, 32, sig, SIG_BYTES, pk[k]) != OQS_SUCCESS, "wrong payment rejection");
            job.payment[0] ^= 1;
            sig[SIG_BYTES-1] ^= 1;
            require(OQS_SIG_verify(s, job.payment, 32, sig, SIG_BYTES, pk[k]) != OQS_SUCCESS, "altered authentication path rejection");
            printf("{\"key\":%u,\"payment\":%u,\"replay\":%u,\"emitted_B\":%zu,\"writes\":%zu,\"sign_thread_ns\":%" PRIu64 "}\n", k,p,replay,pos,job.items,job.thread_ns);
            free(sig);
            require(fclose(spool) == 0, "spool close");
        }
    }
    Job closed_sink = {0};
    closed_sink.fd = -1;
    memcpy(closed_sink.restored, backup[0], 64);
    run_signer(&closed_sink, &attr);
    require(!closed_sink.ok && closed_sink.items == 0, "failed first write propagates");
    OQS_MEM_cleanse(closed_sink.restored, sizeof closed_sink.restored);
    OQS_MEM_cleanse(backup, sizeof backup);
    printf("{\"status\":\"PASS\",\"mechanism\":\"%s\",\"liboqs\":\"%s\",\"requested_thread_stack_B\":%d,\"tree_workspace_struct_B\":%zu,\"signature_write_B\":%d,\"verified_spools\":8,\"distinct_key_payment_pairs\":4,\"scope\":\"Linux host signing thread. CPU includes private spool writes. Workspace struct excludes call frames. Verification runs separately. Device RAM, flash latency and leakage unmeasured.\"}\n", s->method_name, OQS_version(), THREAD_BYTES, sizeof(Workspace), N);
    pthread_attr_destroy(&attr);
    OQS_SIG_free(s);
    OQS_destroy();
    return 0;
}
