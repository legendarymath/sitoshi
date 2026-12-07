/* Independent forward-only verifier for pure SLH-DSA-SHA2-128s, empty context.
 * The caller supplies the exact witness-item length and a 32-byte payment digest.
 * liboqs is used only by the test driver for keygen, signing and comparison.
 */
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

enum { N = 16, SIG_BYTES = 7856, COMPONENTS = 491, KEYS = 4, ROUNDS = 12 };
enum { WOTS_HASH = 0, WOTS_PK = 1, TREE = 2, FORS_TREE = 3, FORS_ROOTS = 4 };
typedef uint8_t Node[N];
typedef struct { uint8_t b[22]; } Address;
typedef struct {
    const uint8_t *memory;
    int fd;
    size_t remaining, step, consumed, reads;
} Source;

static void require(int ok, const char *what) {
    if (!ok) { fprintf(stderr, "FAIL %s\n", what); exit(1); }
}

/* Returning zero also covers a physical EOF inside a correctly sized frame. */
static int component(Source *src, Node out) {
    if (src->remaining < N || !src->step) return 0;
    size_t used = 0;
    while (used < N) {
        size_t count = N - used;
        if (count > src->step) count = src->step;
        if (src->memory) {
            memcpy(out + used, src->memory + src->consumed, count);
        } else {
            ssize_t n;
            do { n = read(src->fd, out + used, count); } while (n < 0 && errno == EINTR);
            if (n <= 0) return 0;
            count = (size_t)n;
        }
        used += count;
        src->consumed += count;
        src->remaining -= count;
        src->reads++;
    }
    return 1;
}

static void be32(uint8_t *dst, uint32_t value) {
    for (int i = 3; i >= 0; --i) { dst[i] = (uint8_t)value; value >>= 8; }
}

static Address address(unsigned layer, uint64_t tree, unsigned type, unsigned keypair) {
    Address a = {{0}};
    a.b[0] = (uint8_t)layer;
    for (int i = 8; i >= 1; --i) { a.b[i] = (uint8_t)tree; tree >>= 8; }
    a.b[9] = (uint8_t)type;
    be32(a.b + 10, keypair);
    return a;
}

static SHA256_CTX begin(const SHA256_CTX *seeded, const Address *a) {
    SHA256_CTX ctx = *seeded;
    SHA256_Update(&ctx, a->b, sizeof(a->b));
    return ctx;
}

static void finish(SHA256_CTX *ctx, Node out) {
    uint8_t digest[32];
    SHA256_Final(digest, ctx);
    memcpy(out, digest, N);
}

static void hash_node(const SHA256_CTX *seeded, const Address *a,
                      const uint8_t *left, const uint8_t *right, Node out) {
    SHA256_CTX ctx = begin(seeded, a);
    SHA256_Update(&ctx, left, N);
    if (right) SHA256_Update(&ctx, right, N);
    finish(&ctx, out);
}

/* For SHA2-128s the 30-byte H_msg result fits in MGF1 block zero. */
static void message_hash(const Node r, const uint8_t pk[32], const uint8_t msg[32],
                         uint8_t digest[32]) {
    SHA256_CTX ctx;
    uint8_t inner[32];
    const uint8_t domain[2] = {0, 0}, counter[4] = {0};
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, r, N);
    SHA256_Update(&ctx, pk, 32);
    SHA256_Update(&ctx, domain, sizeof(domain));
    SHA256_Update(&ctx, msg, 32);
    SHA256_Final(inner, &ctx);
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, r, N);
    SHA256_Update(&ctx, pk, N);
    SHA256_Update(&ctx, inner, sizeof(inner));
    SHA256_Update(&ctx, counter, sizeof(counter));
    SHA256_Final(digest, &ctx);
}

static int path(Source *src, const SHA256_CTX *seeded, Address a,
                uint32_t index, unsigned height, Node node) {
    Node sibling;
    for (unsigned h = 1; h <= height; ++h) {
        if (!component(src, sibling)) return 0;
        be32(a.b + 14, h);
        be32(a.b + 18, index >> 1);
        if (index & 1) hash_node(seeded, &a, sibling, node, node);
        else hash_node(seeded, &a, node, sibling, node);
        index >>= 1;
    }
    return 1;
}

static int fors(Source *src, const SHA256_CTX *seeded, const uint8_t *digest,
                uint64_t tree, unsigned leaf, Node root) {
    Address roots = address(0, tree, FORS_ROOTS, leaf);
    SHA256_CTX combined = begin(seeded, &roots);
    for (unsigned i = 0; i < 14; ++i) {
        const uint8_t *p = digest + 3 * (i / 2);
        unsigned local = (i & 1) ? ((p[1] & 15u) << 8) | p[2] : (p[0] << 4) | (p[1] >> 4);
        uint32_t index = (i << 12) | local;
        Address a = address(0, tree, FORS_TREE, leaf);
        be32(a.b + 18, index);
        Node node;
        if (!component(src, node)) return 0;
        hash_node(seeded, &a, node, NULL, node);
        if (!path(src, seeded, a, index, 12, node)) return 0;
        SHA256_Update(&combined, node, N);
    }
    finish(&combined, root);
    return 1;
}

static int xmss_layer(Source *src, const SHA256_CTX *seeded, unsigned layer,
                      uint64_t tree, unsigned leaf, Node root) {
    unsigned digits[35], checksum = 0;
    for (unsigned i = 0; i < 32; ++i) {
        digits[i] = (i & 1) ? root[i / 2] & 15u : root[i / 2] >> 4;
        checksum += 15 - digits[i];
    }
    digits[32] = checksum >> 8;
    digits[33] = (checksum >> 4) & 15;
    digits[34] = checksum & 15;
    Address pk = address(layer, tree, WOTS_PK, leaf);
    Address chain = address(layer, tree, WOTS_HASH, leaf);
    SHA256_CTX endpoints = begin(seeded, &pk);
    for (unsigned i = 0; i < 35; ++i) {
        Node node;
        if (!component(src, node)) return 0;
        be32(chain.b + 14, i);
        for (unsigned j = digits[i]; j < 15; ++j) {
            be32(chain.b + 18, j);
            hash_node(seeded, &chain, node, NULL, node);
        }
        SHA256_Update(&endpoints, node, N);
    }
    finish(&endpoints, root);
    return path(src, seeded, address(layer, tree, TREE, 0), leaf, 9, root);
}

static int verify_item(Source *src, const uint8_t pk[32], const uint8_t msg[32]) {
    if (src->remaining != SIG_BYTES) return 0;
    Node r, root;
    uint8_t digest[32], block[64] = {0};
    if (!component(src, r)) return 0;
    message_hash(r, pk, msg, digest);
    uint64_t tree = 0;
    for (unsigned i = 21; i < 28; ++i) tree = (tree << 8) | digest[i];
    tree &= (UINT64_C(1) << 54) - 1;
    unsigned leaf = ((digest[28] << 8) | digest[29]) & 511;
    memcpy(block, pk, N);
    SHA256_CTX seeded;
    SHA256_Init(&seeded);
    SHA256_Update(&seeded, block, sizeof(block));
    if (!fors(src, &seeded, digest, tree, leaf, root)) return 0;
    for (unsigned layer = 0; layer < 7; ++layer) {
        if (!xmss_layer(src, &seeded, layer, tree, leaf, root)) return 0;
        leaf = (unsigned)(tree & 511);
        tree >>= 9;
    }
    return src->remaining == 0 && memcmp(root, pk + N, N) == 0;
}

/* Everything below belongs to the fixture generator and benchmark. */
typedef struct { uint8_t pk[32], msg[32], sig[SIG_BYTES]; } Fixture;

static OQS_SIG *profile(void) {
    for (size_t i = 0; i < OQS_SIG_alg_count(); ++i) {
        const char *name = OQS_SIG_alg_identifier(i);
        if (!name || !OQS_SIG_alg_is_enabled(name)) continue;
        char normalized[128];
        size_t j = 0;
        for (const unsigned char *p = (const unsigned char *)name; *p && j + 1 < sizeof(normalized); ++p)
            if (isalnum(*p)) normalized[j++] = (char)tolower(*p);
        normalized[j] = 0;
        if (!strcmp(normalized, "slhdsapuresha2128s") || !strcmp(normalized, "slhdsasha2128s"))
            return OQS_SIG_new(name);
    }
    return NULL;
}

static int memory_verify(const Fixture *f) {
    Source s = {.memory = f->sig, .remaining = SIG_BYTES, .step = N};
    return verify_item(&s, f->pk, f->msg);
}

static int reference(const OQS_SIG *alg, const Fixture *f) {
    return OQS_SIG_verify(alg, f->msg, sizeof(f->msg), f->sig, sizeof(f->sig), f->pk) == OQS_SUCCESS;
}

static void file_controls(const Fixture *f) {
    FILE *fp = tmpfile();
    require(fp != NULL, "temporary witness file");
    int fd = fileno(fp);
    const uint8_t next[] = {2, 0x42, 0x19};
    require(write(fd, f->sig, SIG_BYTES) == SIG_BYTES, "write fixture");
    require(write(fd, next, sizeof(next)) == (ssize_t)sizeof(next), "write next item");
    const unsigned steps[] = {1, 7, 16};
    for (unsigned i = 0; i < sizeof(steps) / sizeof(*steps); ++i) {
        require(lseek(fd, 0, SEEK_SET) == 0, "rewind");
        Source s = {.fd = fd, .remaining = SIG_BYTES, .step = steps[i]};
        require(verify_item(&s, f->pk, f->msg), "fragmented file signature");
        require(s.consumed == SIG_BYTES && s.reads == COMPONENTS * ((N + s.step - 1) / s.step), "read accounting");
        uint8_t tail[sizeof(next)];
        require(read(fd, tail, sizeof(tail)) == (ssize_t)sizeof(tail) && !memcmp(tail, next, sizeof(next)), "following witness item");
    }
    const size_t bad_lengths[] = {0, SIG_BYTES - 1, SIG_BYTES + 1};
    for (unsigned i = 0; i < sizeof(bad_lengths) / sizeof(*bad_lengths); ++i) {
        require(lseek(fd, 0, SEEK_SET) == 0, "rewind wrong length");
        Source s = {.fd = fd, .remaining = bad_lengths[i], .step = N};
        require(!verify_item(&s, f->pk, f->msg) && lseek(fd, 0, SEEK_CUR) == 0, "reject frame before reading");
    }
    require(ftruncate(fd, SIG_BYTES - 1) == 0, "truncate fixture");
    Source short_file = {.fd = fd, .remaining = SIG_BYTES, .step = 7};
    require(!verify_item(&short_file, f->pk, f->msg) && short_file.consumed == SIG_BYTES - 1, "physical truncation");
    require(fclose(fp) == 0, "close fixture");
}

static uint64_t now_ns(void) {
    struct timespec ts;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts) == 0, "thread CPU clock");
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

static uint64_t panel(const OQS_SIG *alg, const Fixture *cases, int use_reference, unsigned start) {
    uint64_t t = now_ns();
    for (unsigned i = 0; i < KEYS; ++i) {
        const Fixture *f = &cases[(start + i) % KEYS];
        require(use_reference ? reference(alg, f) : memory_verify(f), "timed signature");
    }
    return now_ns() - t;
}

int main(void) {
    cpu_set_t allowed, one;
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "get affinity");
    int cpu = 0;
    while (cpu < CPU_SETSIZE && !CPU_ISSET(cpu, &allowed)) ++cpu;
    require(cpu < CPU_SETSIZE, "available CPU");
    CPU_ZERO(&one); CPU_SET(cpu, &one);
    require(sched_setaffinity(0, sizeof(one), &one) == 0, "pin CPU");
    OQS_init();
    OQS_SIG *alg = profile();
    require(alg && alg->length_public_key == 32 && alg->length_signature == SIG_BYTES, "pure SHA2-128s profile");
    static Fixture cases[KEYS];
    uint8_t *sk = malloc(alg->length_secret_key);
    require(sk != NULL, "fixture secret buffer");
    for (unsigned i = 0; i < KEYS; ++i) {
        Fixture *f = &cases[i];
        char label[64];
        int length = snprintf(label, sizeof(label), "Sitoshi SLH witness payment fixture %u", i);
        require(length > 0 && (size_t)length < sizeof(label), "fixture label");
        SHA256((const uint8_t *)label, (size_t)length, f->msg);
        size_t size = 0;
        require(OQS_SIG_keypair(alg, f->pk, sk) == OQS_SUCCESS, "keygen");
        require(OQS_SIG_sign(alg, f->sig, &size, f->msg, 32, sk) == OQS_SUCCESS && size == SIG_BYTES, "fixture signing");
        require(reference(alg, f) && memory_verify(f), "independent positive control");
        file_controls(f);
    }
    OQS_MEM_secure_free(sk, alg->length_secret_key);
    Fixture *f = &cases[0];
    for (unsigned i = 0; i < COMPONENTS; ++i) {
        size_t offset = i * N + i % N;
        uint8_t mask = (uint8_t)(1u << (i % 8));
        f->sig[offset] ^= mask;
        require(!memory_verify(f) && !reference(alg, f), "changed signature component");
        f->sig[offset] ^= mask;
    }
    f->msg[0] ^= 1;
    require(!memory_verify(f) && !reference(alg, f), "changed payment digest");
    f->msg[0] ^= 1;
    for (unsigned half = 0; half < 2; ++half) {
        f->pk[half * N] ^= 1;
        require(!memory_verify(f) && !reference(alg, f), "changed public key");
        f->pk[half * N] ^= 1;
    }
    uint64_t independent[ROUNDS], oqs[ROUNDS];
    panel(alg, cases, 0, 0); panel(alg, cases, 1, 0);
    for (unsigned i = 0; i < ROUNDS; ++i) {
        if (i & 1) {
            oqs[i] = panel(alg, cases, 1, i); independent[i] = panel(alg, cases, 0, i);
        } else {
            independent[i] = panel(alg, cases, 0, i); oqs[i] = panel(alg, cases, 1, i);
        }
    }
    printf("{\"status\":\"PASS\",\"profile\":\"%s\",\"liboqs\":\"%s\",\"compiler\":\"%s\",\"cpu\":%d,", alg->method_name, OQS_version(), __VERSION__, cpu);
    printf("\"keys\":%d,\"signature_B\":%d,\"component_B\":%d,\"component_mutations_rejected_by_both\":%d,", KEYS, SIG_BYTES, N, COMPONENTS);
    printf("\"file_source_steps_B\":[1,7,16],\"paired_panel_cpu_ns\":[");
    for (unsigned i = 0; i < ROUNDS; ++i)
        printf("%s{\"forward\":%" PRIu64 ",\"liboqs\":%" PRIu64 "}", i ? "," : "", independent[i], oqs[i]);
    printf("],\"verifications_per_panel\":%d,\"scope\":\"File-backed checks cover witness consumption. Timings use resident signatures and include four serial verifications per panel. Digests are synthetic. Whole-node RAM, device RAM, consensus integration and worst-case block CPU remain unmeasured.\"}\n", KEYS);
    OQS_SIG_free(alg);
    OQS_destroy();
    return 0;
}
