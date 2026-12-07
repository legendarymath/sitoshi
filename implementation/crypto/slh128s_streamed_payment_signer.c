/* Research signer for pure SLH-DSA-SHA2-128s, empty context, 32-byte payment digest.
 * The file descriptor represents a host receiving the signature. Only the test
 * harness reads back or allocates a complete signature. All keys are disposable.
 * This is a differential implementation test, not production wallet firmware. */
#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

enum { N = 16, FORS_HEIGHT = 12, FORS_TREES = 14, XMSS_HEIGHT = 9, LAYERS = 7,
       CHAINS = 35, SIG_BYTES = 7856, STACK_BYTES = 32768 };
enum domain { WOTS_HASH, WOTS_PK, TREE, FORS_TREE, FORS_ROOTS, WOTS_PRF, FORS_PRF };
typedef uint8_t byte;
typedef struct { unsigned layer; uint64_t tree; unsigned keypair; } position;
typedef struct {
    byte sk[4*N], payment[32], randomness[N];
    SHA256_CTX seeded;
    int sink, ok;
    unsigned pieces;
    uint64_t cpu_ns;
} signer;

static void require(int condition, const char *why) {
    if (!condition) { fprintf(stderr, "FAIL: %s\n", why); exit(1); }
}
static uint64_t thread_ns(void) {
    struct timespec t;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t) == 0, "thread CPU clock");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
static void be32(byte *p, uint32_t x) {
    for (int i = 3; i >= 0; --i) { p[i] = (byte)x; x >>= 8; }
}
static uint64_t read_be(const byte *p, unsigned length) {
    uint64_t x = 0;
    for (unsigned i = 0; i < length; ++i) x = (x << 8) | p[i];
    return x;
}
static void start_hash(const signer *s, SHA256_CTX *h, position pos,
                       enum domain type, unsigned field1, unsigned field2) {
    byte address[22];
    address[0] = (byte)pos.layer;
    be32(address + 1, (uint32_t)(pos.tree >> 32));
    be32(address + 5, (uint32_t)pos.tree);
    address[9] = (byte)type;
    be32(address + 10, pos.keypair);
    be32(address + 14, field1);
    be32(address + 18, field2);
    *h = s->seeded;
    SHA256_Update(h, address, sizeof(address));
}
static void finish_node(SHA256_CTX *h, byte *out) {
    byte full[SHA256_DIGEST_LENGTH];
    SHA256_Final(full, h);
    memcpy(out, full, N);
}
static void node_hash(const signer *s, position pos, enum domain type,
                      unsigned field1, unsigned field2, const byte *data,
                      size_t len, byte *out) {
    SHA256_CTX h;
    start_hash(s, &h, pos, type, field1, field2);
    SHA256_Update(&h, data, len);
    finish_node(&h, out);
}
static void emit(signer *s, const byte *node) {
    size_t used = 0;
    while (used < N) {
        ssize_t n = write(s->sink, node + used, N - used);
        if (n < 0 && errno == EINTR) continue;
        require(n > 0, "signature sink write");
        used += (size_t)n;
    }
    ++s->pieces;
}
static void message_prefix(SHA256_CTX *h, const signer *s) {
    const byte pure_empty_context[2] = {0, 0};
    SHA256_Update(h, pure_empty_context, 2);
    SHA256_Update(h, s->payment, sizeof(s->payment));
}
static void message_randomizer(const signer *s, byte *r) {
    byte pad[64], inner[32];
    SHA256_CTX h;
    memset(pad, 0x36, sizeof(pad));
    for (unsigned i = 0; i < N; ++i) pad[i] ^= s->sk[N+i];
    SHA256_Init(&h); SHA256_Update(&h, pad, sizeof(pad));
    SHA256_Update(&h, s->randomness, N); message_prefix(&h, s);
    SHA256_Final(inner, &h);
    for (unsigned i = 0; i < sizeof(pad); ++i) pad[i] ^= 0x36 ^ 0x5c;
    SHA256_Init(&h); SHA256_Update(&h, pad, sizeof(pad));
    SHA256_Update(&h, inner, sizeof(inner)); finish_node(&h, r);
}
static void message_indices(const signer *s, const byte *r, byte *digest) {
    SHA256_CTX h;
    byte inner[32];
    const byte counter[4] = {0};
    SHA256_Init(&h); SHA256_Update(&h, r, N);
    SHA256_Update(&h, s->sk + 2*N, 2*N); message_prefix(&h, s);
    SHA256_Final(inner, &h);
    SHA256_Init(&h); SHA256_Update(&h, r, N);
    SHA256_Update(&h, s->sk + 2*N, N); SHA256_Update(&h, inner, sizeof(inner));
    SHA256_Update(&h, counter, sizeof(counter)); SHA256_Final(digest, &h);
}
static void wots_lengths(const byte *message, byte *digits) {
    unsigned sum = 0;
    for (unsigned i = 0; i < 2*N; ++i) {
        digits[i] = (message[i/2] >> ((i & 1) ? 0 : 4)) & 15;
        sum += 15 - digits[i];
    }
    digits[32] = (byte)(sum >> 8);
    digits[33] = (byte)((sum >> 4) & 15);
    digits[34] = (byte)(sum & 15);
}
/* When signing, the same traversal emits a chain opening and computes the
 * chain endpoint. Endpoints flow directly into the WOTS public-key hash. */
static void wots_leaf(signer *s, position pos, unsigned index,
                      const byte *message, byte *out) {
    SHA256_CTX endpoints;
    byte digits[CHAINS], value[N];
    pos.keypair = index;
    if (message) wots_lengths(message, digits);
    start_hash(s, &endpoints, pos, WOTS_PK, 0, 0);
    for (unsigned chain = 0; chain < CHAINS; ++chain) {
        node_hash(s, pos, WOTS_PRF, chain, 0, s->sk, N, value);
        for (unsigned step = 0; step < 15; ++step) {
            if (message && digits[chain] == step) emit(s, value);
            node_hash(s, pos, WOTS_HASH, chain, step, value, N, value);
        }
        if (message && digits[chain] == 15) emit(s, value);
        SHA256_Update(&endpoints, value, N);
    }
    finish_node(&endpoints, out);
}
static void parent_hash(signer *s, position pos, int fors, unsigned height,
                        unsigned index, const byte *children, byte *out) {
    if (!fors) pos.keypair = 0;
    node_hash(s, pos, fors ? FORS_TREE : TREE, height, index, children, 2*N, out);
}
/* The requested subtree is disjoint from every other authentication sibling.
 * At most one pair of child nodes per recursion depth is resident here. */
static void subtree(signer *s, position pos, int fors, unsigned height,
                    unsigned index, byte *out) {
    if (height == 0) {
        if (fors) {
            node_hash(s, pos, FORS_PRF, 0, index, s->sk, N, out);
            node_hash(s, pos, FORS_TREE, 0, index, out, N, out);
        } else wots_leaf(s, pos, index, NULL, out);
        return;
    }
    byte children[2*N];
    subtree(s, pos, fors, height-1, 2*index, children);
    subtree(s, pos, fors, height-1, 2*index+1, children+N);
    parent_hash(s, pos, fors, height, index, children, out);
}
static void emit_path(signer *s, position pos, int fors, unsigned index,
                      unsigned height, byte *current) {
    for (unsigned level = 0; level < height; ++level) {
        byte children[2*N];
        unsigned side = index & 1;
        byte *sibling = children + (1-side)*N;
        subtree(s, pos, fors, level, index ^ 1, sibling);
        emit(s, sibling);
        memcpy(children + side*N, current, N);
        index >>= 1;
        parent_hash(s, pos, fors, level+1, index, children, current);
    }
}
static void *sign_stream(void *argument) {
    signer *s = argument;
    byte padded_seed[64] = {0}, r[N], digest[32], root[N];
    uint64_t start = thread_ns();
    memcpy(padded_seed, s->sk+2*N, N);
    SHA256_Init(&s->seeded); SHA256_Update(&s->seeded, padded_seed, sizeof(padded_seed));
    message_randomizer(s, r); emit(s, r); message_indices(s, r, digest);
    position pos = {0, read_be(digest+21, 7) & ((UINT64_C(1)<<54)-1),
                    (unsigned)read_be(digest+28, 2) & 511};
    SHA256_CTX roots;
    start_hash(s, &roots, pos, FORS_ROOTS, 0, 0);
    for (unsigned tree = 0; tree < FORS_TREES; ++tree) {
        unsigned pair = 3*(tree/2);
        unsigned local = (tree & 1) ? (((unsigned)digest[pair+1] & 15)<<8) | digest[pair+2]
                                    : ((unsigned)digest[pair]<<4) | (digest[pair+1]>>4);
        unsigned index = (tree << FORS_HEIGHT) | local;
        node_hash(s, pos, FORS_PRF, 0, index, s->sk, N, root);
        emit(s, root);
        node_hash(s, pos, FORS_TREE, 0, index, root, N, root);
        emit_path(s, pos, 1, index, FORS_HEIGHT, root);
        SHA256_Update(&roots, root, N);
    }
    finish_node(&roots, root);
    for (unsigned layer = 0; layer < LAYERS; ++layer) {
        pos.layer = layer;
        wots_leaf(s, pos, pos.keypair, root, root);
        emit_path(s, pos, 0, pos.keypair, XMSS_HEIGHT, root);
        pos.keypair = (unsigned)(pos.tree & 511);
        pos.tree >>= XMSS_HEIGHT;
    }
    s->ok = memcmp(root, s->sk+3*N, N) == 0;
    s->cpu_ns = thread_ns() - start;
    return NULL;
}

/* Reference-only entropy hook. Installed after all test keys have been made.
 * The test fails if liboqs consumes a different amount of signing entropy. */
static byte tape[N];
static size_t tape_used;
static void reference_random(byte *out, size_t length) {
    require(length <= sizeof(tape)-tape_used, "reference signing entropy overflow");
    memcpy(out, tape+tape_used, length); tape_used += length;
}
static void guarded_run(signer *s) {
    long page = sysconf(_SC_PAGESIZE);
    require(page > 0 && STACK_BYTES % (size_t)page == 0, "page-aligned stack budget");
    size_t size = STACK_BYTES + 2*(size_t)page;
    byte *mapping = mmap(NULL, size, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    require(mapping != MAP_FAILED, "guard mapping");
    require(mprotect(mapping+page, STACK_BYTES, PROT_READ|PROT_WRITE) == 0, "stack protection");
    pthread_attr_t attr;
    pthread_t worker;
    require(pthread_attr_init(&attr) == 0, "pthread attributes");
    require(pthread_attr_setstack(&attr, mapping+page, STACK_BYTES) == 0, "stack budget");
    require(pthread_create(&worker, &attr, sign_stream, s) == 0, "start signer");
    require(pthread_join(worker, NULL) == 0, "join signer");
    require(pthread_attr_destroy(&attr) == 0 && munmap(mapping, size) == 0, "release mapping");
}
int main(void) {
    cpu_set_t allowed, one;
    require(sched_getaffinity(0, sizeof(allowed), &allowed) == 0, "read affinity");
    int cpu = 0;
    while (cpu < CPU_SETSIZE && !CPU_ISSET(cpu, &allowed)) ++cpu;
    require(cpu < CPU_SETSIZE, "available CPU");
    CPU_ZERO(&one); CPU_SET(cpu, &one);
    require(sched_setaffinity(0, sizeof(one), &one) == 0, "pin reference and signer");
    OQS_init();
    OQS_SIG *alg = OQS_SIG_new("SLH_DSA_PURE_SHA2_128S");
    require(alg && alg->length_public_key == 32 && alg->length_secret_key == 64 &&
            alg->length_signature == SIG_BYTES, "named pure SLH-DSA suite");
    signer jobs[2] = {0};
    byte pk[2][32], reference[SIG_BYTES], received[SIG_BYTES];
    uint64_t reference_ns[2];
    for (unsigned i = 0; i < 2; ++i) {
        require(OQS_SIG_keypair(alg, pk[i], jobs[i].sk) == OQS_SUCCESS, "enroll test key");
        require(memcmp(pk[i], jobs[i].sk+2*N, 2*N) == 0, "embedded enrollment key");
    }
    require(memcmp(pk[0], pk[1], sizeof(pk[0])) != 0, "distinct enrollments");
    OQS_randombytes_custom_algorithm(reference_random);
    for (unsigned i = 0; i < 2; ++i) {
        signer *s = &jobs[i];
        for (unsigned j = 0; j < sizeof(s->payment); ++j) s->payment[j] = (byte)(17*i+9*j);
        for (unsigned j = 0; j < N; ++j) tape[j] = s->randomness[j] = (byte)(61*i+7*j);
        FILE *host = tmpfile();
        require(host != NULL, "open external capture");
        s->sink = fileno(host);
        if (i == 1) guarded_run(s);
        size_t length = 0; tape_used = 0;
        uint64_t start = thread_ns();
        require(OQS_SIG_sign(alg, reference, &length, s->payment, sizeof(s->payment), s->sk) == OQS_SUCCESS, "reference signing");
        reference_ns[i] = thread_ns()-start;
        require(tape_used == N && length == SIG_BYTES, "reference output and randomness");
        if (i == 0) guarded_run(s);
        struct stat info;
        require(s->ok && s->pieces*N == SIG_BYTES, "root and complete component count");
        require(fstat(s->sink, &info) == 0 && info.st_size == SIG_BYTES, "stream length");
        require(fseek(host, 0, SEEK_SET) == 0 && fread(received, 1, sizeof(received), host) == sizeof(received), "host readback");
        require(fclose(host) == 0, "capture close");
        require(memcmp(reference, received, SIG_BYTES) == 0, "byte-exact reference signature");
        require(OQS_SIG_verify(alg, s->payment, 32, received, SIG_BYTES, pk[i]) == OQS_SUCCESS, "independent verifier");
        require(OQS_SIG_verify(alg, s->payment, 32, received, SIG_BYTES, pk[1-i]) != OQS_SUCCESS, "wrong key control");
        s->payment[0] ^= 1;
        require(OQS_SIG_verify(alg, s->payment, 32, received, SIG_BYTES, pk[i]) != OQS_SUCCESS, "changed payment control");
        s->payment[0] ^= 1; received[SIG_BYTES-1] ^= 1;
        require(OQS_SIG_verify(alg, s->payment, 32, received, SIG_BYTES, pk[i]) != OQS_SUCCESS, "changed path control");
    }
    printf("{\"status\":\"PASS\",\"suite\":\"%s\",\"liboqs\":\"%s\",\"cpu\":%d,\"exact_matches\":2,\"negative_controls_rejected\":6,\"signature_B\":%u,\"sink_component_B\":%u,\"components_per_signature\":%u,\"worker_stack_budget_B\":%u,\"worker_argument_B\":%zu,\"stream_cpu_ns\":[%" PRIu64 ",%" PRIu64 "],\"liboqs_cpu_ns\":[%" PRIu64 ",%" PRIu64 "],\"scope\":\"Linux worker with a host file sink. CPU time includes component writes. The mapping is a stack cap, not measured high water. Device RAM, allocator internals, physical leakage and production transaction parsing remain unmeasured.\"}\n", alg->method_name, OQS_version(), cpu, (unsigned)SIG_BYTES, (unsigned)N, jobs[0].pieces, (unsigned)STACK_BYTES, sizeof(signer), jobs[0].cpu_ns, jobs[1].cpu_ns, reference_ns[0], reference_ns[1]);
    OQS_SIG_free(alg); OQS_destroy();
    return 0;
}
