"""Run a native, element-at-a-time SLH-DSA-SHA2-128s signer on ephemeral keys.

The parent plays the transport receiver and checks the result with stock liboqs.
The C child receives a test secret key and a 32-byte payment digest on stdin.
Its stdout is exclusively the signature. This is a measurement implementation.
"""
import hashlib
import json
import os
import platform
import shutil
import subprocess
import tempfile
from pathlib import Path

import oqs


NATIVE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>
#include <openssl/sha.h>

enum { N = 16, FORS_HEIGHT = 12, FORS_TREES = 14, XMSS_HEIGHT = 9,
       LAYERS = 7, WOTS_LEN = 35, STACK_SIZE = 1024 * 1024, STACK_PAINT = 0xa5 };
enum { WOTS_HASH, WOTS_PK, HASH_TREE, FORS_TREE, FORS_ROOTS, WOTS_PRF, FORS_PRF };
typedef unsigned char byte;
typedef struct {
    byte sk[64], message[32];
    SHA256_CTX seeded;
    unsigned writes;
    uint64_t cpu_ns;
    const volatile byte *stack_base;
    size_t stack_watermark_bytes;
    int ok;
} signer;

typedef struct { unsigned layer; uint64_t tree; } location;

static void be32(byte *p, uint32_t v) {
    for (int i = 3; i >= 0; --i) { p[i] = (byte)v; v >>= 8; }
}

static uint64_t read_be(const byte *p, unsigned n) {
    uint64_t v = 0;
    for (unsigned i = 0; i < n; ++i) v = (v << 8) | p[i];
    return v;
}

static void begin_address(SHA256_CTX *h, const signer *s, location loc,
                          unsigned type, unsigned key, unsigned height, unsigned index) {
    byte a[22];
    a[0] = (byte)loc.layer;
    for (int i = 8; i >= 1; --i) { a[i] = (byte)loc.tree; loc.tree >>= 8; }
    a[9] = (byte)type;
    be32(a + 10, key);
    be32(a + 14, height);
    be32(a + 18, index);
    *h = s->seeded;
    SHA256_Update(h, a, sizeof(a));
}

static void finish16(SHA256_CTX *h, byte out[N]) {
    byte digest[32];
    SHA256_Final(digest, h);
    memcpy(out, digest, N);
}

static void hash_one(const signer *s, location loc, unsigned type, unsigned key,
                     unsigned height, unsigned index, const byte in[N], byte out[N]) {
    SHA256_CTX h;
    begin_address(&h, s, loc, type, key, height, index);
    SHA256_Update(&h, in, N);
    finish16(&h, out);
}

static void emit(signer *s, const byte value[N]) {
    ssize_t count;
    do { count = write(STDOUT_FILENO, value, N); } while (count < 0 && errno == EINTR);
    if (count != N) _exit(20);
    ++s->writes;
}

/* Pure, empty-context SLH-DSA. The deterministic randomizer uses PK.seed. */
static void message_indices(const signer *s, byte randomizer[N], byte indices[32]) {
    byte pad[64], message[34] = {0}, inner[32], hashed[32], counter[4] = {0};
    SHA256_CTX h;
    memcpy(message + 2, s->message, 32);
    memset(pad, 0x36, sizeof(pad));
    for (unsigned i = 0; i < N; ++i) pad[i] ^= s->sk[N + i];
    SHA256_Init(&h);
    SHA256_Update(&h, pad, sizeof(pad));
    SHA256_Update(&h, s->sk + 2*N, N);
    SHA256_Update(&h, message, sizeof(message));
    SHA256_Final(inner, &h);
    for (unsigned i = 0; i < sizeof(pad); ++i) pad[i] ^= 0x36 ^ 0x5c;
    SHA256_Init(&h);
    SHA256_Update(&h, pad, sizeof(pad));
    SHA256_Update(&h, inner, sizeof(inner));
    finish16(&h, randomizer);

    SHA256_Init(&h);
    SHA256_Update(&h, randomizer, N);
    SHA256_Update(&h, s->sk + 2*N, 2*N);
    SHA256_Update(&h, message, sizeof(message));
    SHA256_Final(hashed, &h);
    SHA256_Init(&h);
    SHA256_Update(&h, randomizer, N);
    SHA256_Update(&h, s->sk + 2*N, N);
    SHA256_Update(&h, hashed, sizeof(hashed));
    SHA256_Update(&h, counter, sizeof(counter));
    SHA256_Final(indices, &h);
}

static void wots_digits(const byte root[N], byte digits[WOTS_LEN]) {
    unsigned sum = 0;
    for (unsigned i = 0; i < N; ++i) {
        digits[2*i] = root[i] >> 4;
        digits[2*i + 1] = root[i] & 15;
        sum += 30 - digits[2*i] - digits[2*i + 1];
    }
    digits[32] = (byte)(sum >> 8);
    digits[33] = (byte)((sum >> 4) & 15);
    digits[34] = (byte)(sum & 15);
}

/* Feed each chain end directly to the public-key hash. At the signing leaf,
   write the selected chain value while it is already in the working register. */
static void wots_leaf(signer *s, location loc, unsigned leaf, const byte *digits,
                      byte out[N]) {
    SHA256_CTX pk_hash;
    begin_address(&pk_hash, s, loc, WOTS_PK, leaf, 0, 0);
    for (unsigned chain = 0; chain < WOTS_LEN; ++chain) {
        byte value[N];
        hash_one(s, loc, WOTS_PRF, leaf, chain, 0, s->sk, value);
        for (unsigned step = 0; ; ++step) {
            if (digits && digits[chain] == step) emit(s, value);
            if (step == 15) break;
            hash_one(s, loc, WOTS_HASH, leaf, chain, step, value, value);
        }
        SHA256_Update(&pk_hash, value, N);
    }
    finish16(&pk_hash, out);
}

/* Keep one pending left child and one authentication node per tree level.
   FORS uses a global node index across trees. XMSS restarts it in each tree. */
static void sign_tree(signer *s, location loc, unsigned type, unsigned key,
                      unsigned base, unsigned target, const byte *digits, byte root[N]) {
    byte left[FORS_HEIGHT][N], auth[FORS_HEIGHT][N];
    const unsigned height = type == FORS_TREE ? FORS_HEIGHT : XMSS_HEIGHT;
    unsigned auth_mask = 0;
    for (unsigned leaf = 0; leaf < (1u << height); ++leaf) {
        byte node[N];
        if (type == FORS_TREE) {
            hash_one(s, loc, FORS_PRF, key, 0, base + leaf, s->sk, node);
            if (leaf == target) emit(s, node);
            hash_one(s, loc, FORS_TREE, key, 0, base + leaf, node, node);
        } else {
            wots_leaf(s, loc, leaf, leaf == target ? digits : NULL, node);
        }
        for (unsigned h = 0; ; ++h) {
            if (h == height) { memcpy(root, node, N); break; }
            unsigned index = leaf >> h;
            if (index == ((target >> h) ^ 1u)) {
                memcpy(auth[h], node, N);
                auth_mask |= 1u << h;
            }
            if (!(index & 1u)) { memcpy(left[h], node, N); break; }
            SHA256_CTX pair;
            begin_address(&pair, s, loc, type, key, h + 1, (base + leaf) >> (h + 1));
            SHA256_Update(&pair, left[h], N);
            SHA256_Update(&pair, node, N);
            finish16(&pair, node);
        }
    }
    if (auth_mask != (1u << height) - 1u) _exit(21);
    for (unsigned h = 0; h < height; ++h) emit(s, auth[h]);
}

static uint64_t thread_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) _exit(22);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static void *sign_payment(void *arg) {
    signer *s = arg;
    uint64_t start = thread_ns();
    byte block[64] = {0}, randomizer[N], indices[32], root[N], digits[WOTS_LEN];
    memcpy(block, s->sk + 2*N, N);
    SHA256_Init(&s->seeded);
    SHA256_Update(&s->seeded, block, sizeof(block));
    message_indices(s, randomizer, indices);
    emit(s, randomizer);
    location loc = {0, read_be(indices + 21, 7) & ((UINT64_C(1) << 54) - 1)};
    unsigned leaf = (unsigned)read_be(indices + 28, 2) & 511u;
    SHA256_CTX forest;
    begin_address(&forest, s, loc, FORS_ROOTS, leaf, 0, 0);
    for (unsigned t = 0; t < FORS_TREES; ++t) {
        unsigned target = 0;
        for (unsigned j = 0; j < FORS_HEIGHT; ++j) {
            unsigned bit = t * FORS_HEIGHT + j;
            target = (target << 1) | ((indices[bit / 8] >> (7 - bit % 8)) & 1u);
        }
        sign_tree(s, loc, FORS_TREE, leaf, t << FORS_HEIGHT, target, NULL, root);
        SHA256_Update(&forest, root, N);
    }
    finish16(&forest, root);
    for (loc.layer = 0; loc.layer < LAYERS; ++loc.layer) {
        wots_digits(root, digits);
        sign_tree(s, loc, HASH_TREE, 0, 0, leaf, digits, root);
        leaf = (unsigned)(loc.tree & 511u);
        loc.tree >>= XMSS_HEIGHT;
    }
    s->ok = s->writes == 491 && !memcmp(root, s->sk + 3*N, N);
    s->cpu_ns = thread_ns() - start;

    /* Thread teardown can discard unused stack pages and erase their paint. */
    size_t first = 0;
    while (first < STACK_SIZE && s->stack_base[first] == STACK_PAINT) ++first;
    s->stack_watermark_bytes = (size_t)STACK_SIZE - first;
    return NULL;
}

int main(void) {
    signer s = {0};
    if (fread(s.sk, 1, sizeof(s.sk), stdin) != sizeof(s.sk) ||
        fread(s.message, 1, sizeof(s.message), stdin) != sizeof(s.message)) return 2;
    long page = sysconf(_SC_PAGESIZE);
    if (page <= 0) return 3;
    size_t extent = STACK_SIZE + (size_t)page;
    byte *mapping = mmap(NULL, extent, PROT_READ | PROT_WRITE,
                         MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mapping == MAP_FAILED || mprotect(mapping, (size_t)page, PROT_NONE)) return 4;
    byte *stack = mapping + page;
    memset(stack, STACK_PAINT, STACK_SIZE);
    s.stack_base = stack;
    pthread_attr_t attr;
    pthread_t worker;
    if (pthread_attr_init(&attr) || pthread_attr_setstack(&attr, stack, STACK_SIZE) ||
        pthread_create(&worker, &attr, sign_payment, &s) || pthread_join(worker, NULL)) return 5;
    fprintf(stderr, "{\"writes\":%u,\"cpu_ns\":%" PRIu64 ",\"stack_watermark_bytes\":%zu,\"caller_state_bytes\":%zu}\n",
            s.writes, s.cpu_ns, s.stack_watermark_bytes, sizeof(s));
    pthread_attr_destroy(&attr);
    munmap(mapping, extent);
    return s.ok ? 0 : 6;
}
'''


def mechanism():
    for name in oqs.get_enabled_sig_mechanisms():
        normalized = ''.join(c for c in name.upper() if c.isalnum())
        if normalized in {'SLHDSASHA2128S', 'SLHDSAPURESHA2128S', 'SLHDSASHA2128SPURE'}:
            return name
    raise RuntimeError('Pure SLH-DSA-SHA2-128s missing from enabled liboqs mechanisms')


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def run():
    require(platform.system() == 'Linux' and platform.machine().lower() in
            {'x86_64', 'aarch64', 'riscv64'}, 'Stack watermark requires a supported downward-growing Linux ABI')
    name = mechanism()
    cc = shutil.which('cc') or shutil.which('gcc')
    require(cc, 'C compiler unavailable')
    rows = []
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / 'sign.c'
        binary = Path(temp) / 'sign'
        source.write_text(NATIVE, encoding='utf-8')
        subprocess.run([cc, '-std=c11', '-O2', '-Wno-deprecated-declarations', str(source),
                        '-o', str(binary), '-pthread', '-lcrypto'], check=True)
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
        with oqs.Signature(name) as oracle:
            fixtures = []
            for _ in range(2):
                pk = oracle.generate_keypair()
                sk = oracle.export_secret_key()
                require(len(sk) == 64 and len(pk) == 32 and sk[32:] == pk, 'Unexpected key layout')
                fixtures.append((sk, pk))
            require(fixtures[0][1] != fixtures[1][1], 'Key generation repeated a public key')
            digests = [hashlib.sha256(f'Sitoshi SLH payment fixture {i}'.encode()).digest() for i in range(2)]
            first_signature = None
            for k, m in [(0, 0), (1, 1), (0, 1), (1, 0), (0, 0)]:
                sk, pk = fixtures[k]
                child = subprocess.run([str(binary)], input=sk + digests[m], capture_output=True, timeout=60)
                require(child.returncode == 0, f'Native signer failed ({child.returncode}): {child.stderr[-400:]!r}')
                sig = child.stdout
                row = json.loads(child.stderr)
                require(len(sig) == 7856 and row['writes'] == 491, 'Signature framing mismatch')
                watermark = row['stack_watermark_bytes']
                require(0 < watermark < 1024 * 1024, f'Invalid stack watermark ({watermark} bytes)')
                require(row['cpu_ns'] > 0, f"Invalid signing thread CPU time ({row['cpu_ns']} ns)")
                require(oracle.verify(digests[m], sig, pk), 'Stock verifier rejected native signature')
                require(not oracle.verify(digests[1-m], sig, pk), 'Wrong payment accepted')
                require(not oracle.verify(digests[m], sig, fixtures[1-k][1]), 'Wrong public key accepted')
                if (k, m) == (0, 0):
                    if first_signature is None:
                        first_signature = sig
                    else:
                        require(sig == first_signature, 'Deterministic replay changed signature bytes')
                rows.append(dict(row, key_index=k, digest_index=m))
    print(json.dumps({'status': 'PASS', 'mechanism': name, 'machine': platform.machine(),
                      'pinned_cpu': cpu, 'signature_bytes': 7856, 'emit_bytes': 16, 'rows': rows,
                      'scope': 'Fresh Linux process per sample. Thread CPU includes element writes and ends before the stack scan. The worker samples its painted stack before exit, including pthread startup and library calls. Caller state is reported separately. The parent buffers the signature for the stock oracle. Heap, device RAM and physical leakage were not measured.'}, sort_keys=True))


if __name__ == '__main__':
    run()
