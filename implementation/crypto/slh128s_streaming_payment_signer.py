"""Sign stock pure SLH-DSA-SHA2-128s payments with a bounded native stack.

Run with the Sitoshi Python environment on Linux. The signer emits records into
an unpublished temporary file. The caller consumes it only after success. The
stack measurement includes pthread startup and excludes the host's file cache.
The paired baseline uses the same signer with a whole-signature stack buffer.
"""
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import tempfile

import oqs


NATIVE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <openssl/sha.h>
#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

typedef uint8_t Byte;
enum { N = 16, SIG_BYTES = 7856, STACK_BYTES = 32768 };
typedef struct { SHA256_CTX prefix; const Byte *sk_seed; } Engine;
typedef struct {
    const Engine *engine;
    unsigned layer, fors, keypair;
    uint64_t tree;
} Tree;
typedef struct { int fd, failed; size_t used; Byte *buffer; } Sink;

static void be32(Byte *dst, uint32_t value) {
    for (int i = 3; i >= 0; --i) { dst[i] = (Byte)value; value >>= 8; }
}

static void put_all(Sink *out, const Byte *p, size_t size) {
    while (size) {
        ssize_t n = write(out->fd, p, size);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) { out->failed = 1; return; }
        p += n;
        size -= (size_t)n;
    }
}

static void emit(Sink *out, const Byte value[N]) {
    if (out->failed) return;
    if (out->used > SIG_BYTES - N) { out->failed = 1; return; }
    if (out->buffer) memcpy(out->buffer + out->used, value, N);
    else put_all(out, value, N);
    if (!out->failed) out->used += N;
}

/* FIPS 205 SHA2 compressed address, followed by the hash input. */
static void begin_hash(const Tree *t, unsigned type, unsigned keypair,
                       unsigned field1, unsigned field2, SHA256_CTX *ctx) {
    Byte address[22];
    address[0] = (Byte)t->layer;
    be32(address + 1, (uint32_t)(t->tree >> 32));
    be32(address + 5, (uint32_t)t->tree);
    address[9] = (Byte)type;
    be32(address + 10, keypair);
    be32(address + 14, field1);
    be32(address + 18, field2);
    *ctx = t->engine->prefix;
    SHA256_Update(ctx, address, sizeof(address));
}

static void finish_n(SHA256_CTX *ctx, Byte out[N]) {
    Byte digest[32];
    SHA256_Final(digest, ctx);
    memcpy(out, digest, N);
}

static void tweak(const Tree *t, unsigned type, unsigned keypair, unsigned a,
                  unsigned b, const Byte *input, size_t size, Byte out[N]) {
    SHA256_CTX ctx;
    begin_hash(t, type, keypair, a, b, &ctx);
    SHA256_Update(&ctx, input, size);
    finish_n(&ctx, out);
}

/* Sign at the requested chain positions and absorb each endpoint immediately. */
static void wots_leaf(const Tree *t, unsigned index, const Byte *digits,
                      Sink *sink, Byte leaf[N]) {
    SHA256_CTX endpoints;
    begin_hash(t, 1, index, 0, 0, &endpoints);
    for (unsigned chain = 0; chain < 35; ++chain) {
        Byte x[N];
        tweak(t, 5, index, chain, 0, t->engine->sk_seed, N, x);
        for (unsigned j = 0; j <= 15; ++j) {
            if (digits && j == digits[chain]) emit(sink, x);
            if (j < 15) tweak(t, 0, index, chain, j, x, N, x);
        }
        SHA256_Update(&endpoints, x, N);
    }
    finish_n(&endpoints, leaf);
}

static void fors_leaf(const Tree *t, unsigned index, Sink *sink, Byte leaf[N]) {
    Byte secret[N];
    tweak(t, 6, t->keypair, 0, index, t->engine->sk_seed, N, secret);
    if (sink) emit(sink, secret);
    tweak(t, 3, t->keypair, 0, index, secret, N, leaf);
}

static void parent(const Tree *t, unsigned height, unsigned index,
                   const Byte *left, const Byte *right, Byte root[N]) {
    Byte pair[2 * N];
    memcpy(pair, left, N);
    memcpy(pair + N, right, N);
    tweak(t, t->fors ? 3 : 2, t->fors ? t->keypair : 0, height, index,
          pair, sizeof(pair), root);
}

static void subtree(const Tree *t, unsigned height, unsigned index, Byte root[N]) {
    if (height == 0) {
        if (t->fors) fors_leaf(t, index, NULL, root);
        else wots_leaf(t, index, NULL, NULL, root);
        return;
    }
    Byte left[N], right[N];
    subtree(t, height - 1, index * 2, left);
    subtree(t, height - 1, index * 2 + 1, right);
    parent(t, height, index, left, right, root);
}

static void auth_path(const Tree *t, unsigned height, unsigned index,
                      Sink *sink, Byte root[N]) {
    for (unsigned h = 0; h < height && !sink->failed; ++h) {
        Byte sibling[N];
        subtree(t, h, index ^ 1u, sibling);
        emit(sink, sibling);
        if (index & 1) parent(t, h + 1, index >> 1, sibling, root, root);
        else parent(t, h + 1, index >> 1, root, sibling, root);
        index >>= 1;
    }
}

static void wots_digits(const Byte message[N], Byte digits[35]) {
    unsigned checksum = 0;
    for (unsigned i = 0; i < N; ++i) {
        digits[2*i] = message[i] >> 4;
        digits[2*i+1] = message[i] & 15;
        checksum += 30u - digits[2*i] - digits[2*i+1];
    }
    digits[32] = checksum >> 8;
    digits[33] = (checksum >> 4) & 15;
    digits[34] = checksum & 15;
}

/* Deterministic FIPS 205 option, opt_rand = PK.seed. M' includes the pure
   mode byte and the empty context length before the 32-byte payment digest. */
static void message_hashes(const Byte sk[64], const Byte payment[32],
                           Byte randomizer[N], Byte selection[32]) {
    Byte inner[32], hashed[32], pad[64], msg[34] = {0}, counter[4] = {0};
    SHA256_CTX ctx;
    memcpy(msg + 2, payment, 32);
    memset(pad, 0x36, sizeof(pad));
    for (unsigned i = 0; i < N; ++i) pad[i] ^= sk[N+i];
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, pad, sizeof(pad));
    SHA256_Update(&ctx, sk + 2*N, N);
    SHA256_Update(&ctx, msg, sizeof(msg));
    SHA256_Final(inner, &ctx);
    for (unsigned i = 0; i < sizeof(pad); ++i) pad[i] ^= 0x36 ^ 0x5c;
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, pad, sizeof(pad));
    SHA256_Update(&ctx, inner, sizeof(inner));
    finish_n(&ctx, randomizer);
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, randomizer, N);
    SHA256_Update(&ctx, sk + 2*N, 2*N);
    SHA256_Update(&ctx, msg, sizeof(msg));
    SHA256_Final(hashed, &ctx);
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, randomizer, N);
    SHA256_Update(&ctx, sk + 2*N, N);
    SHA256_Update(&ctx, hashed, sizeof(hashed));
    SHA256_Update(&ctx, counter, sizeof(counter));
    SHA256_Final(selection, &ctx);
}

static int sign_payment(const Byte sk[64], const Byte payment[32], Sink *sink) {
    Byte padded_seed[64] = {0}, randomizer[N], selection[32], root[N];
    Engine e;
    e.sk_seed = sk;
    memcpy(padded_seed, sk + 2*N, N);
    SHA256_Init(&e.prefix);
    SHA256_Update(&e.prefix, padded_seed, sizeof(padded_seed));
    message_hashes(sk, payment, randomizer, selection);
    emit(sink, randomizer);
    if (sink->failed) return 0;
    uint64_t tree = 0;
    for (unsigned i = 21; i < 28; ++i) tree = (tree << 8) | selection[i];
    tree &= (UINT64_C(1) << 54) - 1;
    unsigned leaf = ((unsigned)selection[28] << 8 | selection[29]) & 511;
    Tree t = {.engine=&e, .layer=0, .fors=1, .keypair=leaf, .tree=tree};
    SHA256_CTX roots;
    begin_hash(&t, 4, leaf, 0, 0, &roots);
    for (unsigned k = 0; k < 14; ++k) {
        unsigned index = 0;
        for (unsigned j = 12*k; j < 12*k + 12; ++j)
            index = 2*index + ((selection[j/8] >> (7-j%8)) & 1);
        index += k << 12;
        fors_leaf(&t, index, sink, root);
        auth_path(&t, 12, index, sink, root);
        if (sink->failed) return 0;
        SHA256_Update(&roots, root, N);
    }
    finish_n(&roots, root);
    t.fors = 0;
    for (unsigned layer = 0; layer < 7; ++layer) {
        Byte digits[35];
        t.layer = layer;
        t.tree = tree;
        wots_digits(root, digits);
        wots_leaf(&t, leaf, digits, sink, root);
        auth_path(&t, 9, leaf, sink, root);
        if (sink->failed) return 0;
        leaf = (unsigned)(tree & 511);
        tree >>= 9;
    }
    return sink->used == SIG_BYTES && memcmp(root, sk + 3*N, N) == 0;
}

__attribute__((noinline)) static int buffered(const Byte *sk, const Byte *msg, int fd) {
    Byte signature[SIG_BYTES];
    Sink sink = {.fd=fd, .buffer=signature};
    if (!sign_payment(sk, msg, &sink)) return 0;
    put_all(&sink, signature, sizeof(signature));
    return !sink.failed;
}

typedef struct {
    const Byte *sk, *msg;
    Byte *stack;
    int fd, use_buffer, ok;
    size_t touched;
    uint64_t ns;
} Trial;

static void *worker(void *arg) {
    Trial *trial = arg;
    struct timespec start, end;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &start)) return NULL;
    if (trial->use_buffer) trial->ok = buffered(trial->sk, trial->msg, trial->fd);
    else {
        Sink sink = {.fd=trial->fd};
        trial->ok = sign_payment(trial->sk, trial->msg, &sink);
    }
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &end)) { trial->ok = 0; return NULL; }
    trial->ns = (uint64_t)((end.tv_sec-start.tv_sec)*INT64_C(1000000000)
                            + end.tv_nsec-start.tv_nsec);
    /* Linux downward-growing stacks on the measured platforms. Scan before
       pthread teardown. Untouched paint can underestimate reserved frames. */
    const volatile Byte *paint = trial->stack;
    size_t i = 0;
    while (i < STACK_BYTES && paint[i] == 0xa5) ++i;
    trial->touched = STACK_BYTES - i;
    return NULL;
}

int run_trial(const Byte *sk, const Byte *msg, int fd, int use_buffer,
              size_t *touched, uint64_t *ns) {
    long page = sysconf(_SC_PAGESIZE);
    if (page <= 0 || STACK_BYTES % page) return -1;
    size_t span = STACK_BYTES + 2*(size_t)page;
    Byte *region = mmap(NULL, span, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    if (region == MAP_FAILED) return -1;
    Byte *stack = region + page;
    int result = -1;
    pthread_attr_t attr;
    if (mprotect(stack, STACK_BYTES, PROT_READ|PROT_WRITE)) goto done;
    memset(stack, 0xa5, STACK_BYTES);
    if (pthread_attr_init(&attr)) goto done;
    Trial trial = {.sk=sk, .msg=msg, .stack=stack, .fd=fd, .use_buffer=use_buffer};
    pthread_t thread;
    if (!pthread_attr_setstack(&attr, stack, STACK_BYTES) &&
        !pthread_create(&thread, &attr, worker, &trial)) {
        if (pthread_join(thread, NULL)) abort();
        *touched = trial.touched;
        *ns = trial.ns;
        result = trial.ok;
    }
    pthread_attr_destroy(&attr);
done:
    munmap(region, span);
    return result;
}
'''


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    method = 'SLH_DSA_PURE_SHA2_128S'
    cc = os.environ.get('CC', 'cc')
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / 'signer.c'
        shared = Path(tmp) / 'signer.so'
        source.write_text(NATIVE, encoding='utf-8')
        subprocess.run([cc, '-std=c11', '-O2', '-fPIC', '-shared', '-pthread', str(source), '-lcrypto', '-o', str(shared)], check=True)
        library = ct.CDLL(str(shared))
        run = library.run_trial
        run.argtypes = [ct.c_char_p, ct.c_char_p, ct.c_int, ct.c_int, ct.POINTER(ct.c_size_t), ct.POINTER(ct.c_uint64)]
        run.restype = ct.c_int
        rows = []
        for fixture in range(4):
            payment = hashlib.sha256(f'Sitoshi SLH streaming payment {fixture}'.encode()).digest()
            with oqs.Signature(method) as oracle:
                pk = oracle.generate_keypair()
                sk = oracle.export_secret_key()
                if len(pk) != 32 or len(sk) != 64 or sk[32:] != pk:
                    raise ValueError('Unexpected SLH-DSA key representation')
                if not oracle.verify(payment, oracle.sign(payment), pk):
                    raise ValueError('Stock signing control failed')
                signatures = []
                for buffered in ([0, 1] if fixture % 2 == 0 else [1, 0]):
                    touched, ns = ct.c_size_t(), ct.c_uint64()
                    with tempfile.TemporaryFile(dir=tmp) as output:
                        ok = run(sk, payment, output.fileno(), buffered, ct.byref(touched), ct.byref(ns))
                        if ok != 1:
                            raise RuntimeError(f'Native signer or stack setup failed, rc={ok}')
                        output.seek(0)
                        signature = output.read()
                    if len(signature) != 7856 or not oracle.verify(payment, signature, pk):
                        raise ValueError(f'Fixture {fixture} failed independent stock verification')
                    changed_payment = bytes([payment[0] ^ 1]) + payment[1:]
                    changed_signature = signature[:-1] + bytes([signature[-1] ^ 1])
                    if oracle.verify(changed_payment, signature, pk) or oracle.verify(payment, changed_signature, pk):
                        raise ValueError('Stock verifier accepted a changed fixture')
                    signatures.append(signature)
                    rows.append({'fixture': fixture, 'mode': 'buffered' if buffered else 'streaming', 'stack_paint_B': touched.value, 'sign_and_output_thread_cpu_ns': ns.value, 'signature_B': len(signature)})
                if signatures[0] != signatures[1]:
                    raise ValueError('Output modes disagree on deterministic signature bytes')
                if run(sk, payment, -1, 0, ct.byref(touched), ct.byref(ns)) != 0:
                    raise ValueError('Streaming signer failed to report output error')
        savings = []
        for fixture in range(4):
            heights = {r['mode']: r['stack_paint_B'] for r in rows if r['fixture'] == fixture}
            savings.append(heights['buffered'] - heights['streaming'])
        print(json.dumps({'status': 'PASS', 'mechanism': method, 'liboqs': oqs.oqs_version(), 'machine': platform.machine(), 'cpu': cpu, 'compiler': subprocess.check_output([cc, '--version'], text=True).splitlines()[0], 'kernel_sha256': hashlib.sha256(NATIVE.encode()).hexdigest(), 'stack_cap_B': 32768, 'buffered_minus_streaming_stack_paint_B': savings, 'rows': rows, 'scope': 'Linux signing thread, fresh test keys, deterministic mode, empty context, 32-byte synthetic payment. CPU includes output writes. Stack paint measures touched bytes. Device total RAM, physical leakage, and firmware zeroization are unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
