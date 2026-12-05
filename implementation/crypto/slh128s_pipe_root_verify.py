"""Verify pure SLH-DSA-SHA2-128s approvals from a one-pass pipe.

The Python fixture producer owns the full signature. The independently executed
C receiver gets only a public key, a 32-byte payment digest, and the input pipe.
Wire EOF delimits one detached approval in this experiment. A transaction
parser would instead supply a bounded reader for its declared witness item.
"""
import hashlib
import json
import os
import platform
import re
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs


RECEIVER = r'''
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <openssl/sha.h>

enum { N = 16, FORS_K = 14, FORS_A = 12, WOTS_LEN = 35,
       LAYERS = 7, TREE_H = 9, SIG_BYTES = 7856, STACK_BYTES = 32768 };
_Static_assert(N * (1 + FORS_K * (1 + FORS_A) + LAYERS * (WOTS_LEN + TREE_H)) == SIG_BYTES,
               "incorrect parameter set");
typedef unsigned char Byte;
typedef struct {
    SHA256_CTX seeded;
    size_t consumed;
    size_t pieces;
    size_t largest_request;
    uint64_t cpu_ns;
    int valid;
} Run;

static int read_exact(Byte *dst, size_t n) {
    while (n) {
        ssize_t k = read(STDIN_FILENO, dst, n);
        if (k < 0 && errno == EINTR) continue;
        if (k <= 0) return 0;
        dst += k;
        n -= (size_t)k;
    }
    return 1;
}

static int at_end(void) {
    Byte extra;
    ssize_t k;
    do { k = read(STDIN_FILENO, &extra, 1); } while (k < 0 && errno == EINTR);
    return k == 0;
}

static int piece(Run *r, Byte out[N]) {
    if (r->consumed > SIG_BYTES - N) return 0;
    r->largest_request = N;
    if (!read_exact(out, N)) return 0;
    r->consumed += N;
    r->pieces++;
    return 1;
}

static void be(Byte *p, size_t n, uint64_t x) {
    while (n) { p[--n] = (Byte)x; x >>= 8; }
}

static uint64_t unpack(const Byte *p, size_t n) {
    uint64_t x = 0;
    while (n--) x = (x << 8) | *p++;
    return x;
}

/* SHA2 compressed address: layer, tree, type, keypair, then two type-specific words. */
static SHA256_CTX start_hash(const Run *r, unsigned layer, uint64_t tree,
                             unsigned type, unsigned kp, unsigned a, unsigned b) {
    Byte addr[22];
    addr[0] = (Byte)layer;
    be(addr + 1, 8, tree);
    addr[9] = (Byte)type;
    be(addr + 10, 4, kp);
    be(addr + 14, 4, a);
    be(addr + 18, 4, b);
    SHA256_CTX ctx = r->seeded;
    SHA256_Update(&ctx, addr, sizeof(addr));
    return ctx;
}

static void finish(SHA256_CTX *ctx, Byte out[N]) {
    Byte digest[SHA256_DIGEST_LENGTH];
    SHA256_Final(digest, ctx);
    memcpy(out, digest, N);
}

static void hash_node(SHA256_CTX ctx, Byte node[N]) {
    SHA256_Update(&ctx, node, N);
    finish(&ctx, node);
}

static int climb(Run *r, Byte node[N], unsigned layer, uint64_t tree, unsigned type,
                 unsigned kp, unsigned index, unsigned height) {
    for (unsigned h = 1; h <= height; ++h) {
        Byte sibling[N];
        if (!piece(r, sibling)) return 0;
        SHA256_CTX ctx = start_hash(r, layer, tree, type, kp, h, index >> 1);
        SHA256_Update(&ctx, (index & 1) ? sibling : node, N);
        SHA256_Update(&ctx, (index & 1) ? node : sibling, N);
        finish(&ctx, node);
        index >>= 1;
    }
    return 1;
}

/* Pure mode, empty context. The 30-byte H_msg output fits one MGF1 block. */
static void message_hash(const Byte randval[N], const Byte pk[2*N], const Byte msg[32], Byte out[32]) {
    const Byte zeros[4] = {0};
    Byte inner[32];
    SHA256_CTX ctx;
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, randval, N);
    SHA256_Update(&ctx, pk, 2*N);
    SHA256_Update(&ctx, zeros, 2);
    SHA256_Update(&ctx, msg, 32);
    SHA256_Final(inner, &ctx);
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, randval, N);
    SHA256_Update(&ctx, pk, N);
    SHA256_Update(&ctx, inner, sizeof(inner));
    SHA256_Update(&ctx, zeros, 4);
    SHA256_Final(out, &ctx);
}

static int fors_root(Run *r, const Byte digest[32], uint64_t tree, unsigned leaf, Byte root[N]) {
    SHA256_CTX roots = start_hash(r, 0, tree, 4, leaf, 0, 0);
    for (unsigned i = 0; i < FORS_K; ++i) {
        unsigned idx = 0;
        for (unsigned j = 0; j < FORS_A; ++j) {
            unsigned bit = i * FORS_A + j;
            idx = (idx << 1) | ((digest[bit / 8] >> (7 - bit % 8)) & 1u);
        }
        idx += i << FORS_A;
        Byte node[N];
        if (!piece(r, node)) return 0;
        hash_node(start_hash(r, 0, tree, 3, leaf, 0, idx), node);
        if (!climb(r, node, 0, tree, 3, leaf, idx, FORS_A)) return 0;
        SHA256_Update(&roots, node, N);
    }
    finish(&roots, root);
    return 1;
}

static int xmss_root(Run *r, unsigned layer, uint64_t tree, unsigned leaf, Byte root[N]) {
    Byte digit[WOTS_LEN];
    unsigned checksum = 0;
    for (unsigned j = 0; j < N; ++j) {
        digit[2*j] = root[j] >> 4;
        digit[2*j+1] = root[j] & 15;
        checksum += 30u - digit[2*j] - digit[2*j+1];
    }
    digit[32] = (Byte)(checksum >> 8);
    digit[33] = (Byte)((checksum >> 4) & 15);
    digit[34] = (Byte)(checksum & 15);
    SHA256_CTX endpoints = start_hash(r, layer, tree, 1, leaf, 0, 0);
    for (unsigned i = 0; i < WOTS_LEN; ++i) {
        Byte node[N];
        if (!piece(r, node)) return 0;
        for (unsigned step = digit[i]; step < 15; ++step)
            hash_node(start_hash(r, layer, tree, 0, leaf, i, step), node);
        SHA256_Update(&endpoints, node, N);
    }
    finish(&endpoints, root);
    return climb(r, root, layer, tree, 2, 0, leaf, TREE_H);
}

static int verify(Run *r) {
    Byte pk[2*N], msg[32], randval[N], digest[32], root[N];
    Byte seed_block[SHA256_CBLOCK] = {0};
    if (!read_exact(pk, sizeof(pk)) || !read_exact(msg, sizeof(msg))) return 0;
    memcpy(seed_block, pk, N);
    SHA256_Init(&r->seeded);
    SHA256_Update(&r->seeded, seed_block, sizeof(seed_block));
    if (!piece(r, randval)) return 0;
    message_hash(randval, pk, msg, digest);
    uint64_t tree = unpack(digest + 21, 7) & ((UINT64_C(1) << 54) - 1);
    unsigned leaf = (unsigned)unpack(digest + 28, 2) & 511u;
    if (!fors_root(r, digest, tree, leaf, root)) return 0;
    for (unsigned layer = 0; layer < LAYERS; ++layer) {
        if (!xmss_root(r, layer, tree, leaf, root)) return 0;
        leaf = (unsigned)(tree & 511u);
        tree >>= TREE_H;
    }
    return r->consumed == SIG_BYTES && at_end() && memcmp(root, pk + N, N) == 0;
}

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) return 0;
    return UINT64_C(1000000000) * (uint64_t)t.tv_sec + (uint64_t)t.tv_nsec;
}

static void *worker(void *arg) {
    Run *r = arg;
    uint64_t t = now();
    r->valid = verify(r);
    r->cpu_ns = now() - t;
    return NULL;
}

int main(void) {
    pthread_attr_t attr;
    pthread_t th;
    Run r = {0};
    long page = sysconf(_SC_PAGESIZE);
    if (page <= 0 || pthread_attr_init(&attr) || pthread_attr_setstacksize(&attr, STACK_BYTES)
        || pthread_attr_setguardsize(&attr, (size_t)page) || pthread_create(&th, &attr, worker, &r)) return 2;
    if (pthread_join(th, NULL) || pthread_attr_destroy(&attr)) return 2;
    printf("{\"valid\":%d,\"pieces\":%zu,\"complete_piece_bytes\":%zu,\"largest_signature_read_request\":%zu,\"thread_cpu_ns\":%" PRIu64 "}\n",
           r.valid, r.pieces, r.consumed, r.largest_request, r.cpu_ns);
    return 0;
}
'''


def changed(data, index):
    out = bytearray(data)
    out[index] ^= 1
    return bytes(out)


def check_case(exe, verifier, label, pk, msg, sig, expected):
    # liboqs bindings can reject out-of-range lengths before the native call.
    # Apply the fixed witness width explicitly at this framing boundary.
    oracle = len(sig) == 7856 and verifier.verify(msg, sig, pk)
    if bool(oracle) != expected:
        raise RuntimeError(f'liboqs fixture disagreement for {label}')
    trial = subprocess.run([str(exe)], input=pk + msg + sig, capture_output=True,
                           check=True, timeout=15)
    row = json.loads(trial.stdout)
    if row['valid'] != int(expected) or row['largest_signature_read_request'] > 16:
        raise RuntimeError(f'{label}: receiver disagreement {row}')
    if expected and (row['pieces'], row['complete_piece_bytes']) != (491, 7856):
        raise RuntimeError(f'incomplete traversal: {row}')
    return row


def main():
    names = [name for name in oqs.get_enabled_sig_mechanisms()
             if re.sub('[^a-z0-9]', '', name.lower()) in
             {'slhdsapuresha2128s', 'slhdsasha2128s'}]
    if not names:
        raise RuntimeError('pure FIPS 205 SHA2-128s implementation is required')
    algorithm = sorted(names)[0]
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    valid_rows = []
    oracle_times = []
    controls = 0
    with tempfile.TemporaryDirectory() as tmp, oqs.Signature(algorithm) as verifier:
        src = Path(tmp) / 'receiver.c'
        exe = Path(tmp) / 'receiver'
        src.write_text(RECEIVER, encoding='ascii')
        subprocess.run(['cc', '-O2', '-std=c11', '-Wall', '-Wextra', '-Werror',
                        '-Wno-deprecated-declarations', str(src), '-pthread', '-lcrypto',
                        '-o', str(exe)], check=True)
        for key_index in range(2):
            with oqs.Signature(algorithm) as signer:
                pk = signer.generate_keypair()
                if len(pk) != 32:
                    raise RuntimeError('unexpected public key width')
                for message_index in range(2):
                    msg = hashlib.sha256(b'Sitoshi/SLH/pipe-receiver/' + bytes([key_index, message_index])).digest()
                    sig = signer.sign(msg)
                    valid_rows.append(check_case(exe, verifier, 'valid', pk, msg, sig, True))
                    start = time.thread_time_ns()
                    ok = verifier.verify(msg, sig, pk)
                    oracle_times.append(time.thread_time_ns() - start)
                    if not ok:
                        raise RuntimeError('buffered timing control failed')
                    # First XMSS layer starts after R and the 14 FORS trees.
                    xmss = 16 + 14 * 13 * 16
                    cases = [
                        ('public seed', changed(pk, 0), msg, sig),
                        ('public root', changed(pk, 16), msg, sig),
                        ('payment', pk, changed(msg, 31), sig),
                        ('randomizer', pk, msg, changed(sig, 0)),
                        ('FORS secret', pk, msg, changed(sig, 16)),
                        ('FORS sibling', pk, msg, changed(sig, 32)),
                        ('WOTS chain', pk, msg, changed(sig, xmss)),
                        ('XMSS sibling', pk, msg, changed(sig, xmss + 35 * 16)),
                        ('top sibling', pk, msg, changed(sig, -1)),
                        ('short frame', pk, msg, sig[:-1]),
                        ('trailing byte', pk, msg, sig + b'\x00'),
                    ]
                    for label, public_key, message, signature in cases:
                        check_case(exe, verifier, label, public_key, message, signature, False)
                        controls += 1
    if len(valid_rows) != 4 or controls != 44:
        raise RuntimeError('incomplete fixture panel')
    print(json.dumps({'status': 'PASS', 'algorithm': algorithm, 'arch': platform.machine(),
                      'cpu': cpu, 'valid_approvals': valid_rows, 'rejected_controls': controls,
                      'worker_stack_limit_bytes': 32768,
                      'receiver_thread_cpu_ns_median': statistics.median(r['thread_cpu_ns'] for r in valid_rows),
                      'buffered_liboqs_python_cpu_ns': oracle_times,
                      'scope': 'One-pass public verifier on a host. Producer uses a full signature buffer. Worker stack limit is not a peak RAM measurement. CPU measurements have different I/O boundaries.'}, sort_keys=True))


if __name__ == '__main__':
    main()
