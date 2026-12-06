"""Verify genuine pure SLH-DSA-SHA2-128s signatures from a bounded input window.

Run from the RunPod venv. Requires oqs, a C11 compiler and OpenSSL development
headers. The C verifier uses OpenSSL SHA-256 and has no liboqs dependency.
The Python driver uses liboqs as the producer and independent verdict oracle.
The input window is caller-owned. Its capacity excludes hash and tree state,
the caller, the kernel page cache and the platform stack. Timing is host CPU.
"""
import ctypes as ct
import json
import os
import platform
import random
import shutil
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs

SIGNATURE_BYTES = 7856
WINDOWS = (16, 64, 256, 1024)
TRAILER = b'next-witness-item'
C_SOURCE = r'''
#include <errno.h>
#include <openssl/crypto.h>
#include <openssl/sha.h>
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <unistd.h>

enum { N = 16, SIG_BYTES = 7856, WOTS = 0, WOTS_PK = 1,
       HASH_TREE = 2, FORS_TREE = 3, FORS_PK = 4 };
typedef unsigned char byte;
typedef struct {
    int fd;
    byte *buffer;
    size_t capacity, pos, available, fetched, calls;
} Reader;

/* A short successful read may end anywhere, including inside a hash node. */
static int next_node(Reader *r, byte out[N]) {
    size_t copied = 0;
    while (copied < N) {
        if (r->pos == r->available) {
            size_t want = SIG_BYTES - r->fetched;
            if (want > r->capacity) want = r->capacity;
            if (!want) return 0;
            ssize_t got;
            do {
                ++r->calls;
                got = read(r->fd, r->buffer, want);
            } while (got < 0 && errno == EINTR);
            if (got <= 0) return 0;
            r->fetched += (size_t)got;
            r->available = (size_t)got;
            r->pos = 0;
        }
        size_t take = r->available - r->pos;
        if (take > N - copied) take = N - copied;
        memcpy(out + copied, r->buffer + r->pos, take);
        r->pos += take;
        copied += take;
    }
    return 1;
}

static void be32(byte *dst, uint32_t value) {
    for (int i = 3; i >= 0; --i) { dst[i] = (byte)value; value >>= 8; }
}

/* SHA2 compressed address. The zero high tree word is implicit in this set. */
static void begin(SHA256_CTX *ctx, const SHA256_CTX *seed, unsigned layer,
                  uint64_t tree, unsigned type, unsigned keypair,
                  unsigned height_or_chain, unsigned index_or_step) {
    byte addr[22];
    addr[0] = (byte)layer;
    for (int i = 8; i >= 1; --i) { addr[i] = (byte)tree; tree >>= 8; }
    addr[9] = (byte)type;
    be32(addr + 10, keypair);
    be32(addr + 14, height_or_chain);
    be32(addr + 18, index_or_step);
    *ctx = *seed;
    SHA256_Update(ctx, addr, sizeof(addr));
}

static void finish(SHA256_CTX *ctx, byte node[N]) {
    byte digest[SHA256_DIGEST_LENGTH];
    SHA256_Final(digest, ctx);
    memcpy(node, digest, N);
}

static void message_indices(const byte r[N], const byte pk[32], const byte msg[32],
                            byte indices[32]) {
    const byte pure_empty_context[2] = {0, 0};
    const byte first_mgf_counter[4] = {0};
    byte digest[32];
    SHA256_CTX ctx;
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, r, N);
    SHA256_Update(&ctx, pk, 32);
    SHA256_Update(&ctx, pure_empty_context, sizeof(pure_empty_context));
    SHA256_Update(&ctx, msg, 32);
    SHA256_Final(digest, &ctx);
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, r, N);
    SHA256_Update(&ctx, pk, N);
    SHA256_Update(&ctx, digest, sizeof(digest));
    SHA256_Update(&ctx, first_mgf_counter, sizeof(first_mgf_counter));
    SHA256_Final(indices, &ctx);
}

static int climb(Reader *r, const SHA256_CTX *seed, unsigned layer, uint64_t tree,
                 unsigned type, unsigned keypair, unsigned index, unsigned height,
                 byte node[N]) {
    for (unsigned h = 1; h <= height; ++h) {
        byte sibling[N];
        SHA256_CTX ctx;
        if (!next_node(r, sibling)) return 0;
        begin(&ctx, seed, layer, tree, type, keypair, h, index >> 1);
        SHA256_Update(&ctx, (index & 1) ? sibling : node, N);
        SHA256_Update(&ctx, (index & 1) ? node : sibling, N);
        finish(&ctx, node);
        index >>= 1;
    }
    return 1;
}

static int fors_root(Reader *r, const SHA256_CTX *seed, uint64_t tree, unsigned leaf,
                     const byte indices[32], byte root[N]) {
    SHA256_CTX roots;
    begin(&roots, seed, 0, tree, FORS_PK, leaf, 0, 0);
    for (unsigned t = 0; t < 14; ++t) {
        unsigned index = 0;
        for (unsigned j = 0; j < 12; ++j) {
            unsigned bit = 12 * t + j;
            index = (index << 1) | ((indices[bit / 8] >> (7 - bit % 8)) & 1);
        }
        index += t << 12;
        byte node[N];
        SHA256_CTX ctx;
        if (!next_node(r, node)) return 0;
        begin(&ctx, seed, 0, tree, FORS_TREE, leaf, 0, index);
        SHA256_Update(&ctx, node, N);
        finish(&ctx, node);
        if (!climb(r, seed, 0, tree, FORS_TREE, leaf, index, 12, node)) return 0;
        SHA256_Update(&roots, node, N);
    }
    finish(&roots, root);
    return 1;
}

static int xmss_root(Reader *r, const SHA256_CTX *seed, unsigned layer,
                     uint64_t tree, unsigned leaf, byte root[N]) {
    byte digits[35];
    unsigned checksum = 0;
    for (unsigned i = 0; i < N; ++i) {
        digits[2*i] = root[i] >> 4;
        digits[2*i+1] = root[i] & 15;
        checksum += 30 - digits[2*i] - digits[2*i+1];
    }
    digits[32] = (byte)(checksum >> 8);
    digits[33] = (byte)((checksum >> 4) & 15);
    digits[34] = (byte)(checksum & 15);
    SHA256_CTX endpoints;
    begin(&endpoints, seed, layer, tree, WOTS_PK, leaf, 0, 0);
    for (unsigned i = 0; i < 35; ++i) {
        byte node[N];
        if (!next_node(r, node)) return 0;
        for (unsigned step = digits[i]; step < 15; ++step) {
            SHA256_CTX ctx;
            begin(&ctx, seed, layer, tree, WOTS, leaf, i, step);
            SHA256_Update(&ctx, node, N);
            finish(&ctx, node);
        }
        SHA256_Update(&endpoints, node, N);
    }
    finish(&endpoints, root);
    return climb(r, seed, layer, tree, HASH_TREE, 0, leaf, 9, root);
}

static int check(Reader *r, const byte pk[32], const byte msg[32]) {
    byte nonce[N], indices[32], root[N], seed_block[64] = {0};
    if (!next_node(r, nonce)) return 0;
    message_indices(nonce, pk, msg, indices);
    uint64_t tree = 0;
    for (unsigned i = 21; i < 28; ++i) tree = (tree << 8) | indices[i];
    tree &= (UINT64_C(1) << 54) - 1;
    unsigned leaf = (((unsigned)indices[28] << 8) | indices[29]) & 511;
    SHA256_CTX seed;
    memcpy(seed_block, pk, N);
    SHA256_Init(&seed);
    SHA256_Update(&seed, seed_block, sizeof(seed_block));
    if (!fors_root(r, &seed, tree, leaf, indices, root)) return 0;
    for (unsigned layer = 0; layer < 7; ++layer) {
        if (!xmss_root(r, &seed, layer, tree, leaf, root)) return 0;
        leaf = (unsigned)(tree & 511);
        tree >>= 9;
    }
    return r->fetched == SIG_BYTES && r->pos == r->available &&
           CRYPTO_memcmp(root, pk + N, N) == 0;
}

int verify_item(int fd, size_t declared, byte *window, size_t capacity,
                const byte pk[32], const byte msg[32], size_t stats[2]) {
    stats[0] = stats[1] = 0;
    if (declared != SIG_BYTES || !capacity || capacity > SIG_BYTES) return 0;
    Reader reader = {.fd = fd, .buffer = window, .capacity = capacity};
    int accepted = check(&reader, pk, msg);
    stats[0] = reader.fetched;
    stats[1] = reader.calls;
    return accepted;
}
'''


def require(condition, label):
    if not condition:
        raise RuntimeError(label)


def changed(data, offset):
    return data[:offset] + bytes([data[offset] ^ 1]) + data[offset + 1:]


def set_up(directory):
    source = directory / 'forward.c'
    library = directory / 'forward.so'
    source.write_text(C_SOURCE, encoding='ascii')
    compiler = shutil.which('cc') or shutil.which('gcc')
    require(compiler, 'C compiler unavailable')
    subprocess.run([compiler, '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror',
                    '-Wno-deprecated-declarations', '-shared', '-fPIC', str(source),
                    '-o', str(library), '-lcrypto'], check=True)
    lib = ct.CDLL(str(library))
    fn = lib.verify_item
    fn.argtypes = [ct.c_int, ct.c_size_t, ct.c_void_p, ct.c_size_t,
                   ct.c_char_p, ct.c_char_p, ct.POINTER(ct.c_size_t)]
    fn.restype = ct.c_int
    return fn


def main():
    aliases = {'SLHDSAPURESHA2128S', 'SLHDSASHA2128S'}
    alg = next((a for a in oqs.get_enabled_sig_mechanisms()
                if ''.join(c for c in a.upper() if c.isalnum()) in aliases), None)
    require(alg, 'pure FIPS 205 SHA2-128s unavailable')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    schedule = random.Random(205128)
    times = {cap: [] for cap in WINDOWS}
    native_times = []
    reads = {cap: set() for cap in WINDOWS}
    valid_cells = damaged_cells = framing_cells = 0
    windows = {cap: ct.create_string_buffer(cap) for cap in (*WINDOWS, 19)}
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryFile(buffering=0) as item:
        verify = set_up(Path(tmp))
        stats = (ct.c_size_t * 2)()

        def load(blob):
            item.seek(0)
            item.truncate(0)
            require(item.write(blob) == len(blob), 'short fixture write')

        def stream(cap, pk, msg, declared=SIGNATURE_BYTES):
            item.seek(0)
            start = time.thread_time_ns()
            verdict = verify(item.fileno(), declared, windows[cap], cap, pk, msg, stats)
            return bool(verdict), time.thread_time_ns() - start

        for key_index in range(3):
            with oqs.Signature(alg) as signer:
                pk = signer.generate_keypair()
                require(len(pk) == 32, 'unexpected public-key length')
                for payment in range(4):
                    import hashlib
                    msg = hashlib.sha256(b'Sitoshi/forward-check/' + pk + bytes([payment])).digest()
                    sig = signer.sign(msg)
                    require(len(sig) == SIGNATURE_BYTES and signer.verify(msg, sig, pk), 'native fixture')
                    load(sig + TRAILER)
                    order = [*WINDOWS, 'native']
                    for repeat in range(6):
                        schedule.shuffle(order)
                        for cap in order:
                            if cap == 'native':
                                start = time.thread_time_ns()
                                ok = signer.verify(msg, sig, pk)
                                elapsed = time.thread_time_ns() - start
                                require(ok, 'native timing verdict')
                                if repeat: native_times.append(elapsed)
                                continue
                            ok, elapsed = stream(cap, pk, msg)
                            require(ok, f'forward check key={key_index} payment={payment} window={cap}')
                            require(stats[0] == SIGNATURE_BYTES and item.read() == TRAILER, 'frame boundary')
                            reads[cap].add(int(stats[1]))
                            if repeat: times[cap].append(elapsed)
                    valid_cells += len(WINDOWS)
                    # A non-node-aligned window splits a node across successive reads.
                    require(stream(19, pk, msg)[0], 'split-node reads')
                    if payment: continue
                    # R, FORS opening/path, first WOTS chain, last XMSS node, key and message.
                    variants = [(pk, msg, changed(sig, at)) for at in (0, 16, 32, 2928, 7855)]
                    variants.extend([(changed(pk, 0), msg, sig), (changed(pk, 31), msg, sig),
                                     (pk, changed(msg, 31), sig)])
                    for test_pk, test_msg, test_sig in variants:
                        require(not signer.verify(test_msg, test_sig, test_pk), 'native mutation accepted')
                        load(test_sig + TRAILER)
                        for cap in WINDOWS:
                            require(not stream(cap, test_pk, test_msg)[0], 'stream mutation accepted')
                            require(item.read() == TRAILER, 'mutation overread or underread')
                            damaged_cells += 1
                    for cap in WINDOWS:
                        load(sig[:-1])
                        require(not stream(cap, pk, msg)[0] and stats[0] == len(sig)-1, 'short source')
                        load(sig + TRAILER)
                        for declared in (0, len(sig)-1, len(sig)+1):
                            require(not stream(cap, pk, msg, declared)[0] and item.tell() == 0
                                    and tuple(stats) == (0, 0), 'length preflight')
                        framing_cells += 4
    print(json.dumps({'status': 'PASS', 'algorithm': alg, 'cpu': cpu, 'arch': platform.machine(),
                      'valid_key_payment_window_cells': valid_cells, 'mutation_cells': damaged_cells,
                      'framing_rejections': framing_cells, 'signature_B': SIGNATURE_BYTES,
                      'window_rows': [{'input_window_B': cap, 'observed_read_calls': sorted(reads[cap]),
                                       'median_verify_ms': statistics.median(times[cap])/1e6,
                                       'timed_calls': len(times[cap])} for cap in WINDOWS],
                      'native_resident_median_verify_ms': statistics.median(native_times)/1e6,
                      'scope': 'Native liboqs has a resident signature. Forward checks include ctypes dispatch and reads from a warm host file. Timings exclude seek, signing and transaction hashing. Window sizes measure ingress storage only. Physical signer RAM, flash latency and leakage are open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
