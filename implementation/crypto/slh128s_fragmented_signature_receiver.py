"""Check a bounded-read SHA2-128s pure verifier against installed liboqs.

Run on Linux with Python oqs, a C99 compiler and OpenSSL development headers.
Input to the C driver is PK || 32-byte payment digest || signature || marker.
The marker belongs to the harness. It is outside the signature and timed region.
"""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import statistics
import subprocess
import tempfile

import oqs


SOURCE = r'''
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <openssl/crypto.h>
#include <openssl/sha.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

enum { N = 16, SIG_BYTES = 7856, FORS_K = 14, FORS_A = 12, LAYERS = 7,
       TREE_HEIGHT = 9, WOTS_LEN = 35 };
typedef unsigned char byte;
typedef struct {
    byte *buf;
    size_t cap, pos, end, unread, refills, largest;
} Reader;

static ssize_t read_some(void *buf, size_t size) {
    ssize_t got;
    do { got = read(STDIN_FILENO, buf, size); } while (got < 0 && errno == EINTR);
    if (got < 0) { perror("read"); exit(2); }
    return got;
}

static int read_exact(byte *dst, size_t size) {
    while (size) {
        ssize_t got = read_some(dst, size);
        if (!got) return 0;
        dst += got;
        size -= (size_t)got;
    }
    return 1;
}

/* unread counts signature bytes still on the descriptor, excluding buf. */
static int read_node(Reader *r, byte dst[N]) {
    size_t needed = N;
    while (needed) {
        if (r->pos == r->end) {
            size_t ask = r->unread < r->cap ? r->unread : r->cap;
            if (!ask) return 0;
            size_t got = (size_t)read_some(r->buf, ask);
            if (!got) return 0;
            r->pos = 0;
            r->end = got;
            r->unread -= got;
            r->refills++;
            if (got > r->largest) r->largest = got;
        }
        size_t take = r->end - r->pos;
        if (take > needed) take = needed;
        memcpy(dst, r->buf + r->pos, take);
        r->pos += take;
        dst += take;
        needed -= take;
    }
    return 1;
}

static void be32(byte *dst, uint32_t x) {
    for (int i = 3; i >= 0; --i) { dst[i] = (byte)x; x >>= 8; }
}

/* Start F, H or T_l from the compressed public-seed block. */
static void addressed(SHA256_CTX *ctx, const SHA256_CTX *prefix, unsigned layer,
                      uint64_t tree, unsigned type, uint32_t keypair,
                      uint32_t field1, uint32_t field2) {
    byte addr[22];
    addr[0] = (byte)layer;
    for (int i = 8; i >= 1; --i) { addr[i] = (byte)tree; tree >>= 8; }
    addr[9] = (byte)type;
    be32(addr + 10, keypair);
    be32(addr + 14, field1);
    be32(addr + 18, field2);
    *ctx = *prefix;
    SHA256_Update(ctx, addr, sizeof(addr));
}

static void finish_node(SHA256_CTX *ctx, byte out[N]) {
    byte digest[SHA256_DIGEST_LENGTH];
    SHA256_Final(digest, ctx);
    memcpy(out, digest, N);
}

static void message_indices(const byte pk[32], const byte msg[32], const byte randval[N],
                            byte out[32]) {
    /* Pure SLH-DSA and the empty context. SHA2-128s consumes 30 MGF1 bytes. */
    const byte pure_prefix[2] = {0, 0}, counter[4] = {0, 0, 0, 0};
    byte digest[32];
    SHA256_CTX ctx;
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, randval, N);
    SHA256_Update(&ctx, pk, 2 * N);
    SHA256_Update(&ctx, pure_prefix, sizeof(pure_prefix));
    SHA256_Update(&ctx, msg, 32);
    SHA256_Final(digest, &ctx);
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, randval, N);
    SHA256_Update(&ctx, pk, N);
    SHA256_Update(&ctx, digest, sizeof(digest));
    SHA256_Update(&ctx, counter, sizeof(counter));
    SHA256_Final(out, &ctx);
}

static int ascend(Reader *r, const SHA256_CTX *prefix, unsigned layer, uint64_t tree,
                  unsigned type, unsigned keypair, unsigned index, unsigned height,
                  byte node[N]) {
    byte sibling[N];
    for (unsigned h = 1; h <= height; ++h) {
        if (!read_node(r, sibling)) return 0;
        SHA256_CTX ctx;
        addressed(&ctx, prefix, layer, tree, type, keypair, h, index >> 1);
        SHA256_Update(&ctx, index & 1 ? sibling : node, N);
        SHA256_Update(&ctx, index & 1 ? node : sibling, N);
        finish_node(&ctx, node);
        index >>= 1;
    }
    return 1;
}

static int fors_root(Reader *r, const SHA256_CTX *prefix, uint64_t tree, unsigned leaf,
                     const byte indices[32], byte root[N]) {
    SHA256_CTX roots;
    addressed(&roots, prefix, 0, tree, 4, leaf, 0, 0);
    for (unsigned i = 0; i < FORS_K; ++i) {
        unsigned local = 0;
        for (unsigned b = 0; b < FORS_A; ++b) {
            unsigned bit = i * FORS_A + b;
            local = (local << 1) | ((indices[bit / 8] >> (7 - bit % 8)) & 1);
        }
        unsigned index = (i << FORS_A) + local;
        byte node[N];
        SHA256_CTX ctx;
        if (!read_node(r, node)) return 0;
        addressed(&ctx, prefix, 0, tree, 3, leaf, 0, index);
        SHA256_Update(&ctx, node, N);
        finish_node(&ctx, node);
        if (!ascend(r, prefix, 0, tree, 3, leaf, index, FORS_A, node)) return 0;
        SHA256_Update(&roots, node, N);
    }
    finish_node(&roots, root);
    return 1;
}

static int xmss_root(Reader *r, const SHA256_CTX *prefix, unsigned layer, uint64_t tree,
                     unsigned leaf, byte root[N]) {
    byte digits[WOTS_LEN];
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
    addressed(&endpoints, prefix, layer, tree, 1, leaf, 0, 0);
    for (unsigned i = 0; i < WOTS_LEN; ++i) {
        byte node[N];
        if (!read_node(r, node)) return 0;
        for (unsigned step = digits[i]; step < 15; ++step) {
            SHA256_CTX ctx;
            addressed(&ctx, prefix, layer, tree, 0, leaf, i, step);
            SHA256_Update(&ctx, node, N);
            finish_node(&ctx, node);
        }
        SHA256_Update(&endpoints, node, N);
    }
    finish_node(&endpoints, root);
    return ascend(r, prefix, layer, tree, 2, 0, leaf, TREE_HEIGHT, root);
}

static int verify(Reader *r, const byte pk[32], const byte msg[32]) {
    byte randval[N], indices[32], root[N], padded_seed[64] = {0};
    if (!read_node(r, randval)) return 0;
    message_indices(pk, msg, randval, indices);
    uint64_t tree = 0;
    for (unsigned i = 21; i < 28; ++i) tree = (tree << 8) | indices[i];
    tree &= (UINT64_C(1) << 54) - 1;
    unsigned leaf = ((unsigned)indices[28] << 8 | indices[29]) & 511;
    SHA256_CTX prefix;
    memcpy(padded_seed, pk, N);
    SHA256_Init(&prefix);
    SHA256_Update(&prefix, padded_seed, sizeof(padded_seed));
    if (!fors_root(r, &prefix, tree, leaf, indices, root)) return 0;
    for (unsigned layer = 0; layer < LAYERS; ++layer) {
        if (!xmss_root(r, &prefix, layer, tree, leaf, root)) return 0;
        leaf = (unsigned)(tree & 511);
        tree >>= TREE_HEIGHT;
    }
    return r->unread == 0 && r->pos == r->end && CRYPTO_memcmp(root, pk + N, N) == 0;
}

static uint64_t cpu_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts)) { perror("clock_gettime"); exit(2); }
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    char *end;
    long cap = strtol(argv[1], &end, 10);
    if (*end || cap < 1 || cap > 520) return 2;
    byte pk[32], msg[32], marker, extra;
    if (!read_exact(pk, sizeof(pk)) || !read_exact(msg, sizeof(msg))) return 1;
    Reader r = {.buf = malloc((size_t)cap), .cap = (size_t)cap, .unread = SIG_BYTES};
    if (!r.buf) return 2;
    uint64_t start = cpu_ns();
    int valid = verify(&r, pk, msg);
    uint64_t elapsed = cpu_ns() - start;
    free(r.buf);
    if (!valid || !read_exact(&marker, 1) || marker != 0xa7 || read_some(&extra, 1)) return 1;
    printf("%llu %zu %zu\n", (unsigned long long)elapsed, r.refills, r.largest);
    return 0;
}
'''

CAPS = (1, 16, 63, 64, 520)
SIG_BYTES = 7856
MARKER = b'\xa7'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def pure_mechanism():
    names = [name for name in oqs.get_enabled_sig_mechanisms()
             if re.sub(r'[^a-z0-9]', '', name.lower()) in
             {'slhdsasha2128s', 'slhdsapuresha2128s', 'slhdsasha2128spure'}]
    require(names, 'No enabled pure SHA2-128s mechanism: ' + ', '.join(
        name for name in oqs.get_enabled_sig_mechanisms() if '128s' in name.lower()))
    return sorted(names)[0]


def invoke(binary, cap, record, valid):
    # A regular file keeps producer stalls outside the native thread timing.
    with tempfile.TemporaryFile() as stream:
        stream.write(record)
        stream.seek(0)
        result = subprocess.run([str(binary), str(cap)], stdin=stream,
                                capture_output=True, text=True, timeout=10)
    require(result.returncode == (0 if valid else 1),
            f'Unexpected native result for cap={cap}, bytes={len(record)}, '
            f'expected_valid={valid}, exit={result.returncode}: {result.stderr}')
    if valid:
        ns, refills, largest = map(int, result.stdout.split())
        require(ns > 0 and 0 < largest <= cap and refills >= (SIG_BYTES + cap - 1) // cap,
                'Inconsistent native read counters or CPU clock')
        return {'cpu_ns': ns, 'refills': refills, 'largest_read': largest}


def flipped(value, offset):
    result = bytearray(value)
    result[offset] ^= 1
    return bytes(result)


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    mechanism = pure_mechanism()
    corpus = []
    for index in range(4):
        msg = hashlib.sha256(b'Sitoshi/SLH/fragmented-receiver/' + bytes([index])).digest()
        with oqs.Signature(mechanism) as signer:
            public = signer.generate_keypair()
            sig = signer.sign(msg)
            require((len(public), len(sig)) == (32, SIG_BYTES), 'Unexpected wire format')
            require(signer.verify(msg, sig, public), 'Stock verification failed')
        corpus.append((public, msg, sig))
    require(len({pk for pk, _, _ in corpus}) == len(corpus), 'Expected independent keys')
    rows = []
    negatives = 0
    with tempfile.TemporaryDirectory(prefix='slh_fragment_receiver_') as tmp:
        src = Path(tmp) / 'receiver.c'
        src.write_text(SOURCE, encoding='ascii')
        binary = Path(tmp) / 'receiver'
        cc = os.environ.get('CC', 'cc')
        flags = ['-std=c99', '-O2', '-Wall', '-Wextra', '-Wno-deprecated-declarations']
        subprocess.run([cc, *flags, str(src), '-lcrypto', '-o', str(binary)], check=True)
        compiler = subprocess.check_output([cc, '--version'], text=True).splitlines()[0]
        with oqs.Signature(mechanism) as stock:
            for index, (pk, msg, sig) in enumerate(corpus):
                record = pk + msg + sig + MARKER
                invoke(binary, 64, record, True)
                for trial in range(3):
                    for offset in range(len(CAPS)):
                        cap = CAPS[(offset + trial + index) % len(CAPS)]
                        row = invoke(binary, cap, record, True)
                        rows.append(dict(row, key=index, trial=trial, cap=cap))
                # R, FORS, first hypertree WOTS value, and final authentication node.
                bad = [(pk, msg, flipped(sig, pos)) for pos in
                       (0, 16, 16 * (1 + 14 * 13), SIG_BYTES - 1)]
                bad += [(pk, flipped(msg, 0), sig), (corpus[(index + 1) % 4][0], msg, sig)]
                for other_pk, other_msg, other_sig in bad:
                    require(not stock.verify(other_msg, other_sig, other_pk),
                            'Stock verifier accepted a changed fixture')
                    invoke(binary, 64, other_pk + other_msg + other_sig + MARKER, False)
                    negatives += 1
                # Driver-level framing checks. The missing last signature byte can
                # draw the marker into the signature, but must never pass the driver.
                for malformed in (pk + msg + sig[:-1] + MARKER, record[:-1], record + b'\x00'):
                    invoke(binary, 63, malformed, False)
                    negatives += 1
    panels = []
    for cap in CAPS:
        panel = [row for row in rows if row['cap'] == cap]
        panels.append({'read_cap': cap, 'median_cpu_ns': statistics.median(
            row['cpu_ns'] for row in panel), 'largest_read': max(row['largest_read'] for row in panel)})
    print(json.dumps({'status': 'PASS', 'mechanism': mechanism, 'pinned_cpu': cpu,
                      'architecture': platform.machine(), 'compiler': compiler, 'flags': flags,
                      'signature_bytes': SIG_BYTES, 'negative_cases': negatives,
                      'fixture_sha256': [hashlib.sha256(pk + msg + sig).hexdigest()
                                         for pk, msg, sig in corpus], 'panels': panels, 'rows': rows,
                      'scope': 'Empty-context pure verification of 32-byte digests on Linux. '
                               'CPU includes signature reads from a warm local file. The cap measures '
                               'the allocated input buffer. Hash state, stack and library memory are additional.'},
                     sort_keys=True))


if __name__ == '__main__':
    main()
