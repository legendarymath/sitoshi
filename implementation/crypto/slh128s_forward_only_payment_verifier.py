"""One-pass SLH-DSA-SHA2-128s verification of a staged 32-byte payment digest signature.

Run without arguments for fresh liboqs fixtures. --save PATH retains public fixtures.
--replay PATH verifies those exact payments again. The timed C path reads a warm file.
"""
import argparse
import ctypes as ct
import hashlib
import json
import os
import platform
import shlex
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs

NATIVE = r'''
#include <errno.h>
#include <stdint.h>
#include <string.h>
#include <unistd.h>
#include <openssl/crypto.h>
#include <openssl/sha.h>

enum { N = 16, SIG_BYTES = 7856, CACHE = 128 };
typedef struct {
    int fd;
    unsigned cap, next, end, pulled, calls, largest;
    uint8_t buf[CACHE];
} Reader;

/* The caller owns the frame length. A prefetch may never cross that boundary. */
static int node(Reader *r, uint8_t out[N]) {
    unsigned done = 0;
    while (done < N) {
        if (r->next == r->end) {
            unsigned want = SIG_BYTES - r->pulled;
            if (want > r->cap) want = r->cap;
            if (want == 0) return 0;
            ssize_t got;
            do { got = read(r->fd, r->buf, want); } while (got < 0 && errno == EINTR);
            if (got <= 0) return 0;
            r->next = 0;
            r->end = (unsigned)got;
            r->pulled += r->end;
            r->calls++;
            if (r->end > r->largest) r->largest = r->end;
        }
        unsigned take = r->end - r->next;
        if (take > N - done) take = N - done;
        memcpy(out + done, r->buf + r->next, take);
        r->next += take;
        done += take;
    }
    return 1;
}

static void be32(uint8_t out[4], uint32_t x) {
    for (int i = 3; i >= 0; --i) { out[i] = (uint8_t)x; x >>= 8; }
}

/* FIPS 205 compressed SHA-256 address, following the padded public seed. */
static void address(SHA256_CTX *h, const SHA256_CTX *base, unsigned layer,
                    uint64_t tree, unsigned type, unsigned keypair,
                    unsigned height_or_chain, unsigned index_or_step) {
    uint8_t a[22];
    a[0] = (uint8_t)layer;
    for (int i = 8; i >= 1; --i) { a[i] = (uint8_t)tree; tree >>= 8; }
    a[9] = (uint8_t)type;
    be32(a + 10, keypair);
    be32(a + 14, height_or_chain);
    be32(a + 18, index_or_step);
    *h = *base;
    SHA256_Update(h, a, sizeof(a));
}

static void finish_node(SHA256_CTX *h, uint8_t out[N]) {
    uint8_t digest[32];
    SHA256_Final(digest, h);
    memcpy(out, digest, N);
}

static unsigned bits(const uint8_t *p, unsigned start, unsigned count) {
    unsigned value = 0;
    for (unsigned i = start; i < start + count; ++i)
        value = (value << 1) | ((p[i / 8] >> (7 - i % 8)) & 1u);
    return value;
}

/* H_msg for the pure interface, empty context, and a 32-byte message. */
static void message_indices(const uint8_t randomizer[N], const uint8_t pk[32],
                            const uint8_t msg[32], uint8_t out[32]) {
    static const uint8_t zeros[4] = {0};
    SHA256_CTX h;
    uint8_t inner[32];
    SHA256_Init(&h);
    SHA256_Update(&h, randomizer, N);
    SHA256_Update(&h, pk, 32);
    SHA256_Update(&h, zeros, 2);
    SHA256_Update(&h, msg, 32);
    SHA256_Final(inner, &h);
    SHA256_Init(&h);
    SHA256_Update(&h, randomizer, N);
    SHA256_Update(&h, pk, N);
    SHA256_Update(&h, inner, sizeof(inner));
    SHA256_Update(&h, zeros, 4);
    SHA256_Final(out, &h);
}

static int ascend(Reader *r, const SHA256_CTX *base, unsigned layer,
                  uint64_t tree, unsigned type, unsigned keypair,
                  unsigned index, unsigned depth, uint8_t value[N]) {
    uint8_t sibling[N];
    for (unsigned height = 1; height <= depth; ++height) {
        SHA256_CTX h;
        if (!node(r, sibling)) return 0;
        address(&h, base, layer, tree, type, keypair, height, index >> 1);
        SHA256_Update(&h, (index & 1) ? sibling : value, N);
        SHA256_Update(&h, (index & 1) ? value : sibling, N);
        finish_node(&h, value);
        index >>= 1;
    }
    return 1;
}

static int fors(Reader *r, const SHA256_CTX *base, uint64_t tree, unsigned leaf,
                const uint8_t indices[32], uint8_t root[N]) {
    SHA256_CTX roots;
    address(&roots, base, 0, tree, 4, leaf, 0, 0);
    for (unsigned i = 0; i < 14; ++i) {
        unsigned index = (i << 12) | bits(indices, 12 * i, 12);
        uint8_t value[N];
        SHA256_CTX h;
        if (!node(r, value)) return 0;
        address(&h, base, 0, tree, 3, leaf, 0, index);
        SHA256_Update(&h, value, N);
        finish_node(&h, value);
        if (!ascend(r, base, 0, tree, 3, leaf, index, 12, value)) return 0;
        SHA256_Update(&roots, value, N);
    }
    finish_node(&roots, root);
    return 1;
}

static int xmss(Reader *r, const SHA256_CTX *base, unsigned layer,
                uint64_t tree, unsigned leaf, uint8_t root[N]) {
    unsigned checksum = 0;
    SHA256_CTX endpoints;
    address(&endpoints, base, layer, tree, 1, leaf, 0, 0);
    for (unsigned chain = 0; chain < 35; ++chain) {
        unsigned digit;
        if (chain < 32) {
            digit = bits(root, 4 * chain, 4);
            checksum += 15 - digit;
        } else {
            digit = (checksum >> (4 * (34 - chain))) & 15;
        }
        uint8_t value[N];
        if (!node(r, value)) return 0;
        for (unsigned step = digit; step < 15; ++step) {
            SHA256_CTX h;
            address(&h, base, layer, tree, 0, leaf, chain, step);
            SHA256_Update(&h, value, N);
            finish_node(&h, value);
        }
        SHA256_Update(&endpoints, value, N);
    }
    finish_node(&endpoints, root);
    return ascend(r, base, layer, tree, 2, 0, leaf, 9, root);
}

/* Stats are bytes fetched, successful reads, and largest completed read. */
int verify_fd(int fd, unsigned frame_len, unsigned cap, const uint8_t pk[32],
              const uint8_t msg[32], unsigned stats[3]) {
    memset(stats, 0, 3 * sizeof(*stats));
    if (frame_len != SIG_BYTES || !cap || cap > CACHE) return 0;
    Reader r = {.fd = fd, .cap = cap};
    static const uint8_t pad[48] = {0};
    SHA256_CTX base;
    uint8_t randomizer[N], indices[32], root[N];
    int accepted = 0;
    if (!node(&r, randomizer)) goto done;
    message_indices(randomizer, pk, msg, indices);
    uint64_t tree = 0;
    for (unsigned i = 21; i < 28; ++i) tree = (tree << 8) | indices[i];
    tree &= (UINT64_C(1) << 54) - 1;
    unsigned leaf = ((unsigned)indices[28] << 8 | indices[29]) & 511;
    SHA256_Init(&base);
    SHA256_Update(&base, pk, N);
    SHA256_Update(&base, pad, sizeof(pad));
    if (!fors(&r, &base, tree, leaf, indices, root)) goto done;
    for (unsigned layer = 0; layer < 7; ++layer) {
        if (!xmss(&r, &base, layer, tree, leaf, root)) goto done;
        leaf = (unsigned)(tree & 511);
        tree >>= 9;
    }
    accepted = r.pulled == SIG_BYTES && r.next == r.end && memcmp(root, pk + N, N) == 0;
done:
    stats[0] = r.pulled;
    stats[1] = r.calls;
    stats[2] = r.largest;
    return accepted;
}
unsigned reader_bytes(void) { return (unsigned)sizeof(Reader); }
const char *crypto_version(void) { return OpenSSL_version(OPENSSL_VERSION); }
'''

SIG_BYTES = 7856
MARKER = b'following-frame'

def require(ok, message):
    if not ok:
        raise ValueError(message)

def algorithm():
    def normalized(name):
        return ''.join(c for c in name.upper() if c.isalnum())
    matches = [n for n in oqs.get_enabled_sig_mechanisms() if normalized(n) == 'SLHDSAPURESHA2128S']
    require(len(matches) == 1, f'Expected one enabled pure SHA2-128s implementation, found {matches}')
    return matches[0]

def fresh(name):
    rows = []
    for k in range(4):
        with oqs.Signature(name) as signer:
            pk = signer.generate_keypair()
            for p in range(2):
                digest = hashlib.sha256(f'Sitoshi/SLH/forward-read/payment/{k}/{p}'.encode()).digest()
                rows.append([pk.hex(), digest.hex(), signer.sign(digest).hex()])
    return rows

def build(folder):
    src = folder / 'forward.c'
    so = folder / 'forward.so'
    src.write_text(NATIVE)
    cc = shlex.split(os.environ.get('CC') or 'cc')
    flags = ['-std=c11', '-O2', '-fPIC', '-shared', '-Wno-deprecated-declarations']
    subprocess.run([*cc, *flags, str(src), '-lcrypto', '-o', str(so)], check=True)
    lib = ct.CDLL(str(so))
    lib.verify_fd.argtypes = [ct.c_int, ct.c_uint, ct.c_uint, ct.c_char_p, ct.c_char_p, ct.POINTER(ct.c_uint)]
    lib.verify_fd.restype = ct.c_int
    lib.reader_bytes.restype = ct.c_uint
    lib.crypto_version.restype = ct.c_char_p
    compiler = subprocess.check_output([*cc, '--version'], text=True).splitlines()[0]
    return lib, compiler, flags

def call(lib, file, pk, msg, length, cap):
    stats = (ct.c_uint * 3)()
    accepted = lib.verify_fd(file.fileno(), length, cap, pk, msg, stats)
    return bool(accepted), list(stats)

def altered(data, offset):
    return data[:offset] + bytes([data[offset] ^ 1]) + data[offset + 1:]

def test_payment(lib, stock, pk, msg, sig, sample_index):
    require((len(pk), len(msg), len(sig)) == (32, 32, SIG_BYTES), 'Wrong fixture dimensions')
    require(stock.verify(msg, sig, pk), 'Stock verifier rejected fixture')
    with tempfile.TemporaryFile(buffering=0) as file:
        file.write(sig + MARKER)
        by_cap = {}
        for cap in (1, 13, 128):
            file.seek(0)
            accepted, stats = call(lib, file, pk, msg, SIG_BYTES, cap)
            require(accepted and stats[0] == SIG_BYTES and 0 < stats[2] <= cap, f'Valid signature failed at cap {cap}')
            require(file.tell() == SIG_BYTES and file.read() == MARKER, 'Verifier consumed following frame')
            by_cap[str(cap)] = stats
        for declared in (SIG_BYTES - 1, SIG_BYTES + 1):
            file.seek(0)
            accepted, stats = call(lib, file, pk, msg, declared, 128)
            require(not accepted and file.tell() == 0 and stats == [0, 0, 0], 'Frame length gate failed')
        for other_pk, other_msg in ((altered(pk, 0), msg), (altered(pk, 31), msg), (pk, altered(msg, 31))):
            file.seek(0)
            require(not stock.verify(other_msg, sig, other_pk), 'Stock accepted changed binding')
            require(not call(lib, file, other_pk, other_msg, SIG_BYTES, 128)[0], 'Stream verifier accepted changed binding')
        rounds = []
        for i in range(6):
            pair = {}
            order = ('stream', 'stock') if (i + sample_index) % 2 == 0 else ('stock', 'stream')
            for mode in order:
                file.seek(0)
                start = time.thread_time_ns()
                if mode == 'stream':
                    ok = call(lib, file, pk, msg, SIG_BYTES, 128)[0]
                else:
                    ok = stock.verify(msg, sig, pk)
                pair[mode] = time.thread_time_ns() - start
                require(ok, 'Timed verifier rejected payment')
            rounds.append(pair)
        for offset in (0, 16, 2927, 2928, SIG_BYTES - 1):
            changed = altered(sig, offset)
            file.seek(0)
            file.write(changed)
            file.seek(0)
            require(not stock.verify(msg, changed, pk), 'Stock accepted changed signature')
            require(not call(lib, file, pk, msg, SIG_BYTES, 13)[0], 'Stream verifier accepted changed signature')
        file.seek(0)
        file.write(sig)
        file.truncate(SIG_BYTES - 1)
        file.seek(0)
        ok, stats = call(lib, file, pk, msg, SIG_BYTES, 128)
        require(not ok and stats[0] == SIG_BYTES - 1, 'Premature EOF gate failed')
    return {'reads_by_cap': by_cap, 'paired_thread_ns': rounds}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--save', type=Path)
    group.add_argument('--replay', type=Path)
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    name = algorithm()
    with tempfile.TemporaryDirectory() as work:
        lib, compiler, flags = build(Path(work))
        rows = json.loads(args.replay.read_text()) if args.replay else fresh(name)
        require(len(rows) == 8 and len({r[0] for r in rows}) == 4 and len({r[1] for r in rows}) == 8, 'Fixture diversity gate failed')
        with oqs.Signature(name) as stock:
            samples = [test_payment(lib, stock, bytes.fromhex(pk), bytes.fromhex(msg), bytes.fromhex(sig), i) for i, (pk, msg, sig) in enumerate(rows)]
        encoded = json.dumps(rows, separators=(',', ':')).encode()
        if args.save:
            with args.save.open('xb') as target:
                target.write(encoded)
        medians = {mode: statistics.median(pair[mode] for row in samples for pair in row['paired_thread_ns']) for mode in ('stock', 'stream')}
        print(json.dumps({'status': 'PASS', 'algorithm': name, 'cpu': cpu, 'machine': platform.machine(), 'compiler': compiler, 'cflags': flags, 'openssl': lib.crypto_version().decode(), 'liboqs': oqs.oqs_version(), 'source_sha256': hashlib.sha256(NATIVE.encode()).hexdigest(), 'public_fixture_sha256': hashlib.sha256(encoded).hexdigest(), 'signature_bytes': SIG_BYTES, 'reader_struct_bytes_including_input_buffer': lib.reader_bytes(), 'input_buffer_bytes': 128, 'median_thread_ns': medians, 'samples': samples, 'scope': 'Host C verifier reads a warm local file. Stock verification uses a resident signature. Both include Python call overhead. Reader size excludes hash contexts, call stacks, storage drivers, and signer memory. The staged signature must remain immutable through release.'}, sort_keys=True))

if __name__ == '__main__':
    main()
