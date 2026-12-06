"""Time complete SLH-DSA-SHA2-128s signatures with an authenticated top path.

Run on the council pod with Python, liboqs-python, a C compiler and libcrypto.
The C signer is an experimental timing implementation for freshly generated test
keys. The separate public host builds its tree in Python. No network is needed.
"""
import ctypes as ct
import hashlib
import hmac
import itertools
import json
import os
import platform
import secrets
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs

SCHEME = 'SLH_DSA_PURE_SHA2_128S'
SIG_BYTES = 7856
N = 16
TOP_HEIGHT = 9
U8 = ct.c_ubyte
PTR = ct.POINTER(U8)
LOOKUP = ct.CFUNCTYPE(None, ct.c_uint16, PTR)

C_SOURCE = r'''
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <openssl/sha.h>
#include <stdint.h>
#include <string.h>

typedef uint8_t byte;
typedef struct { SHA256_CTX prefix; const byte *sk; } hash_ctx;
typedef void (*lookup_fn)(uint16_t, byte *);
enum { N = 16, LEN = 35, HEIGHT = 9, SIG_BYTES = 7856 };
enum { WOTS_HASH, WOTS_PK, TREE, FORS_TREE, FORS_ROOTS, WOTS_PRF, FORS_PRF };

static void put32(byte *p, uint32_t v) {
    for (int i = 3; i >= 0; --i) { p[i] = (byte)v; v >>= 8; }
}

static void address(byte a[22], unsigned layer, uint64_t tree, unsigned type,
                    unsigned key, unsigned x, unsigned y) {
    a[0] = (byte)layer;
    for (int i = 8; i >= 1; --i) { a[i] = (byte)tree; tree >>= 8; }
    a[9] = (byte)type;
    put32(a + 10, key); put32(a + 14, x); put32(a + 18, y);
}

static void thash(const hash_ctx *c, const byte a[22], const byte *p,
                  size_t size, byte out[N]) {
    SHA256_CTX h = c->prefix;
    byte digest[32];
    SHA256_Update(&h, a, 22);
    SHA256_Update(&h, p, size);
    SHA256_Final(digest, &h);
    memcpy(out, digest, N);
}

static void parent(const hash_ctx *c, unsigned layer, uint64_t tree,
                   unsigned type, unsigned key, unsigned height, unsigned index,
                   const byte left[N], const byte right[N], byte out[N]) {
    byte a[22], pair[2*N];
    address(a, layer, tree, type, key, height, index);
    memcpy(pair, left, N); memcpy(pair + N, right, N);
    thash(c, a, pair, sizeof(pair), out);
}

static void wots_digits(const byte m[N], byte digits[LEN]) {
    unsigned sum = 0;
    for (unsigned i = 0; i < N; ++i) {
        digits[2*i] = m[i] >> 4;
        digits[2*i+1] = m[i] & 15;
        sum += 30 - digits[2*i] - digits[2*i+1];
    }
    digits[32] = sum >> 8; digits[33] = (sum >> 4) & 15; digits[34] = sum & 15;
}

/* A signing leaf records each chain at its message digit and completes the
   chain to authenticate the leaf. Other leaves only need the endpoints. */
static void wots_leaf(const hash_ctx *c, unsigned layer, uint64_t tree,
                      unsigned index, const byte digits[LEN], byte *sig, byte out[N]) {
    byte a[22], ends[LEN*N];
    address(a, layer, tree, WOTS_PRF, index, 0, 0);
    for (unsigned i = 0; i < LEN; ++i) {
        byte *v = ends + i*N;
        a[9] = WOTS_PRF; a[17] = (byte)i; a[21] = 0;
        thash(c, a, c->sk, N, v);
        a[9] = WOTS_HASH;
        for (unsigned j = 0; j < 15; ++j) {
            if (sig && j == digits[i]) memcpy(sig + i*N, v, N);
            a[21] = (byte)j;
            thash(c, a, v, N, v);
        }
        if (sig && digits[i] == 15) memcpy(sig + i*N, v, N);
    }
    address(a, layer, tree, WOTS_PK, index, 0, 0);
    thash(c, a, ends, sizeof(ends), out);
}

/* Process leaves in ascending order. stack[h] holds the completed left
   subtree when the next right subtree of height h becomes available. */
static void signed_tree(const hash_ctx *c, unsigned layer, uint64_t tree,
                        unsigned key, int fors, unsigned base, unsigned target,
                        unsigned height, const byte *digits, byte *leaf_sig,
                        byte *path, byte *export_leaves, byte root[N]) {
    byte stack[13][N], node[N], a[22];
    for (unsigned i = 0; i < (1u << height); ++i) {
        unsigned index = base + i;
        if (fors) {
            address(a, layer, tree, FORS_PRF, key, 0, index);
            thash(c, a, c->sk, N, node);
            if (i == target) memcpy(leaf_sig, node, N);
            a[9] = FORS_TREE;
            thash(c, a, node, N, node);
        } else {
            wots_leaf(c, layer, tree, i, digits, i == target ? leaf_sig : NULL, node);
            if (export_leaves) memcpy(export_leaves + i*N, node, N);
        }
        for (unsigned h = 0; ; ++h) {
            if (h == height) { memcpy(root, node, N); break; }
            if (index == (((base + target) >> h) ^ 1u)) memcpy(path + h*N, node, N);
            if (!(index & 1u)) { memcpy(stack[h], node, N); break; }
            index >>= 1;
            parent(c, layer, tree, fors ? FORS_TREE : TREE, key, h+1, index,
                   stack[h], node, node);
        }
    }
}

/* Fixed-size local ABI. sk = SK.seed || SK.prf || PK.seed || PK.root.
   lookup and export_leaves are optional. The caller owns the output buffer. */
int sign_payment(const byte sk[64], const byte digest[32], const byte randomizer[N],
                 lookup_fn lookup, byte *export_leaves, byte sig[SIG_BYTES]) {
    hash_ctx c;
    byte pad[64] = {0}, framed[34] = {0}, prf_input[50], r[32];
    byte hash_input[82], mgf_input[68] = {0}, md[32], a[22], roots[14*N], root[N];
    unsigned mac_len = 0;
    c.sk = sk;
    memcpy(pad, sk + 2*N, N);
    SHA256_Init(&c.prefix); SHA256_Update(&c.prefix, pad, sizeof(pad));
    memcpy(framed + 2, digest, 32);
    memcpy(prf_input, randomizer, N); memcpy(prf_input + N, framed, sizeof(framed));
    if (!HMAC(EVP_sha256(), sk + N, N, prf_input, sizeof(prf_input), r, &mac_len)
        || mac_len != sizeof(r)) return -1;
    memcpy(sig, r, N);
    memcpy(hash_input, r, N); memcpy(hash_input + N, sk + 2*N, 2*N);
    memcpy(hash_input + 3*N, framed, sizeof(framed));
    memcpy(mgf_input, r, N); memcpy(mgf_input + N, sk + 2*N, N);
    SHA256(hash_input, sizeof(hash_input), mgf_input + 2*N);
    SHA256(mgf_input, sizeof(mgf_input), md);
    uint64_t tree = 0;
    for (unsigned i = 21; i < 28; ++i) tree = (tree << 8) | md[i];
    tree &= (UINT64_C(1) << 54) - 1;
    unsigned leaf = (((unsigned)md[28] << 8) | md[29]) & 511;
    byte *p = sig + N;
    for (unsigned i = 0; i < 14; ++i) {
        unsigned target = 0;
        for (unsigned j = 12*i; j < 12*i + 12; ++j)
            target = 2*target + ((md[j/8] >> (7 - j%8)) & 1);
        signed_tree(&c, 0, tree, leaf, 1, i << 12, target, 12, NULL, p, p + N,
                    NULL, roots + i*N);
        p += 13*N;
    }
    address(a, 0, tree, FORS_ROOTS, leaf, 0, 0);
    thash(&c, a, roots, sizeof(roots), root);
    for (unsigned layer = 0; layer < 7; ++layer) {
        byte digits[LEN];
        byte *path = p + LEN*N;
        wots_digits(root, digits);
        if (layer == 6 && lookup) {
            lookup((uint16_t)leaf, path);
            wots_leaf(&c, layer, tree, leaf, digits, p, root);
            unsigned index = leaf;
            for (unsigned h = 0; h < HEIGHT; ++h) {
                const byte *sibling = path + h*N;
                const byte *left = (index & 1) ? sibling : root;
                const byte *right = (index & 1) ? root : sibling;
                index >>= 1;
                parent(&c, layer, tree, TREE, 0, h+1, index, left, right, root);
            }
        } else {
            signed_tree(&c, layer, tree, 0, 0, 0, leaf, HEIGHT, digits, p, path,
                        layer == 6 ? export_leaves : NULL, root);
        }
        p += (LEN + HEIGHT)*N;
        leaf = (unsigned)(tree & 511); tree >>= HEIGHT;
    }
    if (p != sig + SIG_BYTES || CRYPTO_memcmp(root, sk + 3*N, N)) {
        OPENSSL_cleanse(sig, SIG_BYTES);
        return 0;
    }
    return 1;
}
'''


def check(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def as_buffer(data):
    return (U8 * len(data)).from_buffer_copy(data)


def host_paths(pk, leaves):
    levels = [[leaves[i:i+N] for i in range(0, len(leaves), N)]]
    prefix = pk[:N].ljust(64, b'\0')
    for height in range(1, TOP_HEIGHT + 1):
        nodes = levels[-1]
        parents = []
        for j in range(0, len(nodes), 2):
            address = (bytes([6]) + bytes(8) + bytes([2]) + bytes(4)
                       + height.to_bytes(4, 'big') + (j//2).to_bytes(4, 'big'))
            parents.append(hashlib.sha256(prefix + address + nodes[j] + nodes[j+1]).digest()[:N])
        levels.append(parents)
    check(levels[-1] == [pk[N:]], 'public host tree disagrees with stock public key')
    return [b''.join(levels[h][(i >> h) ^ 1] for h in range(TOP_HEIGHT))
            for i in range(1 << TOP_HEIGHT)]


def expected_index(pk, r, message):
    framed = b'\0\0' + message
    inner = hashlib.sha256(r + pk + framed).digest()
    md = hashlib.sha256(r + pk[:N] + inner + bytes(4)).digest()
    return (int.from_bytes(md[21:28], 'big') >> 45) & 511


def timed(fn):
    start = time.thread_time_ns()
    result = fn()
    return result, time.thread_time_ns() - start


def run_key(native, key_number):
    with oqs.Signature(SCHEME) as stock:
        pk = stock.generate_keypair()
        sk = stock.export_secret_key()
        check(len(sk) == 64 and sk[32:] == pk and len(pk) == 32, 'unexpected stock key layout')
        keybuf = as_buffer(sk)
        offline = LOOKUP()
        exported = (U8 * (512*N))()
        enrollment_sig = (U8 * SIG_BYTES)()
        enrollment_msg = hashlib.sha256(b'Sitoshi SLH public cache enrollment' + pk).digest()
        check(native(keybuf, as_buffer(enrollment_msg), as_buffer(secrets.token_bytes(N)),
                     offline, exported, enrollment_sig) == 1, 'enrollment signing failed')
        check(stock.verify(enrollment_msg, bytes(enrollment_sig), pk), 'stock rejected enrollment')
        paths = host_paths(pk, bytes(exported))
        queries = []
        corrupt = False

        @LOOKUP
        def lookup(index, dest):
            queries.append(index)
            path = paths[index]
            if corrupt:
                path = bytes([path[0] ^ 1]) + path[1:]
            ct.memmove(dest, path, len(path))

        # Give stock signing its own untimed warm-up before the balanced panel.
        check(stock.verify(enrollment_msg, stock.sign(enrollment_msg), pk), 'stock warm-up failed')
        orders = list(itertools.permutations(('offline', 'cached', 'stock')))
        if key_number % 2:
            orders.reverse()
        rows = []
        for i, order in enumerate(orders):
            msg = hashlib.sha256(b'Sitoshi SLH payment digest fixture' + pk + bytes([i])).digest()
            opt = secrets.token_bytes(N)
            mb, rb = as_buffer(msg), as_buffer(opt)
            outputs = {name: (U8 * SIG_BYTES)() for name in ('offline', 'cached')}
            signatures, times = {}, {}
            queries.clear()
            for name in order:
                if name == 'stock':
                    signatures[name], times[name] = timed(lambda: stock.sign(msg))
                else:
                    cb = lookup if name == 'cached' else offline
                    result, times[name] = timed(lambda: native(keybuf, mb, rb, cb, None, outputs[name]))
                    check(result == 1, 'native signing failed: ' + name)
                    signatures[name] = bytes(outputs[name])
            sig = signatures['offline']
            check(sig == signatures['cached'], 'cached and offline signature differ')
            check(sig[:N] == hmac.digest(sk[N:2*N], opt + b'\0\0' + msg, 'sha256')[:N], 'R mismatch')
            check(queries == [expected_index(pk, sig[:N], msg)], 'unexpected host lookup')
            check(all(len(s) == SIG_BYTES and stock.verify(msg, s, pk) for s in signatures.values()),
                  'stock verifier rejected a complete signature')
            changed = bytes([msg[0] ^ 1]) + msg[1:]
            check(not stock.verify(changed, sig, pk), 'changed digest verified')
            rows.append({'order': order, 'top_index': queries[0], 'thread_ns': times})

        corrupt = True
        failed = (U8 * SIG_BYTES)(*([255] * SIG_BYTES))
        check(native(keybuf, mb, rb, lookup, None, failed) == 0 and not any(failed),
              'corrupt path did not invalidate and clear the output')
        check(native(keybuf, mb, rb, offline, None, failed) == 1 and bytes(failed) == sig,
              'offline retry did not reproduce the authorized signature')
        return {'public_key': pk.hex(), 'trials': rows}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    check(SCHEME in oqs.get_enabled_sig_mechanisms(), 'stock pure SHA2-128s mechanism unavailable')
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        source = root / 'sign.c'
        library = root / 'sign.so'
        source.write_text(C_SOURCE)
        subprocess.run(['cc', '-std=c11', '-O3', '-fPIC', '-shared', '-Wno-deprecated-declarations',
                        str(source), '-o', str(library), '-lcrypto'], check=True)
        module = ct.CDLL(str(library))
        native = module.sign_payment
        native.argtypes = [PTR, PTR, PTR, LOOKUP, PTR, PTR]
        native.restype = ct.c_int
        panels = [run_key(native, i) for i in range(2)]
    times = [row['thread_ns'] for panel in panels for row in panel['trials']]
    print(json.dumps({
        'status': 'PASS', 'scheme': SCHEME, 'cpu': cpu, 'arch': platform.machine(),
        'liboqs': oqs.oqs_version(), 'signature_bytes': SIG_BYTES,
        'public_enrollment_bytes': 512*N, 'warm_index_bytes': 2, 'warm_path_bytes': TOP_HEIGHT*N,
        'median_complete_sign_ms': {k: statistics.median(t[k] for t in times)/1e6 for k in times[0]},
        'median_paired_offline_over_cached': statistics.median(t['offline']/t['cached'] for t in times),
        'median_paired_stock_over_cached': statistics.median(t['stock']/t['cached'] for t in times),
        'cached_beats_offline_pairs': sum(t['cached'] < t['offline'] for t in times),
        'cached_beats_stock_pairs': sum(t['cached'] < t['stock'] for t in times), 'panels': panels,
        'scope': 'Complete signing of precomputed 32-byte digest fixtures on one server thread. The cached timer includes one in-process Python host lookup and copy. Both reference paths use identical preselected randomness. Stock timing includes its own RNG and Python wrapper. Enrollment exports all 512 public leaves for a simple independent host implementation. Hardware transport, device RAM, physical leakage and Bitcoin sighash generation are outside the timing.'
    }, sort_keys=True))


if __name__ == '__main__':
    main()
