"""Measure a public top-tree cache in a complete SLH-DSA-SHA2-128s signer.

Research benchmark on synthetic payments. The native code uses secret-dependent
branches and ordinary host memory. It is unsuitable for production signing.
The baseline and cache paths share the signer and deterministic randomizer.
liboqs generates the enrolled keys and independently checks the signatures.
"""
import ctypes as ct
import hashlib
import hmac
import json
import math
import os
import platform
import statistics
import struct
import subprocess
import tempfile
import time
from pathlib import Path

import oqs


C_SOURCE = r'''
#include <openssl/sha.h>
#include <stdint.h>
#include <string.h>

typedef unsigned char byte;
enum { N = 16, CHAINS = 35, FORS_TREES = 14 };
enum { WOTS_HASH, WOTS_PK, XMSS_TREE, FORS_TREE, FORS_ROOTS, WOTS_PRF, FORS_PRF };

typedef struct {
    SHA256_CTX prefix;
    const byte *secret;
    uint64_t tree;
    uint32_t layer, keypair, target, height, leaves;
    int fors;
    byte digits[CHAINS];
    byte *selected, *auth;
    const byte *cut;
} State;

static void be32(byte *out, uint32_t value) {
    for (int i = 3; i >= 0; --i) { out[i] = (byte)value; value >>= 8; }
}

static void init(State *s, const byte *secret, const byte *public_seed,
                 uint32_t layer, uint64_t tree) {
    byte block[64] = {0};
    memset(s, 0, sizeof(*s));
    memcpy(block, public_seed, N);
    SHA256_Init(&s->prefix);
    SHA256_Update(&s->prefix, block, sizeof(block));
    s->secret = secret;
    s->layer = layer;
    s->tree = tree;
}

/* SHA2 compressed address: layer, tree, type, key pair, two type-specific words. */
static void address(const State *s, byte a[22], byte type, uint32_t kp,
                    uint32_t first, uint32_t second) {
    a[0] = (byte)s->layer;
    be32(a + 1, (uint32_t)(s->tree >> 32));
    be32(a + 5, (uint32_t)s->tree);
    a[9] = type;
    be32(a + 10, kp);
    be32(a + 14, first);
    be32(a + 18, second);
}

static void tweak(const State *s, const byte a[22], const byte *input,
                  size_t length, byte out[N]) {
    SHA256_CTX ctx = s->prefix;
    byte digest[SHA256_DIGEST_LENGTH];
    SHA256_Update(&ctx, a, 22);
    SHA256_Update(&ctx, input, length);
    SHA256_Final(digest, &ctx);
    memcpy(out, digest, N);
}

static void wots_leaf(State *s, uint32_t index, byte out[N]) {
    byte ends[CHAINS * N], a[22];
    byte *signature = index == s->target ? s->selected : NULL;
    ++s->leaves;
    for (uint32_t chain = 0; chain < CHAINS; ++chain) {
        byte *x = ends + chain * N;
        address(s, a, WOTS_PRF, index, chain, 0);
        tweak(s, a, s->secret, N, x);
        a[9] = WOTS_HASH;
        for (unsigned step = 0; step <= 15; ++step) {
            if (signature && step == s->digits[chain])
                memcpy(signature + chain * N, x, N);
            if (step == 15) break;
            a[21] = (byte)step;
            tweak(s, a, x, N, x);
        }
    }
    address(s, a, WOTS_PK, index, 0, 0);
    tweak(s, a, ends, sizeof(ends), out);
}

static void fors_leaf(State *s, uint32_t index, byte out[N]) {
    byte a[22], secret[N];
    address(s, a, FORS_PRF, s->keypair, 0, index);
    tweak(s, a, s->secret, N, secret);
    if (index == s->target) memcpy(s->selected, secret, N);
    a[9] = FORS_TREE;
    tweak(s, a, secret, N, out);
}

/* At height five, only the subtree containing the signing leaf is expanded.
   The other fifteen public roots come from the authenticated cache. */
static void node(State *s, unsigned height, uint32_t index, byte out[N]) {
    if (s->cut && height == 5 && index != (s->target >> 5)) {
        memcpy(out, s->cut + index * N, N);
    } else if (height == 0) {
        if (s->fors) fors_leaf(s, index, out);
        else wots_leaf(s, index, out);
    } else {
        byte children[2 * N], a[22];
        node(s, height - 1, 2 * index, children);
        node(s, height - 1, 2 * index + 1, children + N);
        address(s, a, s->fors ? FORS_TREE : XMSS_TREE,
                s->fors ? s->keypair : 0, height, index);
        tweak(s, a, children, sizeof(children), out);
    }
    if (s->auth && height < s->height && index == ((s->target >> height) ^ 1u))
        memcpy(s->auth + height * N, out, N);
}

void build_cut(const byte *secret, const byte *public_seed, byte *out) {
    State s;
    init(&s, secret, public_seed, 6, 0);
    for (unsigned i = 0; i < 16; ++i) node(&s, 5, i, out + i * N);
}

void forest(const byte *secret, const byte *public_seed, uint64_t tree,
            uint32_t keypair, const uint16_t *indices, byte *sig, byte *root) {
    State s;
    byte roots[FORS_TREES * N], a[22];
    init(&s, secret, public_seed, 0, tree);
    s.fors = 1;
    s.keypair = keypair;
    s.height = 12;
    for (unsigned i = 0; i < FORS_TREES; ++i) {
        s.target = (i << 12) + indices[i];
        s.selected = sig + i * 13 * N;
        s.auth = s.selected + N;
        node(&s, 12, i, roots + i * N);
    }
    address(&s, a, FORS_ROOTS, keypair, 0, 0);
    tweak(&s, a, roots, sizeof(roots), root);
}

uint32_t xmss(const byte *secret, const byte *public_seed, uint32_t layer,
              uint64_t tree, uint32_t leaf, const byte *message, const byte *cut,
              byte *sig, byte *root) {
    State s;
    unsigned checksum = 0;
    init(&s, secret, public_seed, layer, tree);
    s.height = 9;
    s.target = leaf;
    s.cut = cut;
    s.selected = sig;
    s.auth = sig + CHAINS * N;
    for (unsigned i = 0; i < 32; ++i) {
        unsigned digit = (message[i / 2] >> ((i % 2 == 0) ? 4 : 0)) & 15;
        s.digits[i] = (byte)digit;
        checksum += 15 - digit;
    }
    s.digits[32] = (byte)(checksum >> 8);
    s.digits[33] = (byte)((checksum >> 4) & 15);
    s.digits[34] = (byte)(checksum & 15);
    node(&s, 9, 0, root);
    return s.leaves;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def native(directory):
    src = Path(directory) / 'slh.c'
    so = Path(directory) / 'slh.so'
    src.write_text(C_SOURCE, encoding='utf-8')
    subprocess.run(['cc', '-O3', '-std=c11', '-Wno-deprecated-declarations', '-shared',
                    '-fPIC', str(src), '-lcrypto', '-o', str(so)], check=True)
    lib = ct.CDLL(str(so))
    p, u32, u64 = ct.c_void_p, ct.c_uint32, ct.c_uint64
    lib.build_cut.argtypes = [p, p, p]
    lib.build_cut.restype = None
    lib.forest.argtypes = [p, p, u64, u32, ct.POINTER(ct.c_uint16), p, p]
    lib.forest.restype = None
    lib.xmss.argtypes = [p, p, u32, u64, u32, p, p, p, p]
    lib.xmss.restype = u32
    return lib


def sha(data):
    return hashlib.sha256(data).digest()


def open_cache(pk, data):
    if len(pk) != 32 or len(data) != 256:
        raise ValueError('wrong key or cache length')
    nodes = [data[i:i + 16] for i in range(0, len(data), 16)]
    prefix = pk[:16] + bytes(48)
    for height in range(6, 10):
        parents = []
        for i in range(0, len(nodes), 2):
            addr = struct.pack('>BQBIII', 6, 0, 2, 0, height, i // 2)
            parents.append(sha(prefix + addr + nodes[i] + nodes[i + 1])[:16])
        nodes = parents
    if not hmac.compare_digest(nodes[0], pk[16:]):
        raise ValueError('cache does not match enrolled root')
    return data


def sign(lib, sk, message, cache):
    secret, prf, seed, enrolled = (sk[i:i + 16] for i in range(0, 64, 16))
    payload = bytes(2) + message  # Pure SLH-DSA, empty context.
    randomizer = hmac.digest(prf, seed + payload, 'sha256')[:16]
    inner = sha(randomizer + seed + enrolled + payload)
    digest = sha(randomizer + seed + inner + bytes(4))[:30]  # First MGF1 block.
    md = int.from_bytes(digest[:21], 'big')
    indices = (ct.c_uint16 * 14)(*[(md >> (12 * (13 - i))) & 4095 for i in range(14)])
    tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(digest[28:], 'big') & 511
    root = ct.create_string_buffer(16)
    fors = ct.create_string_buffer(14 * 13 * 16)
    lib.forest(secret, seed, tree, leaf, indices, fors, root)
    pieces = [randomizer, fors.raw]
    counts = []
    for layer in range(7):
        part = ct.create_string_buffer((35 + 9) * 16)
        require(layer != 6 or tree == 0, 'top tree address')
        counts.append(lib.xmss(secret, seed, layer, tree, leaf, root.raw,
                               cache if layer == 6 else None, part, root))
        pieces.append(part.raw)
        leaf, tree = tree & 511, tree >> 9
    require(root.raw == enrolled, 'signer reconstructed a different enrolled root')
    return b''.join(pieces), counts


def timed(fn, *args):
    start = time.thread_time_ns()
    value = fn(*args)
    return value, time.thread_time_ns() - start


def exercise(lib, mechanism):
    rows, setups, previous_cut = [], [], None
    for key_number in range(2):
        with oqs.Signature(mechanism) as oracle:
            pk = oracle.generate_keypair()
            sk = oracle.export_secret_key()
            require(len(sk) == 64 and len(pk) == 32 and sk[32:] == pk, 'key layout')
            buffer = ct.create_string_buffer(256)
            _, build_ns = timed(lib.build_cut, sk[:16], pk[:16], buffer)
            cut, open_ns = timed(open_cache, pk, buffer.raw)
            invalid = [cut[:-1], cut + bytes(1), cut[16:32] + cut[:16] + cut[32:]]
            for slot in range(16):
                damaged = bytearray(cut)
                damaged[16 * slot] ^= 1
                invalid.append(bytes(damaged))
            if previous_cut is not None:
                invalid.append(previous_cut)
            for candidate in invalid:
                try:
                    open_cache(pk, candidate)
                except ValueError:
                    continue
                raise RuntimeError('invalid cache accepted')
            previous_cut = cut
            setups.append({'key': key_number, 'cache_build_cpu_ns': build_ns,
                           'cache_open_cpu_ns': open_ns, 'invalid_caches_rejected': len(invalid),
                           'public_key_sha256': sha(pk).hex()})
            for sample in range(4):
                message = sha(b'Sitoshi/SLH/cache/payment' + bytes([key_number, sample]))
                pair, times = {}, {}
                order = ('full', 'cache') if (sample + key_number) % 2 == 0 else ('cache', 'full')
                for mode in order:
                    (sig, counts), ns = timed(sign, lib, sk, message, cut if mode == 'cache' else None)
                    require(counts == [512] * 6 + [32 if mode == 'cache' else 512], 'leaf counter')
                    pair[mode], times[mode] = sig, ns
                sig = pair['cache']
                require(len(sig) == 7856 and sig == pair['full'], 'signature bytes differ')
                require(oracle.verify(message, sig, pk), 'liboqs rejected signature')
                require(not oracle.verify(message + b'!', sig, pk), 'changed payment accepted')
                corrupted = sig[:-1] + bytes([sig[-1] ^ 1])
                require(not oracle.verify(message, corrupted, pk), 'changed top path accepted')
                rows.append({'key': key_number, 'sample': sample, 'first': order[0],
                             'full_cpu_ns': times['full'], 'cache_cpu_ns': times['cache'],
                             'saved_cpu_ns': times['full'] - times['cache'],
                             'signature_sha256': sha(sig).hex()})
    return setups, rows


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    enabled = set(oqs.get_enabled_sig_mechanisms())
    mechanism = next((m for m in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s') if m in enabled), None)
    require(mechanism is not None, 'pure SHA2-128s mechanism unavailable')
    with tempfile.TemporaryDirectory() as directory:
        setups, rows = exercise(native(directory), mechanism)
    for setup in setups:
        saving = statistics.median(r['saved_cpu_ns'] for r in rows if r['key'] == setup['key'])
        setup['median_paired_saving_ns'] = saving
        cost = setup['cache_build_cpu_ns'] + setup['cache_open_cpu_ns']
        setup['estimated_signatures_to_amortize_one_build_and_open'] = math.ceil(cost / saving) if saving > 0 else None
    print(json.dumps({'status': 'PASS', 'scheme': mechanism, 'liboqs': oqs.oqs_version(),
                      'machine': platform.machine(), 'cpu': cpu, 'cache_bytes': 256,
                      'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
                      'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                      'signature_bytes': 7856, 'verified_distinct_signatures': len(rows),
                      'median_full_sign_cpu_ns': statistics.median(r['full_cpu_ns'] for r in rows),
                      'median_cached_sign_cpu_ns': statistics.median(r['cache_cpu_ns'] for r in rows),
                      'median_paired_saving_ns': statistics.median(r['saved_cpu_ns'] for r in rows),
                      'setup': setups, 'pairs': rows,
                      'scope': 'Host CPU for complete deterministic signing with the same research implementation. Setup is separate and charged once in the amortization estimate. Fresh random keys give variable signatures and timings. The cache is public, regenerable, and specific to an enrolled key. Physical wallet RAM, flash I/O, leakage and firmware latency remain unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
