"""Measure a rebuildable public cache for the upper XMSS layer of SHA2-128s.

Only test-generated keys enter the native harness. The cache has no secret key,
leaf counter or signing entitlement. The measured operation starts with the
upper leaf index and child root, as supplied by the preceding signing layer.
"""
import ctypes as ct
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile
import time

import oqs


NATIVE = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <openssl/crypto.h>
#include <openssl/sha.h>

using Byte = unsigned char;
using Node = std::array<Byte, 16>;
using Address = std::array<Byte, 22>;
using Tail = std::array<Byte, 704>;
constexpr unsigned HEIGHT = 9, CUT = 5, GROUPS = 16;

void be32(Byte *out, uint32_t v) {
    for (int i = 3; i >= 0; --i) { out[i] = Byte(v); v >>= 8; }
}

// All tree numbers in these two upper layers fit in the low 32 bits.
Address address(unsigned layer, unsigned tree, unsigned type, unsigned keypair,
                unsigned word1 = 0, unsigned word2 = 0) {
    Address a{};
    a[0] = Byte(layer);
    be32(a.data() + 5, tree);
    a[9] = Byte(type);
    be32(a.data() + 10, keypair);
    be32(a.data() + 14, word1);
    be32(a.data() + 18, word2);
    return a;
}

struct Engine {
    SHA256_CTX prefix;
    const Byte *secret;
    unsigned layer, tree;

    Engine(const Byte *s, const Byte *p, unsigned l, unsigned t)
        : secret(s), layer(l), tree(t) {
        Byte block[64]{};
        std::memcpy(block, p, 16);
        SHA256_Init(&prefix);
        SHA256_Update(&prefix, block, sizeof(block));
    }

    Node digest(const Address &a, const Byte *data, size_t n) const {
        SHA256_CTX state = prefix;
        Byte full[32];
        SHA256_Update(&state, a.data(), a.size());
        SHA256_Update(&state, data, n);
        SHA256_Final(full, &state);
        Node out;
        std::memcpy(out.data(), full, out.size());
        return out;
    }

    Node parent(unsigned height, unsigned index, const Node &left, const Node &right) const {
        Byte pair[32];
        std::memcpy(pair, left.data(), 16);
        std::memcpy(pair + 16, right.data(), 16);
        return digest(address(layer, tree, 2, 0, height, index), pair, sizeof(pair));
    }

    Node wots_leaf(unsigned index, const unsigned *digits, Byte *signature) const {
        std::array<Byte, 560> endpoints;
        for (unsigned chain = 0; chain < 35; ++chain) {
            auto a = address(layer, tree, 5, index, chain);
            Node v = digest(a, secret, 16);
            a[9] = 0;
            for (unsigned step = 0; step < 16; ++step) {
                if (digits && step == digits[chain])
                    std::memcpy(signature + 16 * chain, v.data(), 16);
                if (step < 15) {
                    a[21] = Byte(step);
                    v = digest(a, v.data(), 16);
                }
            }
            std::memcpy(endpoints.data() + 16 * chain, v.data(), 16);
        }
        return digest(address(layer, tree, 1, index), endpoints.data(), endpoints.size());
    }
};

// Consume an aligned power-of-two interval. first is a node index at base_height.
// Save each sibling on the target path at its absolute height in the XMSS tree.
template<class Source>
Node reduce(const Engine &e, unsigned first, unsigned base_height, unsigned count,
            int target, Byte *auth, Source source) {
    std::array<Node, HEIGHT + 1> pending{};
    Node v{};
    for (unsigned j = 0; j < count; ++j) {
        unsigned index = first + j, h = base_height;
        v = source(index);
        for (;;) {
            if (target >= 0 && h < HEIGHT && index == ((unsigned(target) >> h) ^ 1u))
                std::memcpy(auth + 16 * h, v.data(), 16);
            if (((j >> (h - base_height)) & 1u) == 0) break;
            index >>= 1;
            v = e.parent(h + 1, index, pending[h], v);
            ++h;
        }
        pending[h] = v;
    }
    return v;
}

void lengths(const Byte *message, unsigned *digits) {
    unsigned checksum = 0;
    for (unsigned i = 0; i < 32; ++i) {
        digits[i] = (message[i / 2] >> ((i % 2) ? 0 : 4)) & 15;
        checksum += 15 - digits[i];
    }
    digits[32] = checksum >> 8;
    digits[33] = (checksum >> 4) & 15;
    digits[34] = checksum & 15;
}

extern "C" void make_cache(const Byte *seed, const Byte *pub, Byte *out) {
    Engine e(seed, pub, 6, 0);
    for (unsigned g = 0; g < GROUPS; ++g) {
        Node root = reduce(e, g << CUT, 0, 1u << CUT, -1, nullptr,
                           [&](unsigned i) { return e.wots_leaf(i, nullptr, nullptr); });
        std::memcpy(out + 16 * g, root.data(), 16);
    }
}

// Recreate the real message of the upper WOTS+ signature from the test key.
// This fixture builder runs outside the signing timer.
extern "C" void child_root(const Byte *seed, const Byte *pub, unsigned index, Byte *out) {
    Engine e(seed, pub, 5, index);
    Node root = reduce(e, 0, 0, 512, -1, nullptr,
                       [&](unsigned i) { return e.wots_leaf(i, nullptr, nullptr); });
    std::memcpy(out, root.data(), 16);
}

// Zero cache bytes select full traversal. A rejected cache produces no output.
extern "C" int sign_top(const Byte *seed, const Byte *pub, const Byte *pkroot,
                        unsigned index, const Byte *child, const Byte *cache,
                        size_t cache_size, Byte *out) {
    if (index >= 512 || (cache_size != 0 && (cache_size != 256 || !cache))) return 0;
    Engine e(seed, pub, 6, 0);
    Tail tail{};
    unsigned digits[35];
    lengths(child, digits);
    auto leaf = [&](unsigned i) {
        return e.wots_leaf(i, i == index ? digits : nullptr, tail.data());
    };
    Byte *auth = tail.data() + 560;
    Node root;
    if (cache_size == 0) {
        root = reduce(e, 0, 0, 512, int(index), auth, leaf);
    } else {
        unsigned group = index >> CUT;
        Node own = reduce(e, group << CUT, 0, 1u << CUT, int(index), auth, leaf);
        if (CRYPTO_memcmp(own.data(), cache + 16 * group, 16)) return 0;
        root = reduce(e, 0, CUT, GROUPS, int(index), auth, [&](unsigned g) {
            Node n;
            std::memcpy(n.data(), cache + 16 * g, 16);
            return n;
        });
    }
    if (CRYPTO_memcmp(root.data(), pkroot, 16)) return 0;
    std::memcpy(out, tail.data(), tail.size());
    return 1;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def select_scheme():
    names = oqs.get_enabled_sig_mechanisms()
    norm = lambda s: ''.join(c for c in s.lower() if c.isalnum())
    for wanted, pure in [('slhdsapuresha2128s', True), ('slhdsasha2128s', True),
                         ('sphincssha2128ssimple', False)]:
        for name in names:
            if norm(name) == wanted:
                return name, pure
    raise RuntimeError(f'No supported SHA2-128s signer among {[s for s in names if "128s" in s.lower()]}')


def top_index(pk, message, signature, pure):
    body = (b'\x00\x00' if pure else b'') + message
    r = signature[:16]
    inner = hashlib.sha256(r + pk + body).digest()
    mgf_block = hashlib.sha256(r + pk[:16] + inner + bytes(4)).digest()
    tree = int.from_bytes(mgf_block[21:28], 'big') & ((1 << 54) - 1)
    return tree >> 45


def load_native(directory):
    source = Path(directory) / 'upper.cpp'
    library = Path(directory) / 'upper.so'
    source.write_text(NATIVE, encoding='utf-8')
    subprocess.run(['g++', '-std=c++14', '-O2', '-fPIC', '-shared',
                    '-Wno-deprecated-declarations', str(source), '-lcrypto', '-o', str(library)], check=True)
    lib = ct.CDLL(str(library))
    buf = ct.c_void_p
    lib.make_cache.argtypes = [buf, buf, buf]
    lib.make_cache.restype = None
    lib.child_root.argtypes = [buf, buf, ct.c_uint, buf]
    lib.child_root.restype = None
    lib.sign_top.argtypes = [buf, buf, buf, ct.c_uint, buf, buf, ct.c_size_t, buf]
    lib.sign_top.restype = ct.c_int
    return lib


def invoke(lib, seed, pk, index, child, cache):
    sentinel = b'\xa5' * 704
    out = ct.create_string_buffer(sentinel, 704)
    ok = lib.sign_top(seed, pk[:16], pk[16:], index, child, cache, len(cache), out)
    if not ok:
        require(out.raw == sentinel, 'failed call modified output')
        return None
    return out.raw


def wallet_sign(lib, seed, pk, index, child, cache):
    tail = invoke(lib, seed, pk, index, child, cache)
    if tail is None and cache:
        tail = invoke(lib, seed, pk, index, child, b'')
    require(tail is not None, 'full traversal failed the public-root check')
    return tail


def timed(call):
    start = time.thread_time_ns()
    result = call()
    return result, time.thread_time_ns() - start


def run(lib):
    scheme, pure = select_scheme()
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    key_rows = []
    all_ratios = []
    for key_number in range(2):
        with oqs.Signature(scheme) as signer:
            pk = signer.generate_keypair()
            sk = signer.export_secret_key()
            require(len(pk) == 32 and len(sk) == 64 and sk[32:] == pk, 'unexpected stock key layout')
            seed = sk[:16]
            buf = ct.create_string_buffer(256)
            _, build = timed(lambda: lib.make_cache(seed, pk[:16], buf))
            cache = buf.raw
            fixtures = []
            for j in range(4):
                msg = hashlib.sha256(f'Sitoshi upper cache / {key_number} / {j}'.encode()).digest()
                sig = signer.sign(msg)
                require(len(sig) == 7856 and signer.verify(msg, sig, pk), 'stock fixture failed')
                index = top_index(pk, msg, sig, pure)
                childbuf = ct.create_string_buffer(16)
                lib.child_root(seed, pk[:16], index, childbuf)
                child = childbuf.raw
                for representation in (cache, b''):
                    tail = wallet_sign(lib, seed, pk, index, child, representation)
                    require(tail == sig[-704:], f'upper layer differs from stock at leaf {index}')
                    require(signer.verify(msg, sig[:-704] + tail, pk), 'reconstructed signature rejected')
                fixtures.append((index, child, sig[-704:]))
            key_rows.append((seed, pk, cache, fixtures, build))

    panels = []
    for k, (seed, pk, cache, fixtures, build) in enumerate(key_rows):
        group = fixtures[0][0] >> 5
        index, child, expected = fixtures[0]
        damaged = []
        for g in (group, group ^ 1):
            altered = bytearray(cache)
            altered[16 * g] ^= 1
            damaged.append(bytes(altered))
        for bad in [*damaged, key_rows[1-k][2], cache[:-1], cache + b'\x00']:
            require(invoke(lib, seed, pk, index, child, bad) is None, 'bad cache accepted')
            require(wallet_sign(lib, seed, pk, index, child, bad) == expected, 'fallback differs from stock')
        pairs = []
        for trial in range(6):
            for j, (index, child, expected) in enumerate(fixtures):
                samples = {}
                order = ('full', 'cached') if (trial + j) % 2 == 0 else ('cached', 'full')
                for mode in order:
                    data = cache if mode == 'cached' else b''
                    tail, elapsed = timed(lambda: wallet_sign(lib, seed, pk, index, child, data))
                    require(tail == expected, 'timed result differs from stock')
                    samples[mode] = elapsed
                pairs.append(samples)
        ratios = [p['full'] / p['cached'] for p in pairs]
        all_ratios.extend(ratios)
        saving = statistics.median(p['full'] - p['cached'] for p in pairs)
        panels.append({'cache_build_cpu_ms': build / 1e6, 'top_leaf_indices': [f[0] for f in fixtures],
                       'median_full_cpu_ms': statistics.median(p['full'] for p in pairs) / 1e6,
                       'median_cached_cpu_ms': statistics.median(p['cached'] for p in pairs) / 1e6,
                       'median_paired_full_over_cached': statistics.median(ratios),
                       'cached_faster_pairs': sum(r > 1 for r in ratios), 'pairs': len(pairs),
                       'estimated_signatures_to_repay_build': math.ceil(build / saving) if saving > 0 else None,
                       'raw_paired_cpu_ns': pairs})
    return {'status': 'PASS', 'algorithm': scheme, 'backend_scope': 'standardized pure, empty context' if pure else 'legacy SPHINCS+ simple',
            'architecture': platform.machine(), 'cpu': core, 'clock': 'thread CPU time, includes ctypes wrapper',
            'cache_bytes': 256, 'upper_layer_bytes': 704, 'stock_signature_bytes': 7856,
            'stock_fixture_count': 8, 'rejected_cache_and_successful_fallback_cases': 10,
            'median_paired_top_layer_speedup': statistics.median(all_ratios), 'keys': panels,
            'scope': 'Native upper-layer kernel on one host with cache in memory. Device flash I/O, physical leakage, full signing latency and hardware-wallet RAM are unmeasured.'}


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(run(load_native(directory)), sort_keys=True))
