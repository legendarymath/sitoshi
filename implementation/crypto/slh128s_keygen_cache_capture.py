"""Capture SHA2-128s top-tree nodes during key generation. Run with Python 3, oqs, a C compiler and libcrypto."""
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile
import time

import oqs


NATIVE = r'''
#include <openssl/sha.h>
#include <stdint.h>
#include <string.h>

enum { N = 16, HEIGHT = 9, CHAINS = 35 };
typedef struct {
    SHA256_CTX prefix;
    uint64_t calls;
} Engine;

static void word(unsigned char *out, unsigned value) {
    out[0] = (unsigned char)(value >> 24);
    out[1] = (unsigned char)(value >> 16);
    out[2] = (unsigned char)(value >> 8);
    out[3] = (unsigned char)value;
}

/* Top layer is 6 and tree address is zero. a,b are the final two address words. */
static void addressed(Engine *engine, unsigned type, unsigned keypair, unsigned a,
                      unsigned b, const unsigned char *data, size_t len, unsigned char *out) {
    SHA256_CTX ctx = engine->prefix;
    unsigned char addr[22] = {6}, digest[32];
    addr[9] = (unsigned char)type;
    word(addr + 10, keypair);
    word(addr + 14, a);
    word(addr + 18, b);
    SHA256_Update(&ctx, addr, sizeof(addr));
    SHA256_Update(&ctx, data, len);
    SHA256_Final(digest, &ctx);
    memcpy(out, digest, N);
    engine->calls++;
}

static void wots_leaf(Engine *engine, const unsigned char *sk_seed,
                      unsigned leaf, unsigned char *out) {
    unsigned char endpoints[CHAINS * N];
    for (unsigned chain = 0; chain < CHAINS; chain++) {
        unsigned char *node = endpoints + chain * N;
        addressed(engine, 5, leaf, chain, 0, sk_seed, N, node);
        for (unsigned step = 0; step < 15; step++)
            addressed(engine, 0, leaf, chain, step, node, N, node);
    }
    addressed(engine, 1, leaf, 0, 0, endpoints, sizeof(endpoints), out);
}

/* out_cache == NULL selects ordinary root generation. The root and stack schedule are shared. */
uint64_t top_root(const unsigned char *sk_seed, const unsigned char *pk_seed,
                  unsigned char *root, unsigned char *out_cache) {
    Engine engine;
    unsigned char padded_seed[64] = {0}, stack[HEIGHT + 1][N];
    memcpy(padded_seed, pk_seed, N);
    SHA256_Init(&engine.prefix);
    SHA256_Update(&engine.prefix, padded_seed, sizeof(padded_seed));
    engine.calls = 0;
    for (unsigned leaf = 0; leaf < (1u << HEIGHT); leaf++) {
        unsigned char node[N], pair[2 * N];
        unsigned index = leaf, h = 0;
        wots_leaf(&engine, sk_seed, leaf, node);
        while (index & 1u) {
            memcpy(pair, stack[h], N);
            memcpy(pair + N, node, N);
            index >>= 1;
            h++;
            addressed(&engine, 2, 0, h, index, pair, sizeof(pair), node);
            if (out_cache && h == 5) memcpy(out_cache + index * N, node, N);
        }
        memcpy(stack[h], node, N);
    }
    memcpy(root, stack[HEIGHT], N);
    return engine.calls;
}
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def build_tree(native, secret_seed, public_seed, capture):
    root = ct.create_string_buffer(16)
    cache = ct.create_string_buffer(256) if capture else None
    start = time.thread_time_ns()
    calls = native(secret_seed, public_seed, root, cache)
    elapsed = time.thread_time_ns() - start
    return root.raw, cache.raw if capture else None, calls, elapsed


def upper_levels(public_seed, cache):
    require(len(cache) == 256, 'wrong cache length')
    levels = [[cache[i:i + 16] for i in range(0, 256, 16)]]
    for height in range(6, 10):
        previous = levels[-1]
        parents = []
        for index in range(len(previous) // 2):
            address = bytes([6]) + bytes(8) + bytes([2]) + bytes(4)
            address += height.to_bytes(4, 'big') + index.to_bytes(4, 'big')
            pair = previous[2 * index] + previous[2 * index + 1]
            parents.append(hashlib.sha256(public_seed + bytes(48) + address + pair).digest()[:16])
        levels.append(parents)
    return levels


def top_leaf(public_key, message, signature):
    # Pure FIPS 205 with empty context. The SHA2-128s H_msg output fits one MGF1 block.
    randomizer = signature[:16]
    inner = hashlib.sha256(randomizer + public_key + b'\x00\x00' + message).digest()
    expanded = hashlib.sha256(randomizer + public_key[:16] + inner + bytes(4)).digest()
    tree = int.from_bytes(expanded[21:28], 'big') & ((1 << 54) - 1)
    return tree >> 45


def compare_signature_path(signer, public_key, levels, message):
    sig = signer.sign(message)
    require(len(sig) == 7856 and signer.verify(message, sig, public_key), 'liboqs positive control')
    require(not signer.verify(message + b'!', sig, public_key), 'liboqs changed-message control')
    leaf = top_leaf(public_key, message, sig)
    subtree = leaf >> 5
    expected = b''.join(level[(subtree >> offset) ^ 1] for offset, level in enumerate(levels[:-1]))
    require(expected == sig[-64:], 'upper authentication path differs from liboqs')
    return leaf


def measure_key(native, mechanism, key_number):
    with oqs.Signature(mechanism) as signer:
        public_key = signer.generate_keypair()
        secret_key = signer.export_secret_key()
        require(len(secret_key) == 64 and len(public_key) == 32 and secret_key[32:] == public_key,
                'unexpected SHA2-128s key layout')
        sk_seed, pk_seed, expected_root = secret_key[:16], public_key[:16], public_key[16:]
        oracle_calls = 512 * (35 * (1 + 15) + 1) + 511
        baseline = build_tree(native, sk_seed, pk_seed, False)
        captured = build_tree(native, sk_seed, pk_seed, True)
        require(baseline[0] == captured[0] == expected_root, 'enrolled root mismatch')
        cache = captured[1]
        levels = upper_levels(pk_seed, cache)
        require(levels[-1] == [expected_root], 'cache opening failed')
        for slot in range(16):
            altered = bytearray(cache)
            altered[16 * slot] ^= 1
            require(upper_levels(pk_seed, altered)[-1] != [expected_root], 'changed slot accepted')
        leaves = [compare_signature_path(signer, public_key, levels,
                  f'Sitoshi/cache-capture/{key_number}/{sample}'.encode()) for sample in range(4)]
        pairs = []
        for trial in range(8):
            first = bool((key_number + trial) % 2)
            timings = {}
            for capture in (first, not first):
                root, blob, calls, elapsed = build_tree(native, sk_seed, pk_seed, capture)
                require(root == expected_root and calls == oracle_calls, 'root or hash count changed')
                require(blob == (cache if capture else None), 'nondeterministic cache')
                timings['fused_ns' if capture else 'ordinary_ns'] = elapsed
            pairs.append({**timings, 'fused_first': first,
                          'fused_minus_ordinary_ns': timings['fused_ns'] - timings['ordinary_ns']})
        return {'public_key_sha256': hashlib.sha256(public_key).hexdigest(),
                'cache_sha256': hashlib.sha256(cache).hexdigest(), 'observed_top_leaves': leaves,
                'ordinary_addressed_calls': baseline[2], 'fused_addressed_calls': captured[2],
                'changed_slot_controls': 16, 'pairs': pairs,
                'median_paired_delta_ns': statistics.median(p['fused_minus_ordinary_ns'] for p in pairs)}


def main():
    aliases = ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s')
    enabled = set(oqs.get_enabled_sig_mechanisms())
    mechanism = next((a for a in aliases if a in enabled), None)
    require(mechanism is not None, 'pure SLH-DSA-SHA2-128s unavailable')
    cpus = os.sched_getaffinity(0)
    cpu = min(cpus)
    os.sched_setaffinity(0, {cpu})
    try:
        with tempfile.TemporaryDirectory() as directory:
            source, library = Path(directory) / 'capture.c', Path(directory) / 'capture.so'
            source.write_text(NATIVE, encoding='ascii')
            subprocess.run(['cc', '-O2', '-std=c11', '-fPIC', '-shared', '-Wno-deprecated-declarations',
                            str(source), '-lcrypto', '-o', str(library)], check=True)
            dll = ct.CDLL(str(library))
            native = dll.top_root
            native.argtypes = [ct.c_char_p, ct.c_char_p, ct.c_void_p, ct.c_void_p]
            native.restype = ct.c_uint64
            rows = [measure_key(native, mechanism, key) for key in range(4)]
    finally:
        os.sched_setaffinity(0, cpus)
    print(json.dumps({'status': 'PASS', 'mechanism': mechanism, 'cpu': cpu, 'machine': platform.machine(),
                      'liboqs': oqs.oqs_version(), 'cache_bytes': 256, 'keys': rows,
                      'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                      'scope': 'Native top-root construction from liboqs key seeds. Timings include the ctypes call and exclude entropy generation, flash writes and later cache opening. Hash counts cover addressed evaluations. Firmware latency, physical RAM and leakage remain unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
