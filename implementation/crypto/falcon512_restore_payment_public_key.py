"""Recover a Falcon-padded-512 wire public key from a liboqs expanded signing key.

Wallet restore experiment. Both native paths compute g/f in Z_q[x]/(x^512+1).
Python checks f*h=g directly against the original liboqs wire key. All key
material stays in process. Timing covers host recovery and ctypes dispatch.
The routine reads f and g. Wallet backup authentication must cover the entire
secret record, including F, and the wallet must retain its payment descriptor.
"""
import ctypes
import hashlib
import json
import os
import platform
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs

N = 512
Q = 12289
ALGORITHM = 'Falcon-padded-512'
ROOT = next(z for z in range(2, Q) if pow(z, N, Q) == Q - 1)
KEYS = 6
PAIRS = 8
REPEATS = 8

NATIVE = r'''
#include <stdint.h>
#include <stddef.h>

#define N 512u
#define Q 12289u

static uint16_t mul(unsigned a, unsigned b) { return (uint16_t)((a * b) % Q); }

static uint16_t power(unsigned a, unsigned exponent) {
    unsigned result = 1;
    while (exponent != 0) {
        if (exponent & 1u) result = mul(result, a);
        a = mul(a, a);
        exponent >>= 1;
    }
    return (uint16_t)result;
}

static int decode_small(const uint8_t *src, uint16_t a[N]) {
    unsigned acc = 0, bits = 0, pos = 0;
    for (unsigned i = 0; i < N; ++i) {
        if (bits < 6) { acc = (acc << 8) | src[pos++]; bits += 8; }
        bits -= 6;
        unsigned v = (acc >> bits) & 63u;
        if (v == 32) return 0;
        a[i] = (uint16_t)(v < 32 ? v : Q + v - 64);
        acc &= (1u << bits) - 1;
    }
    return pos == 384 && bits == 0;
}

static void transform(uint16_t a[N], unsigned omega) {
    for (unsigned i = 1, j = 0; i < N; ++i) {
        unsigned bit = N / 2;
        while (j & bit) { j ^= bit; bit >>= 1; }
        j ^= bit;
        if (i < j) { uint16_t t = a[i]; a[i] = a[j]; a[j] = t; }
    }
    for (unsigned width = 2; width <= N; width <<= 1) {
        unsigned step = power(omega, N / width);
        for (unsigned base = 0; base < N; base += width) {
            unsigned w = 1;
            for (unsigned j = 0; j < width / 2; ++j) {
                unsigned left = base + j, right = left + width / 2;
                unsigned u = a[left], v = mul(a[right], w);
                a[left] = (uint16_t)((u + v) % Q);
                a[right] = (uint16_t)((u + Q - v) % Q);
                w = mul(w, step);
            }
        }
    }
}

static int divide_batch(uint16_t g[N], const uint16_t f[N]) {
    uint16_t prefix[N];
    unsigned product = 1;
    for (unsigned i = 0; i < N; ++i) {
        prefix[i] = (uint16_t)product;
        product = mul(product, f[i]);
    }
    if (!product) return 0;
    unsigned reciprocal = power(product, Q - 2);
    for (unsigned i = N; i-- > 0;) {
        g[i] = mul(g[i], mul(reciprocal, prefix[i]));
        reciprocal = mul(reciprocal, f[i]);
    }
    return 1;
}

static int divide_separately(uint16_t g[N], const uint16_t f[N]) {
    for (unsigned i = 0; i < N; ++i) {
        if (!f[i]) return 0;
        g[i] = mul(g[i], power(f[i], Q - 2));
    }
    return 1;
}

int recover(const uint8_t *sk, size_t length, unsigned root, int batch,
            uint8_t wire[897]) {
    if (length != 1281 || sk[0] != 0x59) return 0;
    uint16_t f[N], g[N];
    if (!decode_small(sk + 1, f) || !decode_small(sk + 385, g)) return 0;
    unsigned twist = 1, omega = mul(root, root);
    for (unsigned i = 0; i < N; ++i) {
        f[i] = mul(f[i], twist);
        g[i] = mul(g[i], twist);
        twist = mul(twist, root);
    }
    transform(f, omega);
    transform(g, omega);
    int ok = batch ? divide_batch(g, f) : divide_separately(g, f);
    if (!ok) return 0;
    transform(g, power(omega, Q - 2));
    unsigned factor = power(N, Q - 2), step = power(root, Q - 2);
    unsigned acc = 0, bits = 0, pos = 1;
    wire[0] = 0x09;
    for (unsigned i = 0; i < N; ++i) {
        acc = (acc << 14) | mul(g[i], factor);
        factor = mul(factor, step);
        bits += 14;
        while (bits >= 8) { bits -= 8; wire[pos++] = (uint8_t)(acc >> bits); }
        acc &= (1u << bits) - 1;
    }
    return pos == 897 && bits == 0;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def unpack(data, width):
    require(len(data) * 8 == N * width, 'unexpected polynomial width')
    value = int.from_bytes(data, 'big')
    mask = (1 << width) - 1
    return [(value >> ((N - 1 - i) * width)) & mask for i in range(N)]


def check_ring_relation(secret, public):
    require(len(secret) == 1281 and secret[0] == 0x59, 'secret framing')
    require(len(public) == 897 and public[0] == 9, 'public framing')
    f, g = ([v if v < 32 else v - 64 for v in unpack(part, 6)]
            for part in (secret[1:385], secret[385:769]))
    h = unpack(public[1:], 14)
    require(-32 not in f and -32 not in g and max(h) < Q, 'coefficient range')
    product = [0] * (2 * N)
    for i, a in enumerate(f):
        for j, b in enumerate(h):
            product[i + j] += a * b
    require(all((product[i] - product[i + N] - g[i]) % Q == 0
                for i in range(N)), 'independent ring check')


def run(recover):
    samples = []
    output = (ctypes.c_uint8 * 897)()
    for key_index in range(KEYS):
        with oqs.Signature(ALGORITHM) as original:
            public = original.generate_keypair()
            secret = original.export_secret_key()
        check_ring_relation(secret, public)
        digest = hashlib.sha256(b'Sitoshi/Falcon/restore-test/' + bytes([key_index])).digest()
        with oqs.Signature(ALGORITHM, secret_key=secret) as restored:
            signature = restored.sign(digest)
        require(len(signature) == 666, 'unexpected signature format')
        with oqs.Signature(ALGORITHM) as verifier:
            for batch in (0, 1):
                require(recover(secret, len(secret), ROOT, batch, output) == 1, 'recovery failed')
                wire = bytes(output)
                require(wire == public, 'changed payment public key')
                require(verifier.verify(digest, signature, wire), 'restored payment signature')
                for bad in (secret[:-1], bytes([0]) + secret[1:],
                            secret[:1] + bytes(384) + secret[385:],
                            secret[:1] + bytes([0x80]) + secret[2:]):
                    require(recover(bad, len(bad), ROOT, batch, output) == 0, 'malformed input accepted')
        for pair in range(PAIRS):
            order = (0, 1) if (key_index + pair) % 2 == 0 else (1, 0)
            timing = {}
            for batch in order:
                start = time.thread_time_ns()
                accepted = 0
                for _ in range(REPEATS):
                    accepted += recover(secret, len(secret), ROOT, batch, output)
                elapsed = time.thread_time_ns() - start
                require(accepted == REPEATS and bytes(output) == public, 'timed path drift')
                timing[batch] = elapsed / REPEATS
            samples.append({'key': key_index, 'pair': pair, 'first_batch': bool(order[0]),
                            'separate_ns': timing[0], 'batch_ns': timing[1]})
    return samples


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as temp:
        source = Path(temp) / 'restore.c'
        library = Path(temp) / 'restore.so'
        source.write_text(NATIVE, encoding='ascii')
        subprocess.run(['cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror',
                        '-fPIC', '-shared', str(source), '-o', str(library)], check=True)
        native = ctypes.CDLL(str(library))
        native.recover.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_uint,
                                   ctypes.c_int, ctypes.POINTER(ctypes.c_uint8)]
        native.recover.restype = ctypes.c_int
        samples = run(native.recover)
    print(json.dumps({'status': 'PASS', 'algorithm': ALGORITHM, 'oqs': oqs.oqs_version(),
                      'cpu': cpu, 'arch': platform.machine(), 'keys': KEYS, 'wire_B': 897,
                      'expanded_secret_B': 1281, 'public_copy_B_required_in_this_backup': 0,
                      'native_source_sha256': hashlib.sha256(NATIVE.encode('ascii')).hexdigest(),
                      'repeats_per_cell': REPEATS, 'samples': samples,
                      'median_paired_batch_over_separate': statistics.median(
                          row['batch_ns'] / row['separate_ns'] for row in samples),
                      'scope': 'Expanded Falcon-padded-512 key and synthetic payment digest. Host CPU timing covers public-key recovery only. Full backup integrity, physical-wallet RAM, latency and side-channel behavior require separate evidence.'}))


if __name__ == '__main__':
    main()
