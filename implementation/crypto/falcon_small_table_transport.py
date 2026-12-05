"""Benchmark a small-table transport for Falcon-padded-512. Run with python3.

The experimental item carries a tag, the original nonce, six low bits per
folded coefficient, a little-endian rANS state and its renormalization bytes.
The table is public and fixed before key generation. Every signature stands
alone. Bitcoin item lengths include CompactSize and exclude key disclosure.
"""
import ctypes as ct
import hashlib
import json
import os
import platform
import statistics
import subprocess
import tempfile
import time
from decimal import Decimal, localcontext
from pathlib import Path

import oqs


N = 512
PADDED = 666
MAX_ITEM = 1453
LOWER = 1 << 23
TOTAL = 1 << 15
TAG = 0xE1


def cumulative_table():
    # Midpoint Gaussian masses for groups spanning 32 absolute magnitudes.
    # Reserve one count for each group, then use largest-remainder rounding.
    with localcontext() as ctx:
        ctx.prec = 70
        sigma = Decimal('165.7')
        weights = [(-(Decimal(32 * i + 16) ** 2) / (2 * sigma ** 2)).exp() for i in range(64)]
        mass = sum(weights)
        quotas = [(TOTAL - 64) * w / mass for w in weights]
        counts = [1 + int(q) for q in quotas]
        order = sorted(range(64), key=lambda i: (-(quotas[i] - int(quotas[i])), i))
        for i in order[:TOTAL - sum(counts)]:
            counts[i] += 1
    edges = [0]
    for count in counts:
        edges.append(edges[-1] + count)
    assert edges[-1] == TOTAL and min(counts) > 0
    return edges


C_SOURCE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>

enum { N = 512, PADDED = 666, HEAD = 41, LOW_BYTES = 384,
       STATE_AT = HEAD + LOW_BYTES, STREAM = STATE_AT + 4,
       MAX_ITEM = STREAM + 2 * N, LOWER = 1 << 23, TOTAL = 1 << 15 };
static const uint16_t edge[65] = { TABLE_VALUES };
_Static_assert(sizeof(edge) == 130, "frequency table size");

static unsigned bit_at(const uint8_t *body, unsigned index) {
    return (body[index >> 3] >> (7 - (index & 7))) & 1u;
}

/* Parse the complete padded item. Reject negative zero and nonzero padding. */
static int read_folded(const uint8_t *in, uint16_t folded[N], int *trim) {
    const uint8_t *body = in + HEAD;
    const unsigned limit = (PADDED - HEAD) * 8u;
    unsigned pos = 0;
    for (int i = 0; i < N; ++i) {
        if (pos + 8 > limit) return 0;
        unsigned negative = bit_at(body, pos++), mag = 0;
        for (int j = 0; j < 7; ++j) mag = (mag << 1) | bit_at(body, pos++);
        for (;;) {
            if (pos == limit) return 0;
            if (bit_at(body, pos++)) break;
            mag += 128;
            if (mag > 2047) return 0;
        }
        if (!mag && negative) return 0;
        folded[i] = (uint16_t)(2 * mag - negative);
    }
    *trim = HEAD + (int)((pos + 7) / 8);
    while (pos < limit) if (bit_at(body, pos++)) return 0;
    return 1;
}

int encode(const uint8_t *in, size_t len, uint8_t *out, int *trim) {
    if (len != PADDED || in[0] != 0x39) return 0;
    uint16_t folded[N];
    if (!read_folded(in, folded, trim)) return 0;
    out[0] = 0xe1;
    memcpy(out + 1, in + 1, HEAD - 1);
    for (int i = 0; i < N; i += 4) {
        uint32_t word = 0;
        for (int j = 0; j < 4; ++j) word |= (uint32_t)(folded[i+j] & 63u) << (6*j);
        for (int j = 0; j < 3; ++j) out[HEAD + 3*(i/4) + j] = (uint8_t)(word >> (8*j));
    }
    uint32_t state = LOWER;
    size_t cursor = MAX_ITEM;
    for (int i = N-1; i >= 0; --i) {
        unsigned group = folded[i] >> 6;
        uint32_t start = edge[group], freq = edge[group+1] - start;
        while (state >= 65536u * freq) {
            if (cursor == STREAM) return 0;
            out[--cursor] = (uint8_t)state;
            state >>= 8;
        }
        state = ((state / freq) << 15) + state % freq + start;
    }
    for (int j = 0; j < 4; ++j) out[STATE_AT+j] = (uint8_t)(state >> (8*j));
    size_t payload = MAX_ITEM - cursor;
    memmove(out + STREAM, out + cursor, payload);
    return (int)(STREAM + payload);
}

/* Reconstruct each coefficient directly in the caller's padded output. */
int decode(const uint8_t *in, size_t len, uint8_t *out) {
    if (len < STREAM || len > MAX_ITEM || in[0] != 0xe1) return 0;
    uint32_t state = 0;
    for (int j = 0; j < 4; ++j) state |= (uint32_t)in[STATE_AT+j] << (8*j);
    if (state < LOWER || state >= 256u * LOWER) return 0;
    out[0] = 0x39;
    memcpy(out + 1, in + 1, HEAD - 1);
    uint8_t *body = out + HEAD;
    memset(body, 0, PADDED - HEAD);
    unsigned pos = 0;
    size_t cursor = STREAM;
    for (int i = 0; i < N; i += 4) {
        uint32_t word = 0;
        for (int j = 0; j < 3; ++j) word |= (uint32_t)in[HEAD + 3*(i/4) + j] << (8*j);
        for (int j = 0; j < 4; ++j) {
            unsigned slot = state & (TOTAL-1), lo = 0, hi = 64;
            while (hi-lo > 1) {
                unsigned middle = (lo+hi)/2;
                if (edge[middle] <= slot) lo = middle; else hi = middle;
            }
            uint32_t freq = edge[lo+1] - edge[lo];
            state = freq * (state >> 15) + slot - edge[lo];
            while (state < LOWER) {
                if (cursor == len) return 0;
                state = (state << 8) | in[cursor++];
            }
            unsigned u = (lo << 6) | ((word >> (6*j)) & 63u);
            unsigned mag = (u+1)/2, negative = u & 1u;
            unsigned zeros = mag >> 7;
            if (mag > 2047 || pos + 9 + zeros > (PADDED-HEAD)*8u) return 0;
            unsigned first = (negative << 7) | (mag & 127u);
            for (int k = 7; k >= 0; --k, ++pos)
                body[pos >> 3] |= (uint8_t)(((first >> k) & 1u) << (7-(pos & 7)));
            pos += zeros;
            body[pos >> 3] |= (uint8_t)(1u << (7-(pos & 7)));
            ++pos;
        }
    }
    return state == LOWER && cursor == len;
}
'''


class Codec:
    def __init__(self, library):
        self.lib = ct.CDLL(str(library))
        args = [ct.c_char_p, ct.c_size_t, ct.c_void_p]
        self.lib.decode.argtypes = args
        self.lib.encode.argtypes = [*args, ct.POINTER(ct.c_int)]
        self.lib.decode.restype = self.lib.encode.restype = ct.c_int

    def encode(self, signature):
        item = ct.create_string_buffer(MAX_ITEM)
        trimmed = ct.c_int()
        size = self.lib.encode(signature, len(signature), item, ct.byref(trimmed))
        if not size:
            raise ValueError('invalid padded signature encoding')
        return item.raw[:size], signature[:trimmed.value]

    def decode(self, item):
        padded = ct.create_string_buffer(PADDED)
        if not self.lib.decode(item, len(item), padded):
            raise ValueError('invalid small-table item')
        return padded.raw


def reference_items(values, edges):
    # Independent bitstring and arbitrary-precision implementation for fixtures.
    bits = ''.join(f'{int(v < 0):01b}{abs(v) % 128:07b}' + '0' * (abs(v) // 128) + '1' for v in values)
    bits += '0' * (-len(bits) % 8)
    nonce = bytes(range(40))
    trimmed = b'\x39' + nonce + int(bits, 2).to_bytes(len(bits) // 8, 'big')
    assert len(trimmed) <= PADDED
    folded = [2 * abs(v) - int(v < 0) for v in values]
    lows = sum((v % 64) << (6 * i) for i, v in enumerate(folded)).to_bytes(384, 'little')
    state, emitted = LOWER, bytearray()
    for v in reversed(folded):
        g = v // 64
        start, end = edges[g:g+2]
        freq = end - start
        while state >= ((LOWER // TOTAL) * 256) * freq:
            emitted.append(state % 256)
            state //= 256
        quotient, remainder = divmod(state, freq)
        state = quotient * TOTAL + start + remainder
    item = bytes([TAG]) + nonce + lows + state.to_bytes(4, 'little') + emitted[::-1]
    return trimmed.ljust(PADDED, b'\x00'), trimmed, item


def check_vectors(codec, edges):
    for group in range(64):
        values = [0] * N
        magnitude = min(2047, 32 * group + 31)
        values[0:4] = [magnitude, -magnitude, 32 * group, -(32 * group)]
        values[-1] = -2047
        padded, trimmed, expected = reference_items(values, edges)
        assert codec.encode(padded) == (expected, trimmed)
        assert codec.decode(expected) == padded
    for bad in (expected[:-1], expected + b'\x00', b'\x00' + expected[1:], expected[:425] + bytes(4) + expected[429:]):
        try:
            codec.decode(bad)
        except ValueError:
            continue
        raise AssertionError('accepted a malformed item')


def item_size(item):
    assert 253 <= len(item) <= 65535
    return 3 + len(item)


def run(codec, edges, source, cpu):
    check_vectors(codec, edges)
    corpus = []
    digest = hashlib.sha256()
    for wallet in range(16):
        with oqs.Signature('Falcon-padded-512') as signer:
            key = signer.generate_keypair()
            for index in range(64):
                message = hashlib.sha256(f'Sitoshi/FalconSmallTable/{wallet}/{index}'.encode()).digest()
                padded = signer.sign(message)
                small, trimmed = codec.encode(padded)
                assert codec.decode(small) == trimmed.ljust(PADDED, b'\x00') == padded
                digest.update(key + message + padded)
                corpus.append((key, message, padded, trimmed, small))
    # Round-robin order gives the 16-item prefix one signature from each wallet.
    corpus = [corpus[wallet * 64 + i] for i in range(64) for wallet in range(16)]
    modes = ['padded', 'trimmed', 'small_table']
    samples = {mode: [] for mode in modes}
    with oqs.Signature('Falcon-padded-512') as verifier:
        key, message, _, _, small = corpus[0]
        changed_nonce = small[:1] + bytes([small[1] ^ 1]) + small[2:]
        assert not verifier.verify(message, codec.decode(changed_nonce), key)
        assert not verifier.verify(message, codec.decode(small), corpus[1][0])
        for shift in range(3):
            for mode in modes[shift:] + modes[:shift]:
                start = time.thread_time_ns()
                for key, message, padded, trimmed, small in corpus:
                    signature = padded
                    if mode == 'trimmed':
                        signature = trimmed.ljust(PADDED, b'\x00')
                    elif mode == 'small_table':
                        signature = codec.decode(small)
                    if not verifier.verify(message, signature, key):
                        raise AssertionError(mode)
                samples[mode].append(time.thread_time_ns() - start)
    totals = {str(n): {mode: sum(item_size(row[j]) for row in corpus[:n]) for j, mode in enumerate(modes, 2)} for n in (16, 64, 256, 1024)}
    delta = [len(row[3]) - len(row[4]) for row in corpus]
    return {
        'status': 'PASS', 'profile': 'Falcon-padded-512', 'keys': 16, 'signatures': len(corpus),
        'liboqs': oqs.oqs_version(), 'machine': platform.machine(), 'cpu_affinity': cpu,
        'corpus_sha256_generation_order': digest.hexdigest(), 'c_sha256': hashlib.sha256(source.encode()).hexdigest(),
        'table_bytes': 2 * len(edges), 'reference_groups_checked': 64,
        'table_sha256_le_u16': hashlib.sha256(b''.join(x.to_bytes(2, 'little') for x in edges)).hexdigest(),
        'framed_item_bytes': totals,
        'small_table_shorter_equal_longer_vs_trimmed': [sum(d > 0 for d in delta), delta.count(0), sum(d < 0 for d in delta)],
        'paired_bytes_saved_over_trimming_min_median_max': [min(delta), statistics.median(delta), max(delta)],
        'whole_corpus_thread_cpu_ns': samples,
        'median_cpu_ns_per_verified_signature': {m: statistics.median(s) / len(corpus) for m, s in samples.items()},
        'scope': 'Fresh random signatures. Warm one-core host CPU includes Python, ctypes, reconstruction and liboqs verification. Table size excludes buffers and call frames. Physical signer RAM, leakage, and FN-DSA conformance remain open.'
    }


def main():
    if not __debug__:
        raise RuntimeError('run with Python assertions enabled')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    edges = cumulative_table()
    source = C_SOURCE.replace('TABLE_VALUES', ', '.join(map(str, edges)))
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp)
        (path / 'codec.c').write_text(source, encoding='ascii')
        subprocess.run(['cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC', 'codec.c', '-o', 'codec.so'], cwd=path, check=True)
        result = run(Codec(path / 'codec.so'), edges, source, cpu)
        result['compiler'] = subprocess.check_output(['cc', '--version'], text=True).splitlines()[0]
        print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
