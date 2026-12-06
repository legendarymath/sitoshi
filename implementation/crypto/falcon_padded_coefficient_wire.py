"""Measure reversible transport of stock Falcon-padded-512 signatures.

All three records carry the same 41-byte header and nonce. The trimmed form
ends at the last byte containing a coefficient code bit. The candidate carries
256 low-nibble bytes, 64 sign bytes, a little-endian four-byte rANS state and
its refill stream. Coefficient i occupies the low nibble first and bit i%8
of its sign byte. The fixed model is specified by make_cdf(). The C receiver
needs only its 129 cumulative counts. Timing includes the Python bindings.
"""
import ctypes as ct
import hashlib
import itertools
import json
from math import comb
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile
import time

import oqs

ALG = 'Falcon-padded-512'
N = 512
STOCK = 666
HEADER = 41
SCALE = 14
TOTAL = 1 << SCALE
L = 1 << 23
FIXED = HEADER + 256 + 64 + 4


def make_cdf():
    # Positive half of a symmetric binomial model. All frequencies are at
    # least one. Largest remainders round the model to exactly 2^14 slots.
    weights = [comb(375, 188 + k) for k in range(128)]
    denominator = sum(weights)
    parts = [divmod((TOTAL - len(weights)) * w, denominator) for w in weights]
    freq = [1 + q for q, _ in parts]
    order = sorted(range(128), key=lambda k: (-parts[k][1], k))
    for k in order[:TOTAL - sum(freq)]:
        freq[k] += 1
    result = [0, *itertools.accumulate(freq)]
    assert len(result) == 129 and result[-1] == TOTAL
    return result


CDF = make_cdf()


def read_stock(sig):
    if len(sig) != STOCK or sig[0] != 0x39:
        raise ValueError('stock header or length')
    word = int.from_bytes(sig[HEADER:], 'big')
    remaining = 8 * (STOCK - HEADER)

    def take(n):
        nonlocal remaining
        if remaining < n:
            raise ValueError('short coefficient')
        remaining -= n
        return (word >> remaining) & ((1 << n) - 1)

    coefficients = []
    for _ in range(N):
        first = take(8)
        magnitude = first & 127
        while take(1) == 0:
            magnitude += 128
            if magnitude > 2047:
                raise ValueError('coefficient range')
        if magnitude == 0 and first & 128:
            raise ValueError('negative zero')
        coefficients.append(-magnitude if first & 128 else magnitude)
    if word & ((1 << remaining) - 1):
        raise ValueError('nonzero padding')
    return coefficients, sig[:STOCK - remaining // 8]


def pack(header, coefficients):
    lows = bytearray(256)
    signs = bytearray(64)
    highs = []
    for i, value in enumerate(coefficients):
        mag = abs(value)
        assert mag <= 2047
        lows[i // 2] |= (mag & 15) << (4 * (i % 2))
        signs[i // 8] |= int(value < 0) << (i % 8)
        highs.append(mag >> 4)
    assert len(highs) == N
    state = L
    refill = bytearray()
    for symbol in reversed(highs):
        start = CDF[symbol]
        freq = CDF[symbol + 1] - start
        threshold = ((L >> SCALE) << 8) * freq
        while state >= threshold:
            refill.append(state & 255)
            state >>= 8
        quotient, remainder = divmod(state, freq)
        state = (quotient << SCALE) + remainder + start
    return bytes(header) + lows + signs + state.to_bytes(4, 'little') + refill[::-1]


DECODER = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>

/* out is a caller-owned 666-byte destination, discarded on failure. */
int unpack(const uint8_t *in, size_t len, const uint16_t *cdf, uint8_t *out) {
    const uint32_t lower = 1u << 23;
    if (len < 365 || len > 365 + 2 * 512 || in[0] != 0x39) return 0;
    size_t cursor = 365, used = 41;
    uint32_t state = (uint32_t)in[361] | ((uint32_t)in[362] << 8)
                   | ((uint32_t)in[363] << 16) | ((uint32_t)in[364] << 24);
    if (state < lower || state >= (lower << 8)) return 0;
    memcpy(out, in, 41);
    uint32_t bits = 0;
    unsigned count = 0;
    for (unsigned i = 0; i < 512; ++i) {
        unsigned slot = state & 16383u;
        unsigned lo = 0, hi = 128;
        while (hi - lo > 1) {
            unsigned mid = (lo + hi) / 2;
            if (cdf[mid] <= slot) lo = mid; else hi = mid;
        }
        uint32_t freq = (uint32_t)cdf[lo + 1] - cdf[lo];
        state = freq * (state >> 14) + slot - cdf[lo];
        while (state < lower) {
            if (cursor == len) return 0;
            state = (state << 8) | in[cursor++];
        }
        unsigned nibble = (in[41 + i / 2] >> (4 * (i % 2))) & 15u;
        unsigned sign = (in[297 + i / 8] >> (i % 8)) & 1u;
        unsigned mag = 16 * lo + nibble;
        if (mag == 0 && sign) return 0;
        unsigned unary = (mag >> 7) + 1;
        /* count < 8, unary <= 16, so the joined value has at most 31 bits. */
        bits = (bits << (8 + unary)) | (((sign << 7) | (mag & 127u)) << unary) | 1u;
        count += 8 + unary;
        while (count >= 8) {
            if (used == 666) return 0;
            count -= 8;
            out[used++] = (uint8_t)(bits >> count);
        }
        bits &= (1u << count) - 1u;
    }
    if (state != lower || cursor != len) return 0;
    if (count) {
        if (used == 666) return 0;
        out[used++] = (uint8_t)(bits << (8 - count));
    }
    memset(out + used, 0, 666 - used);
    return 1;
}
'''


def timed_panel(rows, verifier, decode, form):
    start = time.thread_time_ns()
    for pk, digest, stock, trimmed, coded in rows:
        if form == 'stock':
            recovered = stock
        elif form == 'trimmed':
            recovered = trimmed.ljust(STOCK, b'\0')
        else:
            recovered = decode(coded)
        if recovered is None or not verifier.verify(digest, recovered, pk):
            raise RuntimeError('verification failed in timing panel')
    return time.thread_time_ns() - start


def run(native, compiler):
    table = (ct.c_uint16 * len(CDF))(*CDF)
    assert ct.sizeof(table) == 258
    native.unpack.argtypes = [ct.c_char_p, ct.c_size_t, ct.POINTER(ct.c_uint16), ct.POINTER(ct.c_uint8)]
    native.unpack.restype = ct.c_int
    output = (ct.c_uint8 * STOCK)()

    def decode(wire):
        if native.unpack(wire, len(wire), table, output) == 0:
            return None
        return bytes(output)

    # Deterministic decoder boundary fixtures, separate from signed payments.
    hdr = b'\x39' + bytes(range(40))
    edge = [0, 1, -1, 15, -16, 127, -128, 2047, -2047] + [0] * 503
    edge_wire = pack(hdr, edge)
    assert read_stock(decode(edge_wire))[0] == edge
    assert decode(pack(hdr, [2047] * N)) is None
    bad_sign = bytearray(edge_wire)
    bad_sign[297] |= 1
    assert decode(bytes(bad_sign)) is None
    assert decode(edge_wire[:361] + bytes(4) + edge_wire[365:]) is None
    assert decode(edge_wire[:361] + b'\xff' * 4 + edge_wire[365:]) is None

    rows = []
    sizes = []
    with oqs.Signature(ALG) as verifier:
        for key_index in range(8):
            with oqs.Signature(ALG) as signer:
                pk = signer.generate_keypair()
                for payment_index in range(16):
                    digest = hashlib.sha256(b'Sitoshi/Falcon/wire/v1' + bytes([key_index, payment_index])).digest()
                    stock = signer.sign(digest)
                    coef, trimmed = read_stock(stock)
                    coded = pack(stock[:HEADER], coef)
                    recovered = decode(coded)
                    assert recovered == stock == trimmed.ljust(STOCK, b'\0')
                    assert verifier.verify(digest, recovered, pk)
                    changed = bytes([digest[0] ^ 1]) + digest[1:]
                    assert not verifier.verify(changed, recovered, pk)
                    assert decode(coded[:-1]) is None and decode(coded + b'\0') is None
                    rows.append((pk, digest, stock, trimmed, coded))
                    sizes.append([len(stock), len(trimmed), len(coded)])
        forms = ('stock', 'trimmed', 'coded')
        trials = []
        orders = list(itertools.permutations(forms))
        for order in orders + orders[::-1]:
            trials.append({'order': order, 'panel_thread_ns': {form: timed_panel(rows, verifier, decode, form) for form in order}})

    def compact_size(n):
        return 1 if n < 253 else 3 if n <= 65535 else 5

    item_totals = {form: sum(row[j] + compact_size(row[j]) for row in sizes) for j, form in enumerate(forms)}
    result = {
        'status': 'PASS', 'algorithm': ALG, 'keys': 8, 'payment_digests': len(rows),
        'liboqs': oqs.oqs_version(), 'machine': platform.machine(), 'compiler': compiler,
        'affinity': sorted(os.sched_getaffinity(0)), 'cdf_bytes': ct.sizeof(table),
        'boundary_fixture_wire_sha256': hashlib.sha256(edge_wire).hexdigest(),
        'bytes_per_payment_in_stock_trimmed_coded_order': sizes,
        'total_bytes_including_item_length': item_totals,
        'padding_bytes_saved': item_totals['stock'] - item_totals['trimmed'],
        'additional_bytes_saved_by_recoding': item_totals['trimmed'] - item_totals['coded'],
        'coded_smaller_than_trimmed_count': sum(c < t for _, t, c in sizes),
        'timing_panels': trials,
        'median_verify_path_us_per_payment': {f: statistics.median(t['panel_thread_ns'][f] for t in trials) / (1000 * len(rows)) for f in forms},
        'median_paired_coded_over_trimmed_cpu': statistics.median(t['panel_thread_ns']['coded'] / t['panel_thread_ns']['trimmed'] for t in trials),
        'scope': 'Disposable public-signature corpus. Timings include Python dispatch and stock liboqs verification on one pinned host core. Trimmed timing assumes a valid trimmed input. Byte totals include one CompactSize length per record. Consensus pricing, worst-case block work, signer leakage, device RAM and FN-DSA conformance remain open.'
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory(prefix='sitoshi-falcon-wire-') as tmp:
        src = Path(tmp, 'decode.c')
        lib = Path(tmp, 'decode.so')
        src.write_text(DECODER, encoding='ascii')
        subprocess.run(['cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-fPIC', '-shared', str(src), '-o', str(lib)], check=True)
        compiler = subprocess.check_output(['cc', '--version'], text=True).splitlines()[0]
        run(ct.CDLL(str(lib)), compiler)
