"""Measure a self-contained Falcon-padded-512 enrolled-key backup payload.

The native decoder consumes an authenticated plaintext payload and writes the
stock secret key into caller-owned memory. Source and destination must be
separate. Wallet encryption, authentication, metadata and secure erasure of
Python objects are outside this disposable-key experiment.
"""
import ctypes
import json
import os
import platform
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs


ALG = 'Falcon-padded-512'
RAW = 1281
N = 512
TAG = 0xA1
KEYS = 16
REPEATS = 64

# A compact record starts with A1, the two short-polynomial Rice parameters
# in separate nibbles, and the third parameter in one byte. All coefficient
# streams are concatenated MSB first, with zero fill only after the last bit.
C_SOURCE = r'''
#include <stddef.h>
#include <stdint.h>

int restore_falcon(const uint8_t *src, size_t n, uint8_t *dst, size_t capacity)
{
    if (dst == NULL || capacity != 1281) return 0;
    if (src == NULL || n == 0 || n > 1281) goto invalid;
    if (src[0] == 0x59 && n == 1281) {
        /* The raw fallback is the original authenticated native key. */
        for (size_t i = 0; i < n; ++i) dst[i] = src[i];
        return 1;
    }
    if (n < 4 || n >= 1281 || src[0] != 0xa1 ||
        (src[1] >> 4) > 5 || (src[1] & 15) > 5 || src[2] > 7) goto invalid;

    size_t bit = 24, end = n * 8, written = 1;
    unsigned pending = 0, occupied = 0;
    dst[0] = 0x59;
    for (unsigned poly = 0; poly < 3; ++poly) {
        unsigned k = poly == 0 ? src[1] >> 4 : poly == 1 ? src[1] & 15 : src[2];
        unsigned width = poly == 2 ? 8 : 6;
        unsigned limit = (1u << (width - 1)) - 1;
        for (unsigned i = 0; i < 512; ++i) {
            unsigned q = 0;
            while (bit < end && ((src[bit / 8] >> (7 - bit % 8)) & 1u) == 0) {
                ++bit;
                if (++q > ((2 * limit) >> k)) goto invalid;
            }
            if (bit == end) goto invalid;
            ++bit;
            if (end - bit < k) goto invalid;
            unsigned z = q;
            for (unsigned j = 0; j < k; ++j, ++bit)
                z = 2 * z + ((src[bit / 8] >> (7 - bit % 8)) & 1u);
            if (z > 2 * limit) goto invalid;
            int value = (z & 1) ? -(int)((z + 1) / 2) : (int)(z / 2);
            pending = (pending << width) | ((unsigned)value & ((1u << width) - 1));
            occupied += width;
            if (occupied >= 8) {
                occupied -= 8;
                dst[written++] = (uint8_t)(pending >> occupied);
                pending &= (1u << occupied) - 1;
            }
        }
    }
    if (written != 1281 || occupied || end - bit > 7 ||
        (src[n - 1] & ((1u << (end - bit)) - 1))) goto invalid;
    return 1;

invalid:
    for (size_t i = 0; i < capacity; ++i) ((volatile uint8_t *)dst)[i] = 0;
    return 0;
}
'''


def coefficients(field, width):
    assert len(field) * 8 == N * width
    packed = int.from_bytes(field, 'big')
    mask = (1 << width) - 1
    sign = 1 << (width - 1)
    result = []
    for i in reversed(range(N)):
        word = (packed >> (i * width)) & mask
        value = word - 2 * sign if word & sign else word
        if value == -sign:
            raise ValueError('forbidden native coefficient')
        result.append(2 * abs(value) - int(value < 0))
    return result


def encode(raw):
    if len(raw) != RAW or raw[0] != 0x59:
        raise ValueError('unexpected Falcon-padded-512 key framing')
    streams = [coefficients(raw[1:385], 6), coefficients(raw[385:769], 6),
               coefficients(raw[769:], 8)]
    params = []
    body = bytearray()
    acc = count = 0
    for stream, max_k in zip(streams, (5, 5, 7)):
        k = min(range(max_k + 1), key=lambda p: N * (1 + p) + sum(z >> p for z in stream))
        params.append(k)
        for z in stream:
            length = (z >> k) + 1 + k
            acc = (acc << length) | (1 << k) | (z & ((1 << k) - 1))
            count += length
            while count >= 8:
                count -= 8
                body.append(acc >> count)
                acc &= (1 << count) - 1
    if count:
        body.append(acc << (8 - count))
    record = bytes([TAG, (params[0] << 4) | params[1], params[2]]) + body
    return record if len(record) < RAW else raw


def build(directory):
    path = Path(directory)
    (path / 'decoder.c').write_text(C_SOURCE, encoding='ascii')
    flags = ['-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-fPIC', '-fstack-usage']
    if platform.machine().lower() in ('x86_64', 'amd64'):
        flags.append('-mno-red-zone')
    subprocess.run(['gcc', *flags, '-c', 'decoder.c', '-o', 'decoder.o'], cwd=path, check=True)
    subprocess.run(['gcc', '-shared', 'decoder.o', '-o', 'decoder.so'], cwd=path, check=True)
    stack_rows = [line.split('\t') for line in (path / 'decoder.su').read_text().splitlines()]
    (stack_row,) = [row for row in stack_rows if row[0].endswith(':restore_falcon')]
    assert stack_row[2] == 'static', stack_row
    imports = subprocess.check_output(['nm', '-u', 'decoder.o'], cwd=path, text=True)
    symbols = [line.split()[-1] for line in imports.splitlines() if line.strip()]
    allowed = {'memcpy', 'memmove', '__stack_chk_fail', '_GLOBAL_OFFSET_TABLE_'}
    assert set(symbols) <= allowed, symbols
    lib = ctypes.CDLL(str(path / 'decoder.so'))
    restore = lib.restore_falcon
    restore.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.POINTER(ctypes.c_uint8), ctypes.c_size_t]
    restore.restype = ctypes.c_int
    gcc = subprocess.check_output(['gcc', '-dumpfullversion'], text=True).strip()
    return lib, restore, int(stack_row[1]), symbols, gcc, flags


def run():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    rows = []
    with tempfile.TemporaryDirectory() as work:
        lib, restore, frame, symbols, gcc, flags = build(work)
        assert lib is not None
        output = (ctypes.c_uint8 * RAW)()

        def decode(record):
            return restore(record, len(record), output, RAW)

        def reject(record):
            ctypes.memset(output, 0xA5, RAW)
            assert decode(record) == 0 and bytes(output) == bytes(RAW)

        # Independently hand-framed zero stream: 1,536 single-bit codes.
        # It tests framing only and is never used as a signing key.
        fixture = bytes([TAG, 0, 0]) + bytes([255]) * 192
        assert decode(fixture) == 1 and bytes(output) == bytes([0x59]) + bytes(1280)
        assert encode(bytes(output)) == fixture
        # One +1 coefficient followed by zeroes: code 001 then 1,535 ones.
        padded = bytes([TAG, 0, 0, 0x3F]) + bytes([255]) * 191 + bytes([0xC0])
        assert decode(padded) == 1 and bytes(output)[1] == 4
        for bad in (b'', fixture[:-1], fixture + b'\0', bytes([TAG, 0x60, 0]) + fixture[3:],
                    bytes([TAG, 0, 8]) + fixture[3:], bytes([TAG, 0, 0]) + bytes(193),
                    padded[:-1] + bytes([0xC1])):
            reject(bad)

        for case in range(KEYS):
            with oqs.Signature(ALG) as wallet:
                pk = wallet.generate_keypair()
                raw = bytes(wallet.export_secret_key())
            assert len(pk) == 897
            record = encode(raw)
            assert decode(raw) == 1 and bytes(output) == raw
            assert decode(record) == 1 and bytes(output) == raw
            if record[0] == TAG:
                reject(record[:-1])
                reject(record + b'\0')
            samples = []
            for _ in range(5):
                start = time.thread_time_ns()
                for _ in range(REPEATS):
                    assert decode(record) == 1
                samples.append((time.thread_time_ns() - start) / REPEATS)
            restored = bytes(output)
            assert restored == raw
            payment = b'Sitoshi disposable archive payment\x00' + case.to_bytes(4, 'big')
            with oqs.Signature(ALG, secret_key=restored) as signer:
                sig = signer.sign(payment)
            with oqs.Signature(ALG) as verifier:
                assert verifier.verify(payment, sig, pk)
                assert not verifier.verify(payment + b'!', sig, pk)
            rows.append({'case': case, 'payload_bytes': len(record), 'compact': record[0] == TAG,
                         'median_restore_ns': statistics.median(samples)})

    sizes = [r['payload_bytes'] for r in rows]
    print(json.dumps({'status': 'PASS', 'algorithm': ALG, 'liboqs': oqs.oqs_version(),
          'machine': platform.machine(), 'pinned_cpu': cpu, 'gcc': gcc, 'flags': flags,
          'decoder_static_frame_bytes': frame, 'object_undefined_symbols': symbols,
          'caller_output_bytes': RAW, 'keys': KEYS, 'exact_restores': KEYS,
          'valid_signatures': KEYS, 'changed_payments_rejected': KEYS,
          'raw_fallback_keys': sum(not r['compact'] for r in rows),
          'payload_min_median_max': [min(sizes), statistics.median(sizes), max(sizes)],
          'keys_below_1084_bytes': sum(s < 1084 for s in sizes),
          'keys_below_769_bytes': sum(s < 769 for s in sizes),
          'total_payload_bytes_saved_vs_native': KEYS * RAW - sum(sizes),
          'median_per_key_restore_ns': statistics.median(r['median_restore_ns'] for r in rows),
          'rows': rows, 'scope': 'Authenticated plaintext payloads for individually enrolled keys. Every record contains all three secret polynomials. CPU measurements include the Python-to-C call and use a resident input and preallocated output. The GCC figure covers the decoder frame. Input storage, caller stack, wallet authentication and stock signing need separate RAM accounting. The decoder has data-dependent execution. Device timing, physical leakage and FN-DSA conformance remain open.'}))


if __name__ == '__main__':
    run()
