"""Measure an optional Falcon public-key transport encoding on a single RunPod CPU.

Both endpoints select this format before transmission. The existing 0x09 key
header is retained. The 16 tiles follow stock coefficient order. Within a tile
coefficient i has weight 12289**i. Concatenate the 435-bit integers low bit
first, with no inter-tile padding. Authentication and signature verification
consume the restored stock key. A failed decode leaves the destination intact.
"""
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import tempfile
import time

import oqs

Q = 12289
COUNT = 512
RAW = 897
PACKED = 871
TILES = 16
WIDTH = 435
HEADER = b'\x09'
ALG = 'Falcon-padded-512'

NATIVE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>

/* Treat the input as public data. Publish output only after all tiles pass. */
int restore(const uint8_t *src, size_t len, uint8_t *dst) {
    if (len != 871 || src[0] != 9) return 0;
    uint8_t raw[897];
    raw[0] = 9;
    size_t read_pos = 1, write_pos = 1;
    uint32_t in = 0, out = 0;
    unsigned in_bits = 0, out_bits = 0;
    for (unsigned tile = 0; tile < 16; ++tile) {
        uint32_t words[28];
        for (unsigned j = 0; j < 28; ++j) {
            unsigned width = j == 27 ? 3 : 16;
            while (in_bits < width) {
                if (read_pos >= len) return 0;
                in |= (uint32_t)src[read_pos++] << in_bits;
                in_bits += 8;
            }
            words[j] = in & ((UINT32_C(1) << width) - 1);
            in >>= width;
            in_bits -= width;
        }
        for (unsigned digit = 0; digit < 32; ++digit) {
            uint32_t rem = 0;
            for (unsigned j = 28; j != 0; --j) {
                /* rem <= 12288, so (rem << 16) + 65535 fits uint32_t. */
                uint32_t value = (rem << 16) | words[j-1];
                words[j-1] = value / UINT32_C(12289);
                rem = value % UINT32_C(12289);
            }
            out = (out << 14) | rem;
            out_bits += 14;
            while (out_bits >= 8) {
                out_bits -= 8;
                raw[write_pos++] = (uint8_t)(out >> out_bits);
            }
            out &= (UINT32_C(1) << out_bits) - 1;
        }
        /* Values at or above q^32 have no canonical 32-coefficient expansion. */
        for (unsigned j = 0; j < 28; ++j) if (words[j]) return 0;
    }
    if (read_pos != len || write_pos != sizeof(raw) || in_bits || out_bits) return 0;
    memcpy(dst, raw, sizeof(raw));
    return 1;
}

int panel(unsigned compact, const uint8_t *src, uint8_t *dst, size_t keys) {
    for (size_t i = 0; i < keys; ++i) {
        if (compact) {
            if (!restore(src + 871*i, 871, dst + 897*i)) return 0;
        } else {
            memcpy(dst + 897*i, src + 897*i, 897);
        }
    }
    return 1;
}
'''


def coefficients(raw):
    if len(raw) != RAW or raw[:1] != HEADER:
        raise ValueError('stock key length or header')
    word = int.from_bytes(raw[1:], 'big')
    values = [(word >> (14 * (COUNT - 1 - i))) & 16383 for i in range(COUNT)]
    if max(values) >= Q:
        raise ValueError('stock coefficient outside field')
    return values


def stock_bytes(values):
    word = 0
    for value in values:
        word = (word << 14) | value
    return HEADER + word.to_bytes(RAW - 1, 'big')


def pack(raw):
    values = coefficients(raw)
    stream = 0
    for tile in range(TILES):
        value = 0
        for coefficient in reversed(values[32*tile:32*(tile+1)]):
            value = value * Q + coefficient
        stream |= value << (tile * WIDTH)
    return HEADER + stream.to_bytes(PACKED - 1, 'little')


def check_one(native, data, expected):
    guard = b'\xa5' * RAW
    dst = ct.create_string_buffer(guard, RAW)
    ok = native.restore(data, len(data), dst)
    assert bool(ok) == (expected is not None)
    assert dst.raw == (guard if expected is None else expected)
    return dst.raw


def check_format(native):
    assert (Q**32 - 1).bit_length() == WIDTH
    assert WIDTH * TILES == 8 * (PACKED - 1)
    # Minimum whole-byte fixed length for the full syntactic coefficient domain.
    # Reachability of every vector by Falcon key generation is not assumed.
    assert 256**869 < Q**COUNT <= 256**870
    zero = bytes(RAW - 1)
    vectors = [[0]*COUNT, [Q-1]*COUNT, [0, Q-1]*(COUNT//2)]
    vectors += [[(start+i) % Q for i in range(COUNT)] for start in range(0, Q, COUNT)]
    for values in vectors:
        raw = stock_bytes(values)
        check_one(native, pack(raw), raw)
    # Basis vectors pin coefficient, bit and tile order independently of round trips.
    for i in range(COUNT):
        values = [0]*COUNT
        values[i] = 1
        raw = stock_bytes(values)
        expected = (Q**(i % 32)) << (WIDTH * (i // 32))
        canonical = HEADER + expected.to_bytes(PACKED-1, 'little')
        assert pack(raw) == canonical
        check_one(native, canonical, raw)
    for tile in range(TILES):
        for illegal in (Q**32, (1 << WIDTH)-1):
            body = (illegal << (tile*WIDTH)).to_bytes(PACKED-1, 'little')
            check_one(native, HEADER + body, None)
    encoded_zero = pack(HEADER + zero)
    for bad in (b'', encoded_zero[:-1], encoded_zero+b'\x00', b'\x0a'+encoded_zero[1:]):
        check_one(native, bad, None)
    for illegal in (Q, 16383):
        try:
            pack(stock_bytes([0]*(COUNT-1) + [illegal]))
        except ValueError:
            continue
        raise AssertionError('noncanonical stock key accepted')


def measure(native):
    raw_keys, enc_keys = [], []
    with oqs.Signature(ALG) as verifier:
        for i in range(32):
            message = hashlib.sha256(b'Sitoshi Falcon public key relay fixture' + bytes([i])).digest()
            with oqs.Signature(ALG) as signer:
                raw = signer.generate_keypair()
                sig = signer.sign(message)
            encoded = pack(raw)
            restored = check_one(native, encoded, raw)
            assert len(sig) == 666 and verifier.verify(message, sig, restored)
            assert not verifier.verify(bytes([message[0] ^ 1])+message[1:], sig, restored)
            raw_keys.append(raw)
            enc_keys.append(encoded)
    assert len(set(raw_keys)) == 32
    inputs = (b''.join(raw_keys), b''.join(enc_keys))
    dst = ct.create_string_buffer(len(inputs[0]))
    trials = []
    for r in range(33):
        elapsed = [0, 0]
        for mode in ((0, 1) if r % 2 else (1, 0)):
            start = time.thread_time_ns()
            ok = native.panel(mode, inputs[mode], dst, len(raw_keys))
            elapsed[mode] = time.thread_time_ns() - start
            assert ok and dst.raw == inputs[0]
        if r:
            trials.append({'copy_ns': elapsed[0], 'restore_ns': elapsed[1], 'copy_first': bool(r % 2)})
    extra = statistics.median((x['restore_ns']-x['copy_ns'])/len(raw_keys) for x in trials)
    return {'stock_verified_keys': len(raw_keys), 'changed_messages_rejected': len(raw_keys),
            'stock_key_bytes': len(raw_keys[0]), 'relay_key_bytes': len(enc_keys[0]),
            'stock_signature_bytes': len(sig), 'saved_bytes_per_disclosure': RAW-PACKED,
            'median_restore_ns_per_key': statistics.median(x['restore_ns'] for x in trials)/len(raw_keys),
            'median_paired_extra_ns_per_key': extra,
            'modeled_break_even_bytes_per_s': (RAW-PACKED)*1e9/extra if extra > 0 else None,
            'raw_thread_cpu_ns_per_32_keys': trials}


def main():
    if not __debug__:
        raise RuntimeError('self-test requires enabled assertions')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    cc = shutil.which('cc') or shutil.which('gcc')
    if not cc:
        raise RuntimeError('a C11 compiler is required')
    with tempfile.TemporaryDirectory(prefix='falcon-key-radix32-') as work:
        src = Path(work)/'restore.c'
        so = Path(work)/'restore.so'
        src.write_text(NATIVE, encoding='ascii')
        flags = ['-O2', '-std=c11', '-Wall', '-Wextra', '-Werror', '-fPIC', '-shared']
        subprocess.run([cc, *flags, str(src), '-o', str(so)], check=True)
        native = ct.CDLL(str(so))
        native.restore.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_void_p]
        native.restore.restype = ct.c_int
        native.panel.argtypes = [ct.c_uint, ct.c_char_p, ct.c_void_p, ct.c_size_t]
        native.panel.restype = ct.c_int
        check_format(native)
        result = measure(native)
    result.update(status='PASS', algorithm=ALG, liboqs=oqs.oqs_version(), cpu=cpu,
                  architecture=platform.machine(), compiler=subprocess.check_output([cc, '--version'], text=True).splitlines()[0],
                  compiler_flags=flags, basis_vectors=COUNT, noncanonical_tile_controls=2*TILES,
                  scope='Warm public-key receive buffers on one server core. Break-even assumes serial transfer plus receive processing, pre-encoded keys, identical framing and a stock receive copy. Signature checks run outside timing. Device I/O, energy, target RAM and signing leakage require separate measurements.')
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
