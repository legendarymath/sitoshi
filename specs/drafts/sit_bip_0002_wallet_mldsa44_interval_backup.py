"""Executable wallet-format draft for imported ML-DSA-44 keys.

The record is 0x41 || rho[32] || K[32] || coefficients[595] || HMAC-SHA256[32].
The MAC covers DOMAIN || enrolled_pk[1312] || all preceding record bytes. The
wallet supplies a secret MAC key independent of the record and an authenticated
enrollment public key. Store this secret-bearing record inside encrypted backup
storage. The size comparison excludes that outer storage and its key material.

Coefficient order is expanded-secret-key order, s1 then s2. Digit d represents
coefficient 2-d. Start with inclusive interval [0, 2^28-1]. Digit d selects
[lo+floor(width*d/5), lo+floor(width*(d+1)/5)-1]. Apply the rescaling and
termination rules in CODEC. Emit most-significant bit first and pad on the
right with zeros to exactly 595 bytes. Readers authenticate before decoding,
require canonical re-encoding, rebuild the expanded key and check enrollment.
The 32-bit claim covers the coefficient codec. Key expansion and the proof of
the size bound below use a separate Python reference implementation.
"""
import ctypes
import hashlib
import hmac
import json
import os
from pathlib import Path
import statistics
import subprocess
import tempfile
import time

import oqs

N = 2048
FIELD = 595
Q = 8380417
DOMAIN = b'Sitoshi/research/wallet/ML-DSA-44/interval-A\x00'
CODEC = r'''
#include <stdint.h>
#include <string.h>
#define N 2048u
#define BYTES 595u
#define QUARTER (UINT32_C(1) << 26)
#define HALF (2u * QUARTER)
#define FULL (4u * QUARTER)

static uint32_t zone(uint32_t lo, uint32_t hi) {
    if (hi < HALF) return 0;
    if (lo >= HALF) return HALF;
    if (lo >= QUARTER && hi < 3u * QUARTER) return QUARTER;
    return FULL;
}

static void put(uint8_t *out, uint32_t *pos, uint32_t bit) {
    if (*pos < 8u * BYTES && bit)
        out[*pos >> 3] |= (uint8_t)(128u >> (*pos & 7u));
    ++*pos;
}

static void emit(uint8_t *out, uint32_t *pos, uint32_t bit, uint32_t *pending) {
    put(out, pos, bit);
    while (*pending) {
        put(out, pos, bit ^ 1u);
        --*pending;
    }
}

static uint32_t get(const uint8_t *in, uint32_t *pos) {
    uint32_t p = (*pos)++;
    if (p >= 8u * BYTES) return 0;
    return (in[p >> 3] >> (7u - (p & 7u))) & 1u;
}

static void narrow(uint32_t *lo, uint32_t *hi, uint32_t digit) {
    uint32_t width = *hi - *lo + 1u;
    *hi = *lo + width * (digit + 1u) / 5u - 1u;
    *lo += width * digit / 5u;
}

/* Internal fixed-span functions. Callers supply exactly N and BYTES bytes. */
int encode(const uint8_t *digits, uint8_t *out) {
    uint32_t lo = 0, hi = FULL - 1u, pos = 0, pending = 0;
    memset(out, 0, BYTES);
    for (uint32_t i = 0; i < N; ++i) {
        if (digits[i] > 4u) return -1;
        narrow(&lo, &hi, digits[i]);
        for (;;) {
            uint32_t base = zone(lo, hi);
            if (base == FULL) break;
            if (base == QUARTER) ++pending;
            else emit(out, &pos, base == HALF, &pending);
            lo = (lo - base) * 2u;
            hi = (hi - base) * 2u + 1u;
        }
    }
    ++pending;
    emit(out, &pos, lo >= QUARTER, &pending);
    return pos <= 8u * BYTES ? (int)pos : -1;
}

int decode(const uint8_t *in, uint8_t *digits) {
    uint32_t lo = 0, hi = FULL - 1u, pos = 0, value = 0;
    for (uint32_t i = 0; i < 28u; ++i) value = 2u * value + get(in, &pos);
    for (uint32_t i = 0; i < N; ++i) {
        uint32_t width = hi - lo + 1u;
        if (value < lo || value > hi) return -1;
        uint32_t digit = ((value - lo + 1u) * 5u - 1u) / width;
        digits[i] = (uint8_t)digit;
        narrow(&lo, &hi, digit);
        for (;;) {
            uint32_t base = zone(lo, hi);
            if (base == FULL) break;
            value = (value - base) * 2u + get(in, &pos);
            lo = (lo - base) * 2u;
            hi = (hi - base) * 2u + 1u;
        }
    }
    uint8_t canonical[BYTES];
    if (encode(digits, canonical) < 0) return -1;
    return memcmp(in, canonical, BYTES) == 0 ? 0 : -1;
}
'''


def size_bound():
    # At a rescaling stop the interval straddles HALF and extends outside the
    # middle half. Hence width W >= quarter. Narrowing retains at least
    # floor(W/5) >= W*(quarter-4)/(5*quarter). Every rescaling doubles width.
    # Initial width is FULL and final width <= FULL. Therefore 2^shifts is
    # at most (5*quarter/(quarter-4))^N. Termination emits shifts+2 bits,
    # counting deferred middle-half bits when they are flushed.
    quarter = 1 << 26
    ratio_floor = (5 * quarter) ** N // (quarter - 4) ** N
    max_bits = ratio_floor.bit_length() - 1 + 2
    assert max_bits < 8 * FIELD  # Last bit is always padding.
    assert 256 ** (FIELD - 1) < 5 ** N <= 256 ** FIELD
    assert 5 * (4 * quarter) < 2 ** 32
    return max_bits


class Codec:
    def __init__(self, folder):
        src = folder / 'interval.c'
        lib = folder / 'interval.so'
        src.write_text(CODEC)
        subprocess.run(['cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-fPIC', '-shared', str(src), '-o', str(lib)], check=True)
        self.lib = ctypes.CDLL(str(lib))
        for fn in (self.lib.encode, self.lib.decode):
            fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
            fn.restype = ctypes.c_int

    def encode(self, digits):
        if len(digits) != N:
            raise ValueError('digit count')
        out = ctypes.create_string_buffer(FIELD)
        bits = self.lib.encode(digits, out)
        if bits < 0:
            raise ValueError('digit or output bound')
        return out.raw, bits

    def decode(self, field):
        if len(field) != FIELD:
            raise ValueError('field length')
        out = ctypes.create_string_buffer(N)
        if self.lib.decode(field, out) != 0:
            raise ValueError('noncanonical field')
        return out.raw


def unpack_digits(raw):
    assert len(raw) == 768
    digits = bytearray()
    for start in range(0, len(raw), 3):
        word = int.from_bytes(raw[start:start + 3], 'little')
        digits.extend((word >> shift) & 7 for shift in range(0, 24, 3))
    if max(digits) > 4:
        raise ValueError('expanded eta encoding')
    return bytes(digits)


def pack(values, bits):
    word = 0
    for i, value in enumerate(values):
        assert 0 <= value < (1 << bits)
        word |= value << (bits * i)
    return word.to_bytes((len(values) * bits + 7) // 8, 'little')


ROOTS = [pow(1753, int(format(i, '08b')[::-1], 2), Q) for i in range(256)]


def transform(poly, inverse=False):
    a = list(poly)
    k = 256 if inverse else 0
    for stage in range(8):
        half = (1 << stage) if inverse else (128 >> stage)
        for start in range(0, 256, 2 * half):
            k += -1 if inverse else 1
            root = -ROOTS[k] if inverse else ROOTS[k]
            for j in range(start, start + half):
                x, y = a[j], a[j + half]
                if inverse:
                    a[j], a[j + half] = (x + y) % Q, ((x - y) * root) % Q
                else:
                    a[j], a[j + half] = (x + root * y) % Q, (x - root * y) % Q
    if inverse:
        scale = pow(256, -1, Q)
        return [(x * scale) % Q for x in a]
    return a


def matrix_poly(rho, row, col):
    xof = hashlib.shake_128(rho + bytes([col, row]))
    length = 840
    while True:
        raw = xof.digest(length)
        values = []
        for i in range(0, length, 3):
            t = int.from_bytes(raw[i:i + 3], 'little') & 0x7fffff
            if t < Q:
                values.append(t)
                if len(values) == 256:
                    return values
        length *= 2


def expand(prefix, digits):
    rho = prefix[:32]
    polys = [[2 - d for d in digits[i:i + 256]] for i in range(0, N, 256)]
    secret_ntt = [transform(p) for p in polys[:4]]
    high, low = [], []
    for row in range(4):
        acc = [0] * 256
        for col, secret in enumerate(secret_ntt):
            a = matrix_poly(rho, row, col)
            acc = [(u + x * y) % Q for u, x, y in zip(acc, a, secret)]
        for x, e in zip(transform(acc, inverse=True), polys[4 + row]):
            t = (x + e) % Q
            upper = (t + 4095) >> 13
            high.append(upper)
            low.append(4096 - (t - (upper << 13)))
    pk = rho + pack(high, 10)
    sk = prefix + hashlib.shake_256(pk).digest(64) + pack(digits, 3) + pack(low, 13)
    return pk, sk


def frame(mac_key, enrolled, body):
    return body + hmac.digest(mac_key, DOMAIN + enrolled + body, 'sha256')


def restore(codec, mac_key, enrolled, record):
    if len(record) != 692 or len(enrolled) != 1312 or len(mac_key) != 32:
        raise ValueError('restore lengths')
    body = record[:-32]
    if not hmac.compare_digest(frame(mac_key, enrolled, body)[-32:], record[-32:]):
        raise ValueError('authentication')
    if body[:1] != b'A':
        raise ValueError('format')
    pk, sk = expand(body[1:65], codec.decode(body[65:]))
    if not hmac.compare_digest(pk, enrolled):
        raise ValueError('enrollment')
    return sk


def reject(call, reason):
    try:
        call()
    except ValueError as exc:
        assert str(exc) == reason, (exc, reason)
        return
    raise AssertionError('accepted invalid input: ' + reason)


def run(codec):
    max_bits = size_bound()
    edge_vectors = [bytes([d]) * N for d in range(5)]
    edge_vectors += [bytes(i % 5 for i in range(N)), bytes([0, 4]) * (N // 2)]
    for digits in edge_vectors:
        field, bits = codec.encode(digits)
        assert bits <= max_bits and codec.decode(field) == digits
    reject(lambda: codec.encode(bytes([5]) + bytes(N - 1)), 'digit or output bound')
    times, lengths = [], []
    for i in range(16):
        with oqs.Signature('ML-DSA-44') as generator:
            pk = generator.generate_keypair()
            sk = generator.export_secret_key()
        assert len(sk) == 2560 and len(pk) == 1312
        digits = unpack_digits(sk[128:896])
        field, bits = codec.encode(digits)
        assert bits <= max_bits
        lengths.append(bits)
        mac_key = os.urandom(32)
        body = b'A' + sk[:64] + field
        record = frame(mac_key, pk, body)
        rebuilt = restore(codec, mac_key, pk, record)
        assert rebuilt == sk
        message = hashlib.sha256(b'Sitoshi interval backup sign check' + os.urandom(32)).digest()
        with oqs.Signature('ML-DSA-44', secret_key=rebuilt) as signer:
            signature = signer.sign(message)
        with oqs.Signature('ML-DSA-44') as verifier:
            assert verifier.verify(message, signature, pk)
        start = time.thread_time_ns()
        for _ in range(32):
            decoded = codec.decode(field)
        times.append((time.thread_time_ns() - start) / 32)
        assert decoded == digits
        if i == 0:
            reject(lambda: restore(codec, mac_key, pk, record[:-1]), 'restore lengths')
            bad_mac = record[:-1] + bytes([record[-1] ^ 1])
            reject(lambda: restore(codec, mac_key, pk, bad_mac), 'authentication')
            bad_padding = body[:-1] + bytes([body[-1] ^ 1])
            reject(lambda: restore(codec, mac_key, pk, frame(mac_key, pk, bad_padding)), 'noncanonical field')
            reject(lambda: restore(codec, mac_key, pk, frame(mac_key, pk, b'B' + body[1:])), 'format')
            wrong_pk = pk[:-1] + bytes([pk[-1] ^ 1])
            reject(lambda: restore(codec, mac_key, wrong_pk, frame(mac_key, wrong_pk, body)), 'enrollment')
    print(json.dumps({'status': 'passed', 'coefficient_field_B': FIELD, 'authenticated_record_B': len(record), 'saved_vs_T2677_independent_u32_B': 712 - len(record), 'all_sequences_bit_upper_bound': max_bits, 'observed_bits': lengths, 'expanded_keys_restored_and_signed': len(lengths), 'median_host_canonical_decode_thread_ns': statistics.median(times), 'scope': 'Sequential wallet backup. Host decode includes ctypes, output allocation and canonical re-encoding. Physical signer RAM, side channels and outer encrypted storage are unmeasured.'}))


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        run(Codec(Path(tmp)))
