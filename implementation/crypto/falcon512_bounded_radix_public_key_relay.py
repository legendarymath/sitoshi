"""Measure a lossless, explicitly tagged relay encoding of Falcon-512 public keys.

The canonical two-item vector and the relay vector carry the same padded
signature. Both include the item count and both CompactSize lengths. A peer
must negotiate the codec before using the relay vector. Neither Bitcoin
consensus serialization nor the Falcon signing algorithm changes.
"""
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import tempfile
import time

import oqs

Q = 12289
N = 512
RAW = 897
TAG = 1
SUITE = 'Falcon-padded-512'
COUNT = 256

NATIVE = r'''
#include <stdint.h>
#include <stddef.h>
#include <limits.h>

#define N 512u
#define RAW 897u
#define Q 12289u
#define TAG 1u

typedef struct {
    uint32_t radix, product;
    unsigned digits, pairs;
    size_t offset;
} Level;

typedef struct {
    Level level[9];
    uint32_t top_radix;
    unsigned top_digits;
    size_t top_offset, width;
} Plan;

static Plan plan(void) {
    Plan p = {0};
    uint32_t radix = Q;
    size_t pos = 1; /* explicit relay codec tag */
    unsigned pairs = N / 2;
    for (unsigned i = 0; i < 9; ++i, pairs /= 2) {
        Level *s = &p.level[i];
        s->pairs = pairs;
        s->offset = pos;
        s->radix = radix;
        s->product = radix * radix; /* radix <= 65535 */
        radix = s->product;
        while (radix > 65535u) {
            radix = 1u + (radix - 1u) / 256u;
            ++s->digits;
        }
        pos += pairs * s->digits;
    }
    p.top_offset = pos;
    p.top_radix = radix;
    for (uint32_t x = radix - 1u; x; x >>= 8) ++p.top_digits;
    p.width = pos + p.top_digits;
    return p;
}

size_t relay_width(void) { return plan().width; }

static int pack(const Plan *p, const uint8_t *src, uint8_t *dst) {
    if (src[0] != 9u) return 0;
    uint16_t a[N];
    uint32_t acc = 0;
    unsigned bits = 0, count = 0;
    for (unsigned j = 1; j < RAW; ++j) {
        acc = (acc << 8) | src[j];
        bits += 8;
        if (bits >= 14) {
            bits -= 14;
            uint32_t c = acc >> bits;
            if (c >= Q) return 0;
            a[count++] = (uint16_t)c;
            acc &= (1u << bits) - 1u;
        }
    }
    if (count != N || bits) return 0;
    dst[0] = TAG;
    for (unsigned i = 0; i < 9; ++i) {
        const Level *s = &p->level[i];
        size_t pos = s->offset;
        for (unsigned j = 0; j < s->pairs; ++j) {
            uint32_t x = a[2*j] + s->radix * a[2*j+1];
            for (unsigned k = 0; k < s->digits; ++k) {
                dst[pos++] = (uint8_t)x;
                x >>= 8;
            }
            a[j] = (uint16_t)x;
        }
    }
    uint32_t x = a[0];
    for (unsigned k = 0; k < p->top_digits; ++k) {
        dst[p->top_offset + k] = (uint8_t)x;
        x >>= 8;
    }
    return x == 0;
}

static int unpack(const Plan *p, const uint8_t *src, uint8_t *dst) {
    if (src[0] != TAG) return 0;
    uint16_t a[N];
    uint32_t top = 0;
    for (unsigned k = p->top_digits; k > 0; --k)
        top = (top << 8) | src[p->top_offset + k - 1];
    if (top >= p->top_radix) return 0;
    a[0] = (uint16_t)top;
    for (unsigned i = 9; i > 0; --i) {
        const Level *s = &p->level[i-1];
        for (unsigned end = s->pairs; end > 0; --end) {
            unsigned j = end - 1;
            uint32_t x = a[j];
            size_t pos = s->offset + j * s->digits;
            for (unsigned k = s->digits; k > 0; --k) {
                if (x > UINT32_MAX / 256u) return 0;
                x = (x << 8) | src[pos + k - 1];
            }
            /* Ceiling division introduces unused states at each level. */
            if (x >= s->product) return 0;
            a[2*j+1] = (uint16_t)(x / s->radix);
            a[2*j] = (uint16_t)(x % s->radix);
        }
    }
    dst[0] = 9u;
    unsigned pos = 1, bits = 0;
    uint32_t acc = 0;
    for (unsigned j = 0; j < N; ++j) {
        acc = (acc << 14) | a[j];
        bits += 14;
        while (bits >= 8) {
            bits -= 8;
            dst[pos++] = (uint8_t)(acc >> bits);
        }
        acc &= (1u << bits) - 1u;
    }
    return pos == RAW && bits == 0;
}

int convert_many(int inverse, const uint8_t *src, size_t in_bytes,
                 uint8_t *dst, size_t out_bytes) {
    Plan p = plan();
    size_t in_width = inverse ? p.width : RAW;
    size_t out_width = inverse ? RAW : p.width;
    if (!in_bytes || in_bytes % in_width || out_bytes % out_width ||
        in_bytes / in_width != out_bytes / out_width) return 0;
    for (size_t i = 0; i < in_bytes / in_width; ++i) {
        int ok = inverse ? unpack(&p, src, dst) : pack(&p, src, dst);
        if (!ok) return 0;
        src += in_width;
        dst += out_width;
    }
    return 1;
}
'''


def canonical(coeffs):
    value = 0
    for c in coeffs:
        value = (value << 14) | c
    return b'\x09' + value.to_bytes(RAW - 1, 'big')


def coefficients(pk):
    assert len(pk) == RAW and pk[0] == 9
    value = int.from_bytes(pk[1:], 'big')
    return [(value >> (14 * i)) & 16383 for i in reversed(range(N))]


def reference(coeffs, first_hole=False):
    # Independent arbitrary-precision encoder. The optional fixture sets the
    # first pair to the first unused integer in that pair's domain.
    body = bytearray([TAG])
    values = list(coeffs)
    radix = Q
    while len(values) > 1:
        product = radix ** 2
        digits = 0
        while (product + 256 ** digits - 1) // 256 ** digits > 65535:
            digits += 1
        scale = 256 ** digits
        upper = []
        for j in range(0, len(values), 2):
            value = values[j] + radix * values[j + 1]
            if first_hole and len(values) == N and j == 0:
                value = product
            high, low = divmod(value, scale)
            upper.append(high)
            body.extend(low.to_bytes(digits, 'little'))
        values = upper
        radix = (product + scale - 1) // scale
    body.extend(values[0].to_bytes(((radix - 1).bit_length() + 7) // 8, 'little'))
    return bytes(body)


def item(data):
    n = len(data)
    assert 253 <= n <= 65535
    return b'\xfd' + n.to_bytes(2, 'little') + data


def payment_vector(pk, sig):
    return b'\x02' + item(pk) + item(sig)


def measure(lib):
    lib.relay_width.restype = ct.c_size_t
    lib.convert_many.argtypes = [ct.c_int, ct.c_void_p, ct.c_size_t, ct.c_void_p, ct.c_size_t]
    lib.convert_many.restype = ct.c_int
    width = lib.relay_width()
    body_min = ((Q ** N - 1).bit_length() + 7) // 8
    assert width == 1 + body_min

    def convert(inverse, data, out_len):
        out = ct.create_string_buffer(out_len)
        if not lib.convert_many(inverse, data, len(data), out, out_len):
            return None
        return out.raw

    for vals in ([0] * N, [Q - 1] * N, [0, Q - 1] * (N // 2), list(range(N))):
        raw = canonical(vals)
        encoded = reference(vals)
        assert convert(0, raw, width) == encoded
        assert convert(1, encoded, RAW) == raw
    zero = reference([0] * N)
    hole = reference([0] * N, first_hole=True)
    invalid = [zero[:-1], zero + b'\x00', b'\x00' + zero[1:], zero[:-2] + b'\xff\xff', hole]
    assert all(convert(1, v, RAW) is None for v in invalid)
    assert convert(0, canonical([Q] + [0] * (N - 1)), width) is None
    assert convert(0, b'\x00' + canonical([0] * N)[1:], width) is None

    keys, signatures, messages = [], [], []
    for i in range(COUNT):
        msg = hashlib.sha256(b'Sitoshi/Falcon/public-key-relay/v1' + i.to_bytes(4, 'big')).digest()
        with oqs.Signature(SUITE) as signer:
            keys.append(bytes(signer.generate_keypair()))
            signatures.append(bytes(signer.sign(msg)))
        messages.append(msg)
    assert len(set(keys)) == COUNT and all(len(s) == 666 for s in signatures)
    raw_batch = b''.join(keys)
    encoded_batch = convert(0, raw_batch, COUNT * width)
    assert encoded_batch is not None
    assert convert(1, encoded_batch, len(raw_batch)) == raw_batch
    totals = [0, 0]
    with oqs.Signature(SUITE) as verifier:
        for i, (key, sig, msg) in enumerate(zip(keys, signatures, messages)):
            compact = encoded_batch[i * width:(i + 1) * width]
            coeffs = coefficients(key)
            assert max(coeffs) < Q and reference(coeffs) == compact
            relay = payment_vector(compact, sig)
            # Parse the actual framed bytes used in the size result.
            assert relay[:2] == b'\x02\xfd'
            cut = 4 + int.from_bytes(relay[2:4], 'little')
            assert cut == 4 + width and relay[cut] == 253
            siglen = int.from_bytes(relay[cut + 1:cut + 3], 'little')
            wire_sig = relay[cut + 3:]
            assert len(wire_sig) == siglen and wire_sig == sig
            restored = convert(1, relay[4:cut], RAW)
            assert restored == key and verifier.verify(msg, wire_sig, restored)
            assert not verifier.verify(messages[(i + 1) % COUNT], wire_sig, restored)
            totals[0] += len(payment_vector(key, sig))
            totals[1] += len(relay)
    assert totals[0] - totals[1] == COUNT * (RAW - width)

    # Allocate buffers once. Each timed call processes the full key corpus.
    enc_dst = ct.create_string_buffer(len(encoded_batch))
    dec_dst = ct.create_string_buffer(len(raw_batch))
    cases = [(0, raw_batch, enc_dst), (1, encoded_batch, dec_dst)]
    samples = [[], []]
    for trial in range(32):
        for direction, source, target in cases[::1 if trial % 2 == 0 else -1]:
            start = time.thread_time_ns()
            ok = lib.convert_many(direction, source, len(source), target, len(target))
            elapsed = time.thread_time_ns() - start
            assert ok == 1
            samples[direction].append(elapsed)
    assert enc_dst.raw == encoded_batch and dec_dst.raw == raw_batch
    return {'status': 'PASS', 'suite': SUITE, 'liboqs': oqs.oqs_version(),
            'cpu': sorted(os.sched_getaffinity(0)), 'keys': COUNT,
            'canonical_pk_B': RAW, 'packed_body_B': width - 1, 'codec_tag_B': 1,
            'all_coefficient_vectors_min_fixed_body_B': body_min,
            'padded_payment_vectors_B': totals[0], 'relay_payment_vectors_B': totals[1],
            'saved_B_per_payment': RAW - width, 'batch_saved_B': totals[0] - totals[1],
            'restored_signatures_verified': COUNT, 'changed_payment_rejections': COUNT,
            'malformed_key_controls_rejected': len(invalid) + 2,
            'encode_cpu_ns_per_key_median': statistics.median(samples[0]) / COUNT,
            'decode_cpu_ns_per_key_median': statistics.median(samples[1]) / COUNT,
            'paired_batch_thread_cpu_ns': list(zip(*samples)),
            'corpus_sha256': hashlib.sha256(raw_batch).hexdigest(),
            'scope': 'Negotiated relay of public data on one host. The body bound covers every coefficient vector. Signature bytes are padded in both arms. Device measurements, consensus pricing and FIPS 206 conformance are outside this receipt.'}


def main():
    if not __debug__:
        raise RuntimeError('Verification requires Python assertions enabled')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory(prefix='falcon_key_radix_') as directory:
        src = Path(directory) / 'key.c'
        so = Path(directory) / 'key.so'
        src.write_text(NATIVE, encoding='ascii')
        subprocess.run(['cc', '-O2', '-std=c11', '-Wall', '-Wextra', '-Werror', '-fPIC', '-shared', str(src), '-o', str(so)], check=True)
        print(json.dumps(measure(ct.CDLL(str(so))), sort_keys=True))


if __name__ == '__main__':
    main()
