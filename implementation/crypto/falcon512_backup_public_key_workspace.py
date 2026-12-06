"""Measure two integer-only Falcon public-key reconstruction layouts on stock keys.

The compact path temporarily stores a transform of secret f in the output buffer.
The caller must keep that buffer private until success. This host experiment uses
synthetic wallet keys. Reconstructing h checks neither the F polynomial nor the
integrity of a backup. This code has not been qualified for production secrets.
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


N = 512
Q = 12289
KEYS = 24
PAIRS = 8
BATCH = 8
SCHEME = 'Falcon-padded-512'

NATIVE = r'''
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#define N 512u
#define Q 12289u
#define PK_BYTES 897u
#define SK_BYTES 1281u

typedef struct {
    const uint8_t *next;
    uint32_t accumulator;
    unsigned available;
} Reader;

static unsigned read_bits(Reader *r, unsigned width) {
    while (r->available < width) {
        r->accumulator = (r->accumulator << 8) | *r->next++;
        r->available += 8;
    }
    r->available -= width;
    return (r->accumulator >> r->available) & ((1u << width) - 1u);
}

static void pack14(uint8_t *dst, const uint16_t *row) {
    uint32_t accumulator = 0;
    unsigned available = 0;
    for (unsigned i = 0; i < N; ++i) {
        accumulator = (accumulator << 14) | row[i];
        available += 14;
        while (available >= 8) {
            available -= 8;
            *dst++ = (uint8_t)(accumulator >> available);
        }
    }
}

static unsigned mul(unsigned a, unsigned b) {
    return ((uint32_t)a * b) % Q;
}

static unsigned power(unsigned a, unsigned exponent) {
    unsigned result = 1;
    while (exponent) {
        if (exponent & 1u) result = mul(result, a);
        a = mul(a, a);
        exponent >>= 1;
    }
    return result;
}

/* Twist the coefficients before an ordinary radix-two transform so that
   the evaluation points are the roots of x^512 + 1. */
static int load_twisted(uint16_t *row, const uint8_t *encoded) {
    Reader reader = {encoded, 0, 0};
    unsigned twist = 1;
    for (unsigned i = 0; i < N; ++i) {
        unsigned bits = read_bits(&reader, 6);
        if (bits == 32) return 0;
        unsigned coefficient = bits < 32 ? bits : Q + bits - 64;
        row[i] = (uint16_t)mul(coefficient, twist);
        twist = mul(twist, PSI);
    }
    return 1;
}

static void transform(uint16_t *row, unsigned root) {
    for (unsigned i = 1, j = 0; i < N; ++i) {
        unsigned bit = N >> 1;
        while (j & bit) { j ^= bit; bit >>= 1; }
        j ^= bit;
        if (i < j) {
            uint16_t tmp = row[i]; row[i] = row[j]; row[j] = tmp;
        }
    }
    for (unsigned width = 2; width <= N; width <<= 1) {
        unsigned step = power(root, N / width);
        for (unsigned base = 0; base < N; base += width) {
            unsigned factor = 1;
            for (unsigned j = 0; j < width / 2; ++j) {
                unsigned lo = row[base + j];
                unsigned hi = mul(row[base + j + width / 2], factor);
                row[base + j] = (uint16_t)((lo + hi) % Q);
                row[base + j + width / 2] = (uint16_t)((lo + Q - hi) % Q);
                factor = mul(factor, step);
            }
        }
    }
}

static void clear_bytes(void *buffer, size_t length) {
    volatile uint8_t *p = (volatile uint8_t *)buffer;
    while (length--) *p++ = 0;
}

/* Buffers are caller-owned, private and disjoint. The input is a stock
   expanded secret key. Only f and g enter the public quotient h = g/f. */
int recover(const uint8_t *sk, size_t sk_bytes, uint8_t *out, size_t out_bytes,
            uint16_t *work, size_t words) {
    if (!sk || !out || !work || out_bytes != PK_BYTES ||
        (words != N && words != 2 * N)) return -1;
    int status = -2;
    uint16_t *denominator = words == N ? work : work + N;
    unsigned root = mul(PSI, PSI);
    if (sk_bytes != SK_BYTES || sk[0] != 0x59) goto done;
    if (!load_twisted(denominator, sk + 1)) goto done;
    transform(denominator, root);
    if (words == N) pack14(out + 1, denominator);
    if (!load_twisted(work, sk + 1 + 384)) goto done;
    transform(work, root);
    Reader packed = {out + 1, 0, 0};
    for (unsigned i = 0; i < N; ++i) {
        unsigned f = words == N ? read_bits(&packed, 14) : denominator[i];
        if (f == 0) goto done;
        work[i] = (uint16_t)mul(work[i], power(f, Q - 2));
    }
    transform(work, power(root, Q - 2));
    unsigned scale = power(N, Q - 2);
    unsigned untwist = power(PSI, Q - 2);
    for (unsigned i = 0; i < N; ++i) {
        work[i] = (uint16_t)mul(work[i], scale);
        scale = mul(scale, untwist);
    }
    pack14(out + 1, work);
    out[0] = 0x09;
    status = 0;
done:
    clear_bytes(work, words * sizeof(*work));
    if (status != 0) clear_bytes(out, out_bytes);
    return status;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def build(directory):
    psi = next(x for x in range(2, Q) if pow(x, N, Q) == Q - 1)
    src = directory / 'recover.c'
    lib = directory / 'recover.so'
    src.write_text(NATIVE, encoding='ascii')
    subprocess.run(['cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror',
                    '-fPIC', '-shared', f'-DPSI={psi}', str(src), '-o', str(lib)], check=True)
    module = ct.CDLL(str(lib))
    module.recover.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_void_p, ct.c_size_t,
                               ct.POINTER(ct.c_uint16), ct.c_size_t]
    module.recover.restype = ct.c_int
    return module


class Layout:
    def __init__(self, module, words, key, public_bytes):
        self.work = (ct.c_uint16 * words)()
        self.out = (ct.c_uint8 * public_bytes)()
        self.call = module.recover
        self.args = (key, len(key), self.out, len(self.out), self.work, words)

    def run(self):
        require(self.call(*self.args) == 0, 'native recovery rejected a stock key')

    def sample_ns(self):
        start = time.perf_counter_ns()
        for _ in range(BATCH):
            self.run()
        return (time.perf_counter_ns() - start) / BATCH


def main():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        module = build(Path(tmp))
        for index in range(KEYS):
            digest = hashlib.sha256(b'Sitoshi/Falcon/backup-pubkey/v1' + index.to_bytes(4, 'big')).digest()
            with oqs.Signature(SCHEME) as signer:
                public = signer.generate_keypair()
                secret = signer.export_secret_key()
                signature = signer.sign(digest)
                require((len(secret), len(public), len(signature)) == (1281, 897, 666), 'unexpected stock encoding')
                layouts = [Layout(module, words, secret, len(public)) for words in (N, 2 * N)]
                for layout in layouts:
                    layout.run()
                    restored = bytes(layout.out)
                    require(restored == public, 'reconstructed public key differs from stock')
                    require(signer.verify(digest, signature, restored), 'payment verification failed')
                    require(not signer.verify(bytes([digest[0] ^ 1]) + digest[1:], signature, restored), 'changed digest accepted')
                    require(not any(layout.work), 'workspace retained intermediate data')
                samples = [[], []]
                ratios = []
                for pair in range(PAIRS):
                    order = (0, 1) if (pair + index) % 2 == 0 else (1, 0)
                    for i in order:
                        samples[i].append(layouts[i].sample_ns())
                    ratios.append(samples[0][-1] / samples[1][-1])
                require(all(bytes(layout.out) == public for layout in layouts), 'timed output mismatch')
                # A malformed g is encountered after the compact layout has stored
                # secret-derived data in its output. Both layouts must scrub on exit.
                bad = bytearray(secret)
                bad[385] = (bad[385] & 3) | 0x80
                for layout in layouts:
                    args = (bytes(bad), *layout.args[1:])
                    require(module.recover(*args) == -2, 'invalid signed coefficient accepted')
                    require(not any(layout.out) and not any(layout.work), 'failed restore left data in caller buffers')
                rows.append({'stock_pk_sha256': hashlib.sha256(public).hexdigest(),
                             'one_row_ns': statistics.median(samples[0]),
                             'two_row_ns': statistics.median(samples[1]),
                             'median_paired_ratio': statistics.median(ratios)})
        require(len({row['stock_pk_sha256'] for row in rows}) == KEYS, 'duplicate stock fixture')
        print(json.dumps({'status': 'PASS', 'scheme': SCHEME, 'pinned_cpu': core,
                          'verified_keys': len(rows), 'order_balanced_pairs_per_key': PAIRS,
                          'recoveries_per_timed_batch': BATCH, 'expanded_secret_bytes': len(secret),
                          'public_output_bytes': len(public),
                          'caller_polynomial_scratch_bytes': [ct.sizeof(layout.work) for layout in layouts],
                          'median_one_row_ns': statistics.median(row['one_row_ns'] for row in rows),
                          'median_two_row_ns': statistics.median(row['two_row_ns'] for row in rows),
                          'median_of_key_paired_ratios': statistics.median(row['median_paired_ratio'] for row in rows),
                          'rows': rows, 'scope': 'Warm Linux host. Timers include the Python/native call and native buffer clearing. Scratch counts exclude the common input, output, scalar stack frames and Python. The compact output must stay private until recovery succeeds. Signing, complete backup authentication, device RAM and physical leakage require separate tests.'}, sort_keys=True))


if __name__ == '__main__':
    main()
