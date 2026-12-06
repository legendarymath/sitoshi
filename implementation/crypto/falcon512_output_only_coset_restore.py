"""Rebuild a Falcon-padded-512 receiving key in its packed output buffer.

Research benchmark over disposable keys. The input is a stock expanded secret
key. Only f and g determine the receiving key. This operation does not validate
F or authenticate a backup. The destination must be private working RAM until
success because it temporarily contains transforms of secret polynomials.
"""
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import tempfile
import time

import oqs


N = 512
Q = 12289
SCHEME = 'Falcon-padded-512'
U8 = ct.c_ubyte
PTR = ct.POINTER(U8)
C_SOURCE = r'''
#include <stdint.h>
#include <stddef.h>

enum { N = 512, Q = 12289, PK = 897 };

static int power(int x, int exponent) {
    int y = 1;
    while (exponent) {
        if (exponent & 1) y = y * x % Q;
        x = x * x % Q;
        exponent >>= 1;
    }
    return y;
}

/* Four 14-bit residues occupy seven bytes, most significant bit first. */
static unsigned window(const uint8_t *p, unsigned offset) {
    unsigned v = ((unsigned)p[0] << 16) | ((unsigned)p[1] << 8);
    if (offset > 2) v |= p[2];
    return v;
}

static int get14(const uint8_t *a, unsigned i) {
    unsigned bit = 14 * i, offset = bit & 7;
    return (window(a + (bit >> 3), offset) >> (10 - offset)) & 16383;
}

static void put14(uint8_t *a, unsigned i, unsigned x) {
    unsigned bit = 14 * i, offset = bit & 7, shift = 10 - offset;
    uint8_t *p = a + (bit >> 3);
    unsigned v = (window(p, offset) & ~(16383u << shift)) | (x << shift);
    p[0] = (uint8_t)(v >> 16);
    p[1] = (uint8_t)(v >> 8);
    if (offset > 2) p[2] = (uint8_t)v;
}

static int coeff6(const uint8_t *a, unsigned i) {
    unsigned bit = 6 * i, offset = bit & 7;
    const uint8_t *p = a + (bit >> 3);
    unsigned v = (unsigned)p[0] << 8;
    if (offset > 2) v |= p[1];
    int x = (int)((v >> (10 - offset)) & 63);
    return x < 32 ? x : x - 64;
}

static void clear_bytes(uint8_t *p, size_t n) {
    volatile uint8_t *v = p;
    while (n--) *v++ = 0;
}

/* Coefficient i of a(u*y) modulo y^b - 1, before multiplying by u^i. */
static int folded(const uint8_t *a, int i, int b, int step) {
    int v = 0;
    for (int j = N - b + i; j >= i; j -= b)
        v = (v * step + coeff6(a, (unsigned)j) + Q) % Q;
    return v;
}

static void evaluate_group(const uint8_t *src, uint8_t *dst, int base,
                           int b, int u, int omega) {
    int step = power(u, b), scale = 1;
    for (int i = 0; i < b; ++i) {
        put14(dst, base + i, folded(src, i, b, step) * scale % Q);
        scale = scale * u % Q;
    }
    /* Forward DIF leaves the group in bit-reversed order. */
    for (int len = b; len >= 2; len >>= 1) {
        int half = len / 2, root = power(omega, N / len);
        for (int start = base; start < base + b; start += len) {
            int w = 1;
            for (int j = 0; j < half; ++j) {
                int i = start + j, x = get14(dst, i), y = get14(dst, i + half);
                put14(dst, i, (x + y) % Q);
                put14(dst, i + half, (x - y + Q) * w % Q);
                w = w * root % Q;
            }
        }
    }
}

static int quotient_group(uint8_t *out, int off, uint8_t *second, int off2,
                          int b, int u, int omega, const uint8_t *sk) {
    evaluate_group(sk + 1, out, off, b, u, omega);
    evaluate_group(sk + 385, second, off2, b, u, omega);
    for (int j = 0; j < b; ++j) {
        int f = get14(out, off + j), g = get14(second, off2 + j);
        if (!f) return 0;
        put14(out, off + j, g * power(f, Q - 2) % Q);
    }
    return 1;
}

static void interpolate(uint8_t *out, int psi, int omega) {
    int inverse = power(omega, Q - 2);
    for (int len = 2; len <= N; len *= 2) {
        int half = len / 2, root = power(inverse, N / len);
        for (int start = 0; start < N; start += len) {
            int w = 1;
            for (int j = 0; j < half; ++j) {
                int i = start + j, x = get14(out, i);
                int y = get14(out, i + half) * w % Q;
                put14(out, i, (x + y) % Q);
                put14(out, i + half, (x - y + Q) % Q);
                w = w * root % Q;
            }
        }
    }
    int scale = power(N, Q - 2), untwist = power(psi, Q - 2);
    for (int i = 0; i < N; ++i) {
        put14(out, i, get14(out, i) * scale % Q);
        scale = scale * untwist % Q;
    }
}

/* Both callers supply disjoint buffers of the stated sizes. The test harness
   selects a primitive 1024th root psi. Each input record has stock framing. */
static int prepare(const uint8_t *sk, uint8_t *pk) {
    clear_bytes(pk, PK);
    if (sk[0] != 0x59) return 0;
    for (int i = 0; i < N; ++i)
        if (coeff6(sk + 1, i) == -32 || coeff6(sk + 385, i) == -32) return 0;
    return 1;
}

int restore_output_only(const uint8_t *sk, uint8_t *pk, int psi) {
    if (!prepare(sk, pk)) return 0;
    uint8_t *out = pk + 1;
    int omega = psi * psi % Q, off = 0;
    /* Root indices k = r mod N/b have consecutive bit-reversed slots.
       The next b quotients occupy the first half of the remaining 2b slots.
       The second half can then be overwritten by the next, smaller group. */
    for (int b = N / 2; b; b /= 2) {
        int r = N / (2 * b) - 1, u = power(psi, 2 * r + 1);
        if (!quotient_group(out, off, out, off + b, b, u, omega, sk)) {
            clear_bytes(pk, PK);
            return 0;
        }
        off += b;
    }
    /* One root remains after the last two-slot group. */
    int u = power(psi, 2 * N - 1), f = folded(sk + 1, 0, 1, u);
    if (!f) {
        clear_bytes(pk, PK);
        return 0;
    }
    int g = folded(sk + 385, 0, 1, u);
    put14(out, N - 1, g * power(f, Q - 2) % Q);
    interpolate(out, psi, omega);
    pk[0] = 9;
    return 1;
}

int restore_extra_row(const uint8_t *sk, uint8_t *pk, int psi) {
    if (!prepare(sk, pk)) return 0;
    uint8_t second[896];
    clear_bytes(second, sizeof second);
    int omega = psi * psi % Q;
    int ok = quotient_group(pk + 1, 0, second, 0, N, psi, omega, sk);
    clear_bytes(second, sizeof second);
    if (!ok) {
        clear_bytes(pk, PK);
        return 0;
    }
    interpolate(pk + 1, psi, omega);
    pk[0] = 9;
    return 1;
}
'''


def require(test, message):
    if not test:
        raise RuntimeError(message)


def pack(values, width):
    total = 0
    for x in values:
        total = (total << width) | (x % (1 << width))
    return total.to_bytes(len(values) * width // 8, 'big')


def synthetic_key(f, g):
    return bytes([0x59]) + pack(f, 6) + pack(g, 6) + bytes(N)


def native_input(sk):
    require(len(sk) == 1281, 'unexpected secret-key framing')
    return (U8 * len(sk)).from_buffer_copy(sk)


class Output:
    def __init__(self):
        self.raw = (U8 * (897 + 32))(*([0xA5] * (897 + 32)))
        self.ptr = ct.cast(ct.byref(self.raw, 16), PTR)

    def read(self):
        require(bytes(self.raw[:16]) == bytes([0xA5]) * 16, 'left guard')
        require(bytes(self.raw[-16:]) == bytes([0xA5]) * 16, 'right guard')
        return bytes(self.raw[16:-16])


def check_arithmetic(functions, psi):
    rng = random.Random(1920)
    for degree in (0, 1, 17, 127, 256, 511):
        f = [0] * N
        f[degree] = 1
        g = [rng.randrange(-31, 32) for _ in range(N)]
        # h = x^(-degree)*g in the negacyclic ring. A wrap changes sign.
        h = [(g[i + degree] if i + degree < N else -g[i + degree - N]) % Q
             for i in range(N)]
        expected = bytes([9]) + pack(h, 14)
        sk = native_input(synthetic_key(f, g))
        for fn in functions:
            out = Output()
            require(fn(sk, out.ptr, psi) == 1 and out.read() == expected,
                    f'monomial fixture failed at degree {degree}')
    # Make only the last root singular. Its two preceding cosets have already
    # written intermediate material when the output-only routine must clear it.
    # x^256 +/- c cannot generally be encoded with short coefficients, so use
    # a separate all-zero divisor for the early failure and search for a small
    # polynomial with a zero at the last root for the late failure.
    last = pow(psi, 2 * N - 1, Q)
    by_value = {}
    late_f = None
    for i in range(N):
        for a in range(1, 32):
            value = a * pow(last, i, Q) % Q
            old = by_value.get(value)
            if old is not None and old[0] != i:
                j, c = old
                # An odd exponent difference gives exactly one zero among the
                # 512 evaluation points because 512 is a power of two.
                if (i - j) % 2:
                    late_f = [0] * N
                    late_f[i], late_f[j] = a, -c
                    break
            else:
                by_value[value] = (i, a)
        if late_f is not None:
            break
    require(late_f is not None, 'no late-failure fixture')
    for divisor in ([0] * N, late_f):
        sk = native_input(synthetic_key(divisor, [1] * N))
        for fn in functions:
            out = Output()
            require(fn(sk, out.ptr, psi) == 0 and out.read() == bytes(897),
                    'failed reconstruction left data in destination')


def run(lib):
    functions = [lib.restore_output_only, lib.restore_extra_row]
    for fn in functions:
        fn.argtypes = [PTR, PTR, ct.c_int]
        fn.restype = ct.c_int
    psi = next(x for x in range(2, Q) if pow(x, N, Q) == Q - 1)
    check_arithmetic(functions, psi)
    rows = []
    for fixture in range(24):
        with oqs.Signature(SCHEME) as signer:
            original = signer.generate_keypair()
            sk = native_input(signer.export_secret_key())
            digest = hashlib.sha256(f'Sitoshi/Falcon/output-only/{fixture}'.encode()).digest()
            signature = signer.sign(digest)
        outputs = [Output(), Output()]
        times = [[], []]
        for mode, fn in enumerate(functions):
            require(fn(sk, outputs[mode].ptr, psi) == 1, 'warmup failed')
            require(outputs[mode].read() == original, 'stock receiving key differs')
        for rep in range(8):
            for mode in ((0, 1) if (rep + fixture) % 2 == 0 else (1, 0)):
                start = time.thread_time_ns()
                ok = functions[mode](sk, outputs[mode].ptr, psi)
                elapsed = time.thread_time_ns() - start
                require(ok == 1 and outputs[mode].read() == original, 'timed key differs')
                times[mode].append(elapsed)
        with oqs.Signature(SCHEME) as verifier:
            for out in outputs:
                require(verifier.verify(digest, signature, out.read()), 'stock verify failed')
            altered = bytes([digest[0] ^ 1]) + digest[1:]
            require(not verifier.verify(altered, signature, original), 'digest control failed')
        rows.append({'fixture': fixture, 'stock_pk_sha256': hashlib.sha256(original).hexdigest(),
                     'output_only_cpu_ns': times[0], 'extra_row_cpu_ns': times[1],
                     'paired_ratio': statistics.median(a / b for a, b in zip(*times))})
    return rows


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        source = folder / 'restore.c'
        source.write_text(C_SOURCE, encoding='ascii')
        flags = ['-std=c99', '-O2', '-fPIC', '-fstack-usage', '-Wall', '-Wextra', '-Werror']
        subprocess.run(['gcc', *flags, '-c', 'restore.c', '-o', 'restore.o'], cwd=folder, check=True)
        subprocess.run(['gcc', '-shared', 'restore.o', '-o', 'restore.so'], cwd=folder, check=True)
        rows = run(ct.CDLL(str(folder / 'restore.so')))
        frames = (folder / 'restore.su').read_text().splitlines()
        require(any('restore_output_only' in line for line in frames), 'missing stack report')
        result = {'status': 'PASS', 'scheme': SCHEME, 'arch': platform.machine(), 'cpu': cpu,
                  'liboqs': oqs.oqs_version(), 'compiler': subprocess.check_output(
                      ['gcc', '--version'], text=True).splitlines()[0], 'compile_flags': flags,
                  'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
                  'output_bytes': 897, 'additional_polynomial_bytes': {'output_only': 0, 'extra_row': 896},
                  'compiler_stack_frames': frames, 'stock_keys': len(rows), 'arithmetic_fixtures': 6,
                  'failure_fixtures': 2, 'paired_ratio_median_over_keys': statistics.median(
                      r['paired_ratio'] for r in rows), 'rows': rows,
                  'scope': 'Fresh disposable stock keys. Timers include native call and buffer clearing. Compiler frames describe individual functions on this build. No device high-water RAM, constant-time, full backup integrity or physical leakage claim.'}
        print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
