import ctypes as ct
import hashlib
import hmac
import itertools
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile
import time

import oqs


# Input begins at the boundary after unpacking the backup coefficients. The C
# kernel shares one transformed secret polynomial across each tile of rows.
SOURCE = r'''
#include <stddef.h>
#include <stdint.h>

#define Q 8380417U
#define N 256
static uint32_t zeta[N];
static uint32_t inverse_n;

static uint32_t add(uint32_t a, uint32_t b) {
    uint32_t sum = a + b;
    return sum >= Q ? sum - Q : sum;
}
static uint32_t sub(uint32_t a, uint32_t b) {
    return a >= b ? a - b : a + Q - b;
}
static uint32_t mul(uint32_t a, uint32_t b) {
    return (uint32_t)(((uint64_t)a * b) % Q);
}
static uint32_t power(uint32_t a, uint32_t e) {
    uint32_t result = 1;
    while (e) {
        if (e & 1U) result = mul(result, a);
        a = mul(a, a);
        e >>= 1;
    }
    return result;
}
void initialize(void) {
    for (unsigned i = 0; i < N; ++i) {
        unsigned reversed = 0;
        for (unsigned j = 0; j < 8; ++j)
            reversed = (reversed << 1) | ((i >> j) & 1U);
        zeta[i] = power(1753, reversed);
    }
    inverse_n = power(N, Q - 2);
}
size_t shared_constant_bytes(void) {
    return sizeof(zeta) + sizeof(inverse_n);
}
static unsigned eta_digit(const uint8_t *encoded, unsigned index) {
    const uint8_t *p = encoded + 3 * (index / 8);
    uint32_t group = (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16);
    return (group >> (3 * (index % 8))) & 7U;
}
int transform_secret(const uint8_t *encoded, uint32_t *out) {
    for (unsigned j = 0; j < N; ++j) {
        unsigned digit = eta_digit(encoded, j);
        if (digit > 4) return 0;
        out[j] = sub(2, digit);
    }
    unsigned k = 0;
    for (unsigned len = N / 2; len; len >>= 1) {
        for (unsigned start = 0; start < N; start += 2 * len) {
            uint32_t root = zeta[++k];
            for (unsigned j = start; j < start + len; ++j) {
                uint32_t a = out[j], b = mul(root, out[j + len]);
                out[j] = add(a, b);
                out[j + len] = sub(a, b);
            }
        }
    }
    return 1;
}
unsigned absorb_matrix_product(uint32_t *row, const uint32_t *secret,
                               const uint8_t *stream, size_t bytes, unsigned position) {
    for (size_t i = 0; i + 2 < bytes && position < N; i += 3) {
        uint32_t a = (uint32_t)stream[i] | ((uint32_t)stream[i + 1] << 8)
                   | (((uint32_t)stream[i + 2] & 127U) << 16);
        if (a < Q) {
            row[position] = add(row[position], mul(a, secret[position]));
            ++position;
        }
    }
    return position;
}
static void inverse_transform(uint32_t *row) {
    unsigned k = N;
    for (unsigned len = 1; len < N; len <<= 1) {
        for (unsigned start = 0; start < N; start += 2 * len) {
            uint32_t root = Q - zeta[--k];
            for (unsigned j = start; j < start + len; ++j) {
                uint32_t a = row[j], b = row[j + len];
                row[j] = add(a, b);
                row[j + len] = mul(root, sub(a, b));
            }
        }
    }
    for (unsigned j = 0; j < N; ++j) row[j] = mul(row[j], inverse_n);
}
struct bits { uint8_t *dest; uint32_t pending; unsigned count; };
static void append(struct bits *w, uint32_t value, unsigned width) {
    w->pending |= value << w->count;
    w->count += width;
    while (w->count >= 8) {
        *w->dest++ = (uint8_t)w->pending;
        w->pending >>= 8;
        w->count -= 8;
    }
}
int finish_row(uint32_t *row, const uint8_t *s2, uint8_t *t1, uint8_t *t0) {
    struct bits high = {t1, 0, 0}, low = {t0, 0, 0};
    inverse_transform(row);
    for (unsigned j = 0; j < N; ++j) {
        unsigned digit = eta_digit(s2, j);
        if (digit > 4) return 0;
        uint32_t value = add(row[j], sub(2, digit));
        uint32_t top = (value + 4095U) >> 13;
        int32_t bottom = (int32_t)value - (int32_t)(top << 13);
        append(&high, top, 10);
        append(&low, (uint32_t)(4096 - bottom), 13);
    }
    return high.count == 0 && low.count == 0 && high.dest == t1 + 320 && low.dest == t0 + 416;
}
'''


ALGORITHM = 'ML-DSA-44'
WIDTHS = (1, 2, 4)
Poly = ct.c_uint32 * 256
WordPtr = ct.POINTER(ct.c_uint32)
BytePtr = ct.POINTER(ct.c_uint8)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def load_kernel(directory):
    source = directory / 'restore.c'
    library = directory / 'restore.so'
    source.write_text(SOURCE, encoding='ascii')
    subprocess.run(['cc', '-std=c99', '-O2', '-Wall', '-Wextra', '-Werror', '-fPIC',
                    '-shared', str(source), '-o', str(library)], check=True)
    kernel = ct.CDLL(str(library))
    declarations = {
        'initialize': ([], None),
        'shared_constant_bytes': ([], ct.c_size_t),
        'transform_secret': ([ct.c_char_p, WordPtr], ct.c_int),
        'absorb_matrix_product': ([WordPtr, WordPtr, ct.c_char_p, ct.c_size_t, ct.c_uint], ct.c_uint),
        'finish_row': ([WordPtr, ct.c_char_p, BytePtr, BytePtr], ct.c_int),
    }
    for name, (args, result) in declarations.items():
        function = getattr(kernel, name)
        function.argtypes = args
        function.restype = result
    kernel.initialize()
    return kernel


def add_matrix_entry(kernel, accumulator, secret, rho, row, column):
    stream = hashlib.shake_128(rho + bytes((column, row)))
    start, end, position = 0, 840, 0
    while position < 256:
        chunk = stream.digest(end)[start:]
        position = kernel.absorb_matrix_product(accumulator, secret, chunk, len(chunk), position)
        # SHAKE digest returns a prefix. Every boundary here is divisible by 3.
        start, end = end, end + 168


def reconstruct(kernel, fields, enrolled_pk, width):
    require(width in WIDTHS and len(fields) == 832 and len(enrolled_pk) == 1312, 'input layout')
    rho = fields[:32]
    short = [fields[offset:offset + 96] for offset in range(64, 832, 96)]
    secret = Poly()
    rows = (Poly * width)()
    high, low = (ct.c_uint8 * 320)(), (ct.c_uint8 * 416)()
    public, trailing = bytearray(rho), bytearray()
    transforms = 0
    for first in range(0, 4, width):
        ct.memset(rows, 0, ct.sizeof(rows))
        for column in range(4):
            require(kernel.transform_secret(short[column], secret), 'invalid s1 encoding')
            transforms += 1
            for offset in range(width):
                add_matrix_entry(kernel, rows[offset], secret, rho, first + offset, column)
        for offset in range(width):
            require(kernel.finish_row(rows[offset], short[4 + first + offset], high, low), 'row encoding')
            public.extend(bytes(high))
            trailing.extend(bytes(low))
    require(hmac.compare_digest(public, enrolled_pk), 'enrolled public key mismatch')
    tr = hashlib.shake_256(public).digest(64)
    expanded = fields[:64] + tr + fields[64:] + bytes(trailing)
    return bytes(public), expanded, ct.sizeof(rows) + ct.sizeof(secret), transforms


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    orders = list(itertools.permutations(WIDTHS))
    results = {width: {'samples_by_key_ns': []} for width in WIDTHS}
    with tempfile.TemporaryDirectory() as tmp:
        kernel = load_kernel(Path(tmp))
        for key_index in range(12):
            with oqs.Signature(ALGORITHM) as original:
                pk = original.generate_keypair()
                sk = original.export_secret_key()
            require(len(sk) == 2560 and len(pk) == 1312, 'stock ML-DSA-44 layout')
            fields = sk[:64] + sk[128:896]
            for width in WIDTHS:
                restored_pk, restored_sk, workspace, count = reconstruct(kernel, fields, pk, width)
                require((restored_pk, restored_sk) == (pk, sk), 'warm-up key mismatch')
                require(count == 16 // width, 'transform count')
                message = hashlib.sha256(b'Sitoshi/imported-key-row-workspace/' + bytes((key_index, width)) + pk).digest()
                with oqs.Signature(ALGORITHM, secret_key=restored_sk) as signer:
                    signature = signer.sign(message)
                with oqs.Signature(ALGORITHM) as verifier:
                    require(verifier.verify(message, signature, pk), 'stock verification failed')
                results[width].update(live_polynomial_B=workspace, forward_transforms=count)
            samples = {width: [] for width in WIDTHS}
            for round_index in range(len(orders)):
                for width in orders[(round_index + key_index) % len(orders)]:
                    start = time.thread_time_ns()
                    rebuilt = reconstruct(kernel, fields, pk, width)
                    elapsed = time.thread_time_ns() - start
                    require(rebuilt[:2] == (pk, sk), 'timed key mismatch')
                    samples[width].append(elapsed)
            for width in WIDTHS:
                results[width]['samples_by_key_ns'].append(samples[width])
        shared = kernel.shared_constant_bytes()
    for result in results.values():
        result['median_of_key_medians_ns'] = statistics.median(map(statistics.median, result['samples_by_key_ns']))
    print(json.dumps({'status': 'passed', 'algorithm': ALGORITHM, 'keys': 12, 'fresh_signatures_verified': 36,
                      'cpu': cpu, 'machine': platform.machine(), 'python': platform.python_version(),
                      'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
                      'liboqs': oqs.oqs_version(), 'shared_transform_constants_B': shared, 'row_tiles': results,
                      'scope': 'Warm host reconstruction from rho, K and stock-packed s1/s2 through enrolled-key comparison and expanded-key assembly. Polynomial bytes count the live coefficient arrays. Packed fields, outputs, SHAKE state, stack, Python and allocator memory are outside that count. Timing excludes backup decoding, MAC, signing and I/O. Physical signer RAM and side-channel behavior remain unmeasured.'}))


if __name__ == '__main__':
    main()
