"""RunPod benchmark for chunked storage of imported FIPS 204 ML-DSA-44 keys.

The format is an experimental wallet record. The independently retained MAC key
and enrolled public key are inputs to restoration. Records contain secret data.
Only generated test keys enter this benchmark. No key material is printed.
"""
import ctypes as ct
import hashlib
import hmac
import json
import os
from pathlib import Path
import platform
import secrets
import statistics
import subprocess
import tempfile
import time

import oqs


ALG = 'ML-DSA-44'
Q = 8380417
N = 256
D = 13
DOMAIN = b'Sitoshi/ML-DSA-44/chunk31-wallet-test/v1\x00'
VERSION = b'\x01'
U8 = ct.c_uint8
ZETAS = [pow(1753, int(format(i, '08b')[::-1], 2), Q) for i in range(N)]
INV_N = pow(N, -1, Q)

# Each function receives disjoint fixed-size input and output buffers. An
# error invalidates the entire destination. The caller discards it on error.
C_SOURCE = r'''
#include <stdint.h>
#include <string.h>

enum { DIGITS = 2048, PACKED = 768, RANKED = 595 };

int pack31(const uint8_t src[PACKED], uint8_t dst[RANKED]) {
    unsigned pos = 0;
    for (unsigned first = 0; first < DIGITS; first += 31) {
        unsigned count = DIGITS - first < 31 ? DIGITS - first : 31;
        unsigned width = count == 31 ? 9 : 1;
        uint8_t rank[9] = {0};
        for (unsigned k = count; k > 0; --k) {
            unsigned bit = 3 * (first + k - 1);
            unsigned shift = bit % 8;
            uint16_t pair = src[bit / 8];
            if (shift > 5) pair |= (uint16_t)src[bit / 8 + 1] << 8;
            unsigned carry = (pair >> shift) & 7u;
            if (carry > 4) return 0;
            for (unsigned j = 0; j < width; ++j) {
                unsigned v = 5u * rank[j] + carry;
                rank[j] = (uint8_t)v;
                carry = v >> 8;
            }
            if (carry) return 0;
        }
        memcpy(dst + pos, rank, width);
        pos += width;
    }
    return pos == RANKED;
}

int unpack31(const uint8_t src[RANKED], uint8_t dst[PACKED]) {
    unsigned pos = 0;
    memset(dst, 0, PACKED);
    for (unsigned first = 0; first < DIGITS; first += 31) {
        unsigned count = DIGITS - first < 31 ? DIGITS - first : 31;
        unsigned width = count == 31 ? 9 : 1;
        uint8_t rank[9];
        memcpy(rank, src + pos, width);
        pos += width;
        for (unsigned k = 0; k < count; ++k) {
            unsigned rem = 0;
            for (unsigned j = width; j > 0; --j) {
                unsigned v = (rem << 8) | rank[j - 1];
                rank[j - 1] = (uint8_t)(v / 5u);
                rem = v % 5u;
            }
            unsigned bit = 3 * (first + k);
            unsigned shift = bit % 8;
            dst[bit / 8] |= (uint8_t)(rem << shift);
            if (shift > 5) dst[bit / 8 + 1] |= (uint8_t)(rem >> (8 - shift));
        }
        for (unsigned j = 0; j < width; ++j) if (rank[j]) return 0;
    }
    return pos == RANKED;
}
'''


def require(ok, label):
    if not ok:
        raise ValueError(label)


def fields(values, bits):
    require(all(0 <= x < 1 << bits for x in values), 'field range')
    value = sum(x << (bits * i) for i, x in enumerate(values))
    return value.to_bytes((len(values) * bits + 7) // 8, 'little')


def eta_digits(packed):
    require(len(packed) == 768, 'eta section length')
    value = int.from_bytes(packed, 'little')
    return [(value >> (3 * i)) & 7 for i in range(2048)]


def reference_chunks(digits):
    require(len(digits) == 2048 and all(0 <= x < 5 for x in digits), 'eta alphabet')
    chunks = []
    for i in range(0, len(digits), 31):
        group = digits[i:i + 31]
        rank = sum(x * 5**j for j, x in enumerate(group))
        chunks.append(rank.to_bytes(9 if len(group) == 31 else 1, 'little'))
    return b''.join(chunks)


def native_call(fn, data, input_size, output_size):
    require(len(data) == input_size, 'native input length')
    inp = (U8 * input_size).from_buffer_copy(data)
    out = (U8 * output_size)()
    require(fn(inp, out) == 1, 'invalid coefficient encoding')
    return bytes(out)


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise ValueError('negative control accepted')


def ntt(values):
    a = list(values)
    k = 0
    size = N // 2
    while size:
        for start in range(0, N, 2 * size):
            k += 1
            z = ZETAS[k]
            for j in range(start, start + size):
                t = z * a[j + size]
                a[j], a[j + size] = (a[j] + t) % Q, (a[j] - t) % Q
        size //= 2
    return a


def inv_ntt(values):
    a = list(values)
    k = N
    size = 1
    while size < N:
        for start in range(0, N, 2 * size):
            k -= 1
            z = -ZETAS[k]
            for j in range(start, start + size):
                x, y = a[j], a[j + size]
                a[j], a[j + size] = (x + y) % Q, (z * (x - y)) % Q
        size *= 2
    return [(x * INV_N) % Q for x in a]


def matrix_entry(rho, row, col):
    xof = hashlib.shake_128(rho + bytes([col, row]))
    size = 840
    while True:
        raw = xof.digest(size)
        coeff = []
        for i in range(0, size, 3):
            x = int.from_bytes(raw[i:i + 3], 'little') & 0x7fffff
            if x < Q:
                coeff.append(x)
                if len(coeff) == N:
                    return coeff
        size *= 2


def rebuild(prefix, packed):
    require(len(prefix) == 64, 'rho and signing secret length')
    rho = prefix[:32]
    digits = eta_digits(packed)
    require(max(digits) <= 4, 'eta alphabet after restore')
    polys = [[2 - x for x in digits[i:i + N]] for i in range(0, 2048, N)]
    transformed = [ntt(p) for p in polys[:4]]
    high, low = [], []
    for row in range(4):
        acc = [0] * N
        for col in range(4):
            entry = matrix_entry(rho, row, col)
            acc = [a + b * c for a, b, c in zip(acc, entry, transformed[col])]
        t = [(a + b) % Q for a, b in zip(inv_ntt(acc), polys[4 + row])]
        t1 = [(a + (1 << (D - 1)) - 1) >> D for a in t]
        high.append(fields(t1, 10))
        low.append(fields([(1 << (D - 1)) - (a - (b << D)) for a, b in zip(t, t1)], D))
    pk = rho + b''.join(high)
    sk = prefix + hashlib.shake_256(pk).digest(64) + packed + b''.join(low)
    return pk, sk


def tag(key, body):
    return hmac.digest(key, DOMAIN + body, 'sha256')


def restore(record, mac_key, expected_pk, unpack):
    require(len(record) == 692 and record[:1] == VERSION, 'record framing')
    body = record[:-32]
    require(hmac.compare_digest(tag(mac_key, body), record[-32:]), 'record MAC')
    pk, sk = rebuild(body[1:65], unpack(body[65:]))
    require(hmac.compare_digest(pk, expected_pk), 'enrolled public key mismatch')
    return pk, sk


def codec_boundaries(pack, unpack):
    for digits in ([0] * 2048, [4] * 2048, [i % 5 for i in range(2048)]):
        packed = fields(digits, 3)
        encoded = reference_chunks(digits)
        require(pack(packed) == encoded and unpack(encoded) == packed, 'known digit sequence')
    for pos in range(66):
        bad = bytearray(595)
        bad[9 * pos:9 * pos + 9] = (5**31).to_bytes(9, 'little')
        reject(unpack, bytes(bad))
    reject(unpack, bytes(594) + bytes([25]))
    reject(pack, bytes([5]) + bytes(767))
    reject(pack, bytes(767) + bytes([7 << 5]))


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        (tmp / 'codec.c').write_text(C_SOURCE, encoding='ascii')
        flags = ['-O2', '-std=c99', '-Wall', '-Wextra', '-Werror', '-fPIC', '-fstack-usage']
        subprocess.run(['gcc', *flags, '-c', 'codec.c', '-o', 'codec.o'], cwd=tmp, check=True)
        subprocess.run(['gcc', '-shared', 'codec.o', '-o', 'codec.so'], cwd=tmp, check=True)
        stack = {}
        for line in (tmp / 'codec.su').read_text().splitlines():
            location, size, kind = line.split('\t')
            name = location.rsplit(':', 1)[-1]
            if name in ('pack31', 'unpack31'):
                require(kind == 'static', 'unexpected GCC stack classification')
                stack[name] = int(size)
        require(set(stack) == {'pack31', 'unpack31'}, 'missing GCC stack receipt')
        lib = ct.CDLL(str(tmp / 'codec.so'))
        for fn in (lib.pack31, lib.unpack31):
            fn.argtypes = [ct.POINTER(U8), ct.POINTER(U8)]
            fn.restype = ct.c_int
        def pack(data):
            return native_call(lib.pack31, data, 768, 595)
        def unpack(data):
            return native_call(lib.unpack31, data, 595, 768)
        codec_boundaries(pack, unpack)
        restore_ns, decode_ns = [], []
        sizes = None
        for _ in range(16):
            with oqs.Signature(ALG) as signer:
                enrolled = signer.generate_keypair()
                original = signer.export_secret_key()
            require((len(enrolled), len(original)) == (1312, 2560), 'stock key lengths')
            packed = original[128:896]
            encoded = pack(packed)
            require(encoded == reference_chunks(eta_digits(packed)), 'independent rank mismatch')
            body = VERSION + original[:64] + encoded
            mac_key = secrets.token_bytes(32)
            record = body + tag(mac_key, body)
            damaged = bytearray(record)
            damaged[33] ^= 1
            reject(restore, bytes(damaged), mac_key, enrolled, unpack)
            start = time.thread_time_ns()
            pk, recovered = restore(record, mac_key, enrolled, unpack)
            restore_ns.append(time.thread_time_ns() - start)
            require(recovered == original and pk == enrolled, 'full enrolled key mismatch')
            msg = hashlib.sha256(b'Sitoshi/wallet-test/payment/' + secrets.token_bytes(32)).digest()
            with oqs.Signature(ALG, secret_key=recovered) as restored:
                sig = restored.sign(msg)
            with oqs.Signature(ALG) as verifier:
                require(verifier.verify(msg, sig, enrolled), 'stock verification')
            start = time.thread_time_ns()
            for _repeat in range(64):
                decoded = unpack(encoded)
            decode_ns.append((time.thread_time_ns() - start) / 64)
            require(decoded == packed, 'timed decode mismatch')
            sizes = {'coefficients_B': len(encoded), 'payload_B': len(body) - 1,
                     'record_B': len(record), 'equally_framed_expanded_B': 1 + len(original) + 32}
        print(json.dumps({'status': 'passed', 'algorithm': ALG, 'keys_restored_and_signed': len(restore_ns),
              'machine': platform.machine(), 'logical_cpu': cpu, 'liboqs': oqs.oqs_version(),
              'compiler': subprocess.check_output(['gcc', '-dumpversion'], text=True).strip(),
              'compile_flags': flags, 'sizes': sizes, 'gcc_static_stack_B': stack,
              'full_restore_thread_ns': restore_ns, 'median_full_restore_ns': statistics.median(restore_ns),
              'decode_ns_per_call_by_key': decode_ns, 'median_decode_ns': statistics.median(decode_ns),
              'scope': 'Host benchmark. GCC stack figures cover each native codec function only. Decode includes ctypes and buffer copies. Full restore includes HMAC, Python key expansion and enrolled-key comparison. Signing, I/O, encryption, external MAC key and enrollment storage are excluded. Physical signer RAM, latency and side-channel behavior remain unmeasured.'}))


if __name__ == '__main__':
    main()
