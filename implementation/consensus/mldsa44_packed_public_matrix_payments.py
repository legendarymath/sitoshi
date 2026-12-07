"""Measure retained public-matrix bytes and native multiplication time for ML-DSA-44.

Run from any directory with the RunPod Python environment and g++ on PATH.
The three layouts use the same arithmetic and consume one payment at a time.
Python independently reconstructs the signed FIPS 204 challenge. Inputs to
that reconstruction are stock signatures, not untrusted network records.
"""
import ctypes as ct
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import tempfile
import time

import oqs

Q = 8380417
N = 256
GAMMA2 = (Q - 1) // 88
LAYOUTS = ('word32', 'split24', 'packed23')
ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/mldsa44_packed_public_matrix_payments.json'
ZETAS = [pow(1753, int(format(i, '08b')[::-1], 2), Q) for i in range(N)]
INV_N = pow(N, -1, Q)

NATIVE = r'''
#include <cstddef>
#include <cstdint>
using byte = std::uint8_t;
using word = std::uint32_t;
using wide = std::uint64_t;
constexpr word q = 8380417;

// Each group holds eight consecutive coefficients from one matrix polynomial.
// Split layouts put the low sixteen bits of every coefficient first.
template<int layout> inline void read_group(const byte* p, word (&v)[8]) {
    wide high = 0;
    if constexpr (layout == 23) {
        for (int j = 0; j < 7; ++j) high |= wide(p[16+j]) << (8*j);
    }
    for (int j = 0; j < 8; ++j) {
        if constexpr (layout == 32) {
            const byte* a = p + 4*j;
            v[j] = word(a[0]) | (word(a[1]) << 8) | (word(a[2]) << 16) | (word(a[3]) << 24);
        } else {
            const word low = word(p[2*j]) | (word(p[2*j+1]) << 8);
            const word upper = layout == 24 ? word(p[16+j]) : word((high >> (7*j)) & 127);
            v[j] = low | (upper << 16);
        }
    }
}

template<int layout> void multiply(const byte* key, const word* responses, word* results, unsigned count) {
    // Each term is below q*q, so four products fit in a 64-bit accumulator.
    for (unsigned payment = 0; payment < count; ++payment) {
        const word* z = responses + payment*1024;
        word* result = results + payment*1024;
        for (int row = 0; row < 4; ++row) {
            for (int group = 0; group < 32; ++group) {
                wide sum[8]{};
                for (int col = 0; col < 4; ++col) {
                    word v[8];
                    read_group<layout>(key + ((row*4+col)*32+group)*layout, v);
                    const word* input = z + col*256 + group*8;
                    for (int j = 0; j < 8; ++j) sum[j] += wide(v[j]) * input[j];
                }
                for (int j = 0; j < 8; ++j) result[row*256+group*8+j] = word(sum[j] % q);
            }
        }
    }
}
extern "C" int product(int layout, const byte* key, const word* z, word* result, unsigned count) {
    switch (layout) {
    case 32: multiply<32>(key,z,result,count); return 0;
    case 24: multiply<24>(key,z,result,count); return 0;
    case 23: multiply<23>(key,z,result,count); return 0;
    default: return -1;
    }
}
'''


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def shake(data, size):
    return hashlib.shake_256(data).digest(size)


def fields(raw, bits, count):
    require(len(raw) * 8 == bits * count, 'invalid fixed-width input')
    n = int.from_bytes(raw, 'little')
    mask = (1 << bits) - 1
    return [(n >> (i * bits)) & mask for i in range(count)]


def transform(poly, inverse=False):
    a = list(poly)
    step, index = (1, 256) if inverse else (128, 0)
    while 1 <= step <= 128:
        for base in range(0, 256, 2 * step):
            index += -1 if inverse else 1
            root = ZETAS[index]
            for j in range(base, base + step):
                x, y = a[j], a[j + step]
                if inverse:
                    a[j], a[j + step] = (x + y) % Q, (root * (y - x)) % Q
                else:
                    a[j], a[j + step] = (x + root * y) % Q, (x - root * y) % Q
        step = step * 2 if inverse else step // 2
    return [(v * INV_N) % Q for v in a] if inverse else a


def expand_matrix(rho):
    matrix = []
    for row in range(4):
        for col in range(4):
            xof = hashlib.shake_128(rho + bytes((col, row)))
            size = 840
            while True:
                raw = xof.digest(size)
                candidates = [int.from_bytes(raw[i:i+3], 'little') & 0x7fffff for i in range(0, size, 3)]
                coeffs = [v for v in candidates if v < Q]
                if len(coeffs) >= N:
                    matrix.extend(coeffs[:N])
                    break
                size *= 2
    return matrix


def encode(matrix, width):
    out = bytearray()
    for i in range(0, len(matrix), 8):
        group = matrix[i:i+8]
        if width == 32:
            for v in group:
                out.extend(v.to_bytes(4, 'little'))
            continue
        for v in group:
            out.extend((v & 65535).to_bytes(2, 'little'))
        upper_bits = width - 16
        upper = sum((v >> 16) << (j * upper_bits) for j, v in enumerate(group))
        out.extend(upper.to_bytes(upper_bits, 'little'))
    require(8 * len(out) == width * len(matrix), 'matrix framing mismatch')
    return bytes(out)


def challenge_poly(seed):
    size = 256
    while True:
        raw = shake(seed, size)
        signs = int.from_bytes(raw[:8], 'little')
        cursor = 8
        c = [0] * N
        for i in range(N - 39, N):
            while cursor < size and raw[cursor] > i:
                cursor += 1
            if cursor == size:
                break
            j = raw[cursor]
            cursor += 1
            c[i] = c[j]
            c[j] = 1 - 2 * (signs & 1)
            signs >>= 1
        else:
            return c
        size *= 2


def hints(sig):
    raw = sig[-84:]
    start = 0
    rows = []
    for stop in raw[80:]:
        require(start <= stop <= 80, 'invalid stock hint count')
        positions = list(raw[start:stop])
        require(positions == sorted(set(positions)), 'invalid stock hint order')
        rows.append(set(positions))
        start = stop
    require(not any(raw[start:80]), 'invalid hint padding')
    return rows


def reconstructed_w1(product, sig, t1hat):
    chat = transform(challenge_poly(sig[:32]))
    packed = bytearray()
    for row, hint in enumerate(hints(sig)):
        delta = [(product[row*N+i] - chat[i]*t1hat[row][i]) % Q for i in range(N)]
        encoded = 0
        for i, value in enumerate(transform(delta, inverse=True)):
            hi = (value + GAMMA2 - 1) // (2 * GAMMA2)
            low = value - hi * 2 * GAMMA2
            if hi == 44:
                hi, low = 0, value - Q
            if i in hint:
                hi = (hi + (1 if low > 0 else -1)) % 44
            encoded |= hi << (6*i)
        packed.extend(encoded.to_bytes(192, 'little'))
    return bytes(packed)


def words(values):
    return (ct.c_uint32 * len(values))(*values)


def build(directory):
    source = directory / 'matrix.cpp'
    lib = directory / 'matrix.so'
    source.write_text(NATIVE, encoding='utf-8')
    flags = ['-std=c++17', '-O3', '-march=native', '-fPIC', '-shared']
    subprocess.run(['g++', *flags, str(source), '-o', str(lib)], check=True)
    product = ct.CDLL(str(lib)).product
    product.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p, ct.c_void_p, ct.c_uint]
    product.restype = ct.c_int
    return product, flags


def layout_buffers(matrix):
    records = [encode(matrix, w) for w in (32, 24, 23)]
    return [(ct.c_ubyte * len(raw)).from_buffer_copy(raw) for raw in records]


def evaluate(product, layout, cache, z, out, count):
    rc = product((32, 24, 23)[layout], cache, z, out, count)
    require(rc == 0, 'unknown native layout')


def check_boundaries(product):
    edges = (0, 1, 65535, 65536, (1 << 22) - 1, 1 << 22, Q-2, Q-1)
    matrix = [edges[(i + i//8) % 8] for i in range(4096)]
    z = [edges[(i + i//256) % 8] for i in range(1024)]
    expected = [sum(matrix[(row*4+c)*N+j] * z[c*N+j] for c in range(4)) % Q for row in range(4) for j in range(N)]
    for layout, cache in enumerate(layout_buffers(matrix)):
        out = words([0]*1024)
        evaluate(product, layout, cache, words(z), out, 1)
        require(list(out) == expected, 'native boundary-vector product differs from Python')


def one_key(index, product):
    fixtures, transformed = [], []
    with oqs.Signature('ML-DSA-44') as signer, oqs.Signature('ML-DSA-44') as verifier:
        pk = signer.generate_keypair()
        require(len(pk) == 1312, 'unexpected public key size')
        tr = shake(pk, 64)
        for payment in range(16):
            msg = hashlib.sha256(b'Sitoshi/packed-matrix/payment/v1' + bytes((index, payment))).digest()
            sig = signer.sign(msg)
            require(len(sig) == 2420 and verifier.verify(msg, sig, pk), 'stock positive control failed')
            require(not verifier.verify(msg + b'!', sig, pk), 'stock changed-message control failed')
            fixtures.append((shake(tr + bytes(2) + msg, 64), sig))
            for col in range(4):
                zs = fields(sig[32+576*col:32+576*(col+1)], 18, N)
                transformed.extend(transform([(1 << 17) - v for v in zs]))
    matrix = expand_matrix(pk[:32])
    caches = layout_buffers(matrix)
    t1hat = [transform([v << 13 for v in fields(pk[32+320*r:32+320*(r+1)], 10, N)]) for r in range(4)]
    z = words(transformed)
    out = words([0]*len(z))
    baseline = None
    for layout, cache in enumerate(caches):
        evaluate(product, layout, cache, z, out, len(fixtures))
        actual = list(out)
        if baseline is None:
            baseline = actual
        else:
            require(actual == baseline, 'native matrix products disagree')
        for p, (mu, sig) in enumerate(fixtures):
            packed = reconstructed_w1(actual[p*1024:(p+1)*1024], sig, t1hat)
            require(shake(mu + packed, 32) == sig[:32], 'reconstructed challenge differs from stock signature')
    samples = []
    for count in (1, 4, 16):
        calls = 128 // count
        for order in itertools.permutations(range(3)):
            for layout in order:
                cache = caches[layout]
                evaluate(product, layout, cache, z, out, count)
                start = time.thread_time_ns()
                for _ in range(calls):
                    evaluate(product, layout, cache, z, out, count)
                elapsed = time.thread_time_ns() - start
                samples.append(dict(count=count, calls=calls, order=[LAYOUTS[k] for k in order], layout=LAYOUTS[layout], thread_ns=elapsed))
    return dict(public_key_sha256=hashlib.sha256(pk).hexdigest(), signatures=len(fixtures), challenge_checks=len(fixtures)*len(caches), retained_matrix_bytes=dict(zip(LAYOUTS, map(ct.sizeof, caches))), samples=samples)


def summarize(keys):
    report = {}
    for count in (1, 4, 16):
        by_layout = {}
        for layout in LAYOUTS:
            rows = [s for key in keys for s in key['samples'] if s['count'] == count and s['layout'] == layout]
            ns = [s['thread_ns'] / (s['calls']*count) for s in rows]
            by_layout[layout] = dict(rounds=len(ns), median_ns_per_payment=statistics.median(ns))
        for layout in LAYOUTS[1:]:
            ratios = []
            for key in keys:
                paired = {}
                for s in key['samples']:
                    if s['count'] == count:
                        paired.setdefault(tuple(s['order']), {})[s['layout']] = s['thread_ns']
                ratios.extend(v[layout] / v['word32'] for v in paired.values())
            by_layout[layout]['median_paired_time_over_word32'] = statistics.median(ratios)
            by_layout[layout]['faster_pairs'] = sum(r < 1 for r in ratios)
        report[str(count)] = by_layout
    return report


def main():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    require(os.sched_getaffinity(0) == {core}, 'CPU pin failed')
    probe = [(i*i-7*i) % Q for i in range(N)]
    require(transform(transform(probe), inverse=True) == probe, 'NTT round trip failed')
    with tempfile.TemporaryDirectory() as temp:
        product, flags = build(Path(temp))
        check_boundaries(product)
        keys = [one_key(i, product) for i in range(4)]
    counts = keys[0]['retained_matrix_bytes']
    require(all(k['retained_matrix_bytes'] == counts for k in keys), 'inconsistent layout length')
    require(len({k['public_key_sha256'] for k in keys}) == len(keys), 'duplicate fixture key')
    report = dict(status='PASS', schema=1, suite='ML-DSA-44', comparison='SIT-BIP-0002 transaction-scoped shared public key', machine=platform.machine(), cpu=core, python=sys.version.split()[0], liboqs=oqs.oqs_version(), compiler=subprocess.check_output(['g++', '--version'], text=True).splitlines()[0], flags=flags, benchmark_source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), keys=keys, summary=summarize(keys), scope='Retained matrix payload only. Preparation holds additional buffers. Warm one-core times include the native NTT-domain matrix-vector product and Python call overhead. Key expansion, response transforms, challenge reconstruction, allocation and stock verification are outside the timed loop. The harness preallocates fixture inputs and outputs. No whole-node RAM, full verification latency, cross-CPU qualification or consensus price is inferred.')
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, delete=False, encoding='utf-8') as f:
        staged = Path(f.name)
    try:
        staged.write_text(json.dumps(report, indent=2, allow_nan=False) + '\n', encoding='utf-8')
        require(json.loads(staged.read_text(encoding='utf-8')) == report, 'dataset round trip failed')
        os.replace(staged, DATA)
    finally:
        staged.unlink(missing_ok=True)
    print(json.dumps(dict(status='PASS', dataset=str(DATA.relative_to(ROOT)), retained_matrix_bytes=counts, stock_signatures=sum(k['signatures'] for k in keys), challenge_checks=sum(k['challenge_checks'] for k in keys), one_core_product=report['summary'])))


if __name__ == '__main__':
    main()
