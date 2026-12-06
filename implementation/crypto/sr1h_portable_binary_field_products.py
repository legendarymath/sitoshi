"""Measure the product component of the SR-1 portable receiver on public fixtures.

Both kernels implement GF(2)[x]/(x^128 + x^7 + x^2 + x + 1), with bit i
representing x^i. Every product is materialized and compared. The panel omits
proof decoding, transcript hashing, and the rest of a quadratic check. Its
ratio compares the two kernels here. It does not qualify an SR-1 charge.
"""
import ctypes as ct
import hashlib
import json
import os
import platform
import random
import re
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path


CHECKS = 225_089
PRODUCTS = 4 * CHECKS
ROUNDS = 12
SEED = 1968
MODULUS = (1 << 128) | 0x87
MASK = (1 << 64) - 1

C_SOURCE = r'''
#include <stdint.h>
#include <stddef.h>

typedef struct { uint64_t lo, hi; } field;
typedef struct { field a, b; } operands;

static inline field add(field a, field b) {
    return (field){a.lo ^ b.lo, a.hi ^ b.hi};
}

static inline field serial_product(field a, field b) {
    field out = {0, 0};
    for (unsigned i = 0; i < 128; ++i) {
        uint64_t select = UINT64_C(0) - (b.lo & 1);
        out.lo ^= select & a.lo;
        out.hi ^= select & a.hi;
        uint64_t feedback = UINT64_C(0) - (a.hi >> 63);
        a.hi = (a.hi << 1) | (a.lo >> 63);
        a.lo = (a.lo << 1) ^ (feedback & UINT64_C(0x87));
        b.lo = (b.lo >> 1) | (b.hi << 63);
        b.hi >>= 1;
    }
    return out;
}

/* Each group contains eight bits in positions four apart. An ordinary
   product accumulates at most eight contributions at each occupied
   position. Four bits suffice for that count. Its low bit is the desired
   GF(2) coefficient. Mask after multiplication to retain those low bits. */
static inline uint64_t binary32(uint32_t a, uint32_t b) {
    uint64_t left[4], right[4];
    for (unsigned i = 0; i < 4; ++i) {
        uint32_t mask = UINT32_C(0x11111111) << i;
        left[i] = a & mask;
        right[i] = b & mask;
    }
    uint64_t result = 0;
    for (unsigned lane = 0; lane < 4; ++lane) {
        uint64_t partial = 0;
        for (unsigned i = 0; i < 4; ++i)
            partial ^= left[i] * right[(lane + 4 - i) & 3];
        result |= partial & (UINT64_C(0x1111111111111111) << lane);
    }
    return result;
}

static inline field binary64(uint64_t a, uint64_t b) {
    uint32_t al = (uint32_t)a, ah = (uint32_t)(a >> 32);
    uint32_t bl = (uint32_t)b, bh = (uint32_t)(b >> 32);
    uint64_t low = binary32(al, bl), high = binary32(ah, bh);
    uint64_t middle = binary32(al ^ ah, bl ^ bh) ^ low ^ high;
    return (field){low ^ (middle << 32), high ^ (middle >> 32)};
}

static inline field packed_product(field a, field b) {
    field low = binary64(a.lo, b.lo), high = binary64(a.hi, b.hi);
    field middle = binary64(a.lo ^ a.hi, b.lo ^ b.hi);
    middle = add(middle, add(low, high));
    low.hi ^= middle.lo;
    high.lo ^= middle.hi;
    /* Replace x^128 by 1+x+x^2+x^7. Fold once more for the at most
       seven bits crossing the upper boundary during the first fold. */
    uint64_t h = high.hi, l = high.lo;
    uint64_t tail = (h >> 63) ^ (h >> 62) ^ (h >> 57);
    low.lo ^= l ^ (l << 1) ^ (l << 2) ^ (l << 7);
    low.hi ^= h ^ (h << 1) ^ (h << 2) ^ (h << 7);
    low.hi ^= (l >> 63) ^ (l >> 62) ^ (l >> 57);
    low.lo ^= tail ^ (tail << 1) ^ (tail << 2) ^ (tail << 7);
    return low;
}

void serial(const operands *in, field *out, size_t n) {
    for (size_t i = 0; i < n; ++i) out[i] = serial_product(in[i].a, in[i].b);
}
void packed(const operands *in, field *out, size_t n) {
    for (size_t i = 0; i < n; ++i) out[i] = packed_product(in[i].a, in[i].b);
}
'''


class Field(ct.Structure):
    _fields_ = [('lo', ct.c_uint64), ('hi', ct.c_uint64)]

    @classmethod
    def encode(cls, value):
        return cls(value & MASK, value >> 64)

    def value(self):
        return self.lo | (self.hi << 64)


class Pair(ct.Structure):
    _fields_ = [('a', Field), ('b', Field)]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def oracle(a, b):
    product = 0
    while b:
        bit = b & -b
        product ^= a << (bit.bit_length() - 1)
        b ^= bit
    while product.bit_length() > 128:
        product ^= MODULUS << (product.bit_length() - 129)
    return product


def build(directory):
    arch = platform.machine().lower()
    targets = {'x86_64': '-march=x86-64', 'aarch64': '-march=armv8-a'}
    require(arch in targets, f'unqualified compiler target {arch}')
    source = directory / 'products.c'
    library = directory / 'products.so'
    source.write_text(C_SOURCE, encoding='ascii')
    flags = ['-std=c11', '-O3', targets[arch], '-mgeneral-regs-only',
             '-fno-tree-vectorize', '-ffreestanding', '-fno-stack-protector',
             '-fPIC', '-shared', '-nostdlib', '-Wl,-z,defs']
    subprocess.run(['gcc', *flags, str(source), '-o', str(library)], check=True)
    disassembly = subprocess.check_output(['objdump', '-d', str(library)], text=True)
    require(re.search(r'\b(?:v?pclmul\w*|pmull2?)\b', disassembly, re.I) is None,
            'disassembly contains a carryless-multiply instruction')
    require(not subprocess.check_output(['nm', '-u', str(library)], text=True).strip(),
            'unexpected external routine in arithmetic kernel')
    native = ct.CDLL(str(library))
    for name in ('serial', 'packed'):
        fn = getattr(native, name)
        fn.argtypes = [ct.POINTER(Pair), ct.POINTER(Field), ct.c_size_t]
        fn.restype = None
    return native, flags, hashlib.sha256(library.read_bytes()).hexdigest()


def check_oracle(native):
    rng = random.Random(SEED + 1)
    edges = [0, 1, 1 << 63, 1 << 64, 1 << 127, (1 << 128) - 1,
             int('f0' * 16, 16), int('aa' * 16, 16), int('11' * 16, 16)]
    vectors = [(1 << i, 1 << j) for i in range(128) for j in range(128)]
    vectors.extend((a, b) for a in edges for b in edges)
    vectors.extend((rng.getrandbits(128), rng.getrandbits(128)) for _ in range(2048))
    count = len(vectors)
    inputs = (Pair * count)(*(Pair(Field.encode(a), Field.encode(b)) for a, b in vectors))
    expected = [oracle(a, b) for a, b in vectors]
    for name in ('serial', 'packed'):
        out = (Field * count)()
        getattr(native, name)(inputs, out, count)
        for i, value in enumerate(expected):
            require(out[i].value() == value, f'{name} failed oracle vector {i}')
    return count


def main():
    require(sys.byteorder == 'little' and ct.sizeof(Field) == 16 and ct.sizeof(Pair) == 32,
            'unexpected fixture representation')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as scratch:
        native, flags, binary_hash = build(Path(scratch))
        vectors = check_oracle(native)
        raw = random.Random(SEED).randbytes(ct.sizeof(Pair) * PRODUCTS)
        input_hash = hashlib.sha256(raw).hexdigest()
        inputs = (Pair * PRODUCTS).from_buffer_copy(raw)
        del raw
        outputs = {name: (Field * PRODUCTS)() for name in ('serial', 'packed')}
        # Warm both code paths and fault in every output page outside timing.
        for name, out in outputs.items():
            getattr(native, name)(inputs, out, PRODUCTS)
        expected = bytes(outputs['serial'])
        require(bytes(outputs['packed']) == expected, 'full warmup product streams differ')
        rounds = []
        for i in range(ROUNDS):
            order = ('serial', 'packed') if i % 2 == 0 else ('packed', 'serial')
            record = {}
            for name in order:
                fn, out = getattr(native, name), outputs[name]
                # Poison the destination so a missing write fails comparison.
                ct.memset(ct.addressof(out), 0xa5, ct.sizeof(out))
                start = time.thread_time_ns()
                fn(inputs, out, PRODUCTS)
                record[name] = time.thread_time_ns() - start
                require(bytes(out) == expected, f'{name} output mismatch in round {i}')
            rounds.append(record)
        med_ms = {name: statistics.median(row[name] for row in rounds) / 1e6 for name in outputs}
        ratios = [row['packed'] / row['serial'] for row in rounds]
        print(json.dumps({'status': 'PASS', 'arch': platform.machine(), 'cpu': cpu,
            'compiler': subprocess.check_output(['gcc', '-dumpfullversion'], text=True).strip(),
            'flags': flags, 'source_sha256': hashlib.sha256(C_SOURCE.encode('ascii')).hexdigest(),
            'binary_sha256': binary_hash, 'fixture_sha256': input_hash,
            'result_sha256': hashlib.sha256(expected).hexdigest(), 'oracle_vectors': vectors,
            'field_products_per_round': PRODUCTS, 'rounds_thread_ns': rounds,
            'median_thread_ms': med_ms, 'median_paired_packed_over_serial': statistics.median(ratios),
            'packed_faster_pairs': sum(r < 1 for r in ratios),
            'scope': 'Independent public field products including operand loads and result stores. Full SR-1 receiver qualification remains with the R9.26 harness.'}, sort_keys=True))


if __name__ == '__main__':
    main()
