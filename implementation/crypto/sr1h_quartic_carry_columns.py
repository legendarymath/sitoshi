"""Check and benchmark alternative column equations for SIT-BIP-0501 R9.7.

For k unit inputs, let C be the incoming carry and H the claimed outgoing
carry. Both use w = ceil(log2(k)) bits. The low sum bit L is free XOR.
Write S = 2*H + L. Peel off the last input x. Check the bits of S-C-x
against the population count of the other k-1 inputs. Binary subtraction
starts with borrow x. Each borrow step increases polynomial degree by at
most one. The remaining population count is at most seven, so its only
nonconstant bit polynomials have degrees 1, 2 and 4 (Lucas's theorem).

Subtraction is modulo 2**(w+1). This gives exact column equality because
both S and C + sum(inputs) lie in [0, 2**(w+1)-1], even when every bit of
C is set. Bit zero agrees by construction. No borrow is a witness wire.

The native kernels evaluate residuals on normalized GF(2^128) points.
Changing the equations requires the prover and verifier to agree on the
new polynomial schedule. This program does not implement that protocol.
"""
import ctypes
import hashlib
import json
import os
import platform
import random
import statistics
import subprocess
import tempfile
import time
from pathlib import Path


class Circuit:
    def __init__(self, inputs):
        self.inputs = inputs
        self.start = 2 + inputs
        self.ops = []
        self.memo = {}
        self.degree = [0, 0] + [1] * inputs

    def gate(self, op, a, b):
        a, b = sorted((a, b))
        if op == 'add':
            if a == b:
                return 0
            if a == 0:
                return b
        else:
            if a == 0:
                return 0
            if a == 1:
                return b
        key = (op, a, b)
        if key not in self.memo:
            self.memo[key] = self.start + len(self.ops)
            self.ops.append(key)
            da, db = self.degree[a], self.degree[b]
            self.degree.append(max(da, db) if op == 'add' else da + db)
        return self.memo[key]

    def add(self, a, b):
        return self.gate('add', a, b)

    def mul(self, a, b):
        return self.gate('mul', a, b)

    def coefficients(self, factors, limit):
        coeff = [1] + [0] * limit
        for value, weight in factors:
            for j in range(limit, weight - 1, -1):
                coeff[j] = self.add(coeff[j], self.mul(value, coeff[j - weight]))
        return coeff

    def evaluate(self, values, one, multiply):
        wires = [0, one, *values]
        for op, a, b in self.ops:
            wires.append(wires[a] ^ wires[b] if op == 'add' else multiply(wires[a], wires[b]))
        return [wires[i] for i in self.outputs]


def build(k, method):
    w = (k - 1).bit_length()
    c = Circuit(k + 2*w)
    xs = list(range(2, 2+k))
    cin = list(range(2+k, 2+k+w))
    high = list(range(2+k+w, 2+k+2*w))
    if method == 'lucas':
        factors = [(x, 1) for x in xs] + [(x, 1 << j) for j, x in enumerate(cin)]
        table = c.coefficients(factors, 1 << w)
        c.outputs = [c.add(h, table[2 << j]) for j, h in enumerate(high)]
        return c
    if method != 'borrow':
        raise ValueError(method)
    low = cin[0]
    for x in xs:
        low = c.add(low, x)
    pop = c.coefficients([(x, 1) for x in xs[:-1]], min(4, 1 << w))
    borrow = xs[-1]
    residuals = []
    for j, s in enumerate([low, *high]):
        z = cin[j] if j < w else 0
        if j:
            target = pop[1 << j] if (1 << j) < len(pop) else 0
            residuals.append(c.add(target, c.add(s, c.add(z, borrow))))
        if j < w:
            complement = c.add(1, s)
            borrow = c.add(c.mul(complement, z), c.mul(c.add(complement, z), borrow))
    c.outputs = residuals
    return c


def exhaustive(k, circuits):
    w = (k - 1).bit_length()
    n = k + 2*w
    count = 1 << n
    full = (1 << count) - 1
    # Each bit position is one complete wire assignment. Input zero is LSB.
    columns = []
    for j in range(n):
        half = 1 << j
        stripe = ((1 << half) - 1) << half
        columns.append(stripe * (full // ((1 << (2*half)) - 1)))
    expected = 0
    mask = (1 << w) - 1
    for row in range(count):
        units = (row & ((1 << k) - 1)).bit_count()
        incoming = (row >> k) & mask
        claimed = row >> (k+w)
        if claimed == (incoming + units) // 2:
            expected |= 1 << row
    for name, circuit in circuits.items():
        bad = 0
        for residual in circuit.evaluate(columns, full, int.__and__):
            bad |= residual
        if (full ^ bad) != expected:
            raise AssertionError((k, name, 'column acceptance mismatch'))
    assert expected.bit_count() == 1 << (k+w)
    return {'assignments': count, 'accepted': expected.bit_count()}


MASK = (1 << 128) - 1


def gf_mul(a, b):
    value = 0
    while b:
        if b & 1:
            value ^= a
        b >>= 1
        a = ((a << 1) & MASK) ^ (0x87 if a >> 127 else 0)
    return value


NATIVE = r'''#include <immintrin.h>
#include <cstddef>
using F = __m128i;
static inline F add(F a,F b){return _mm_xor_si128(a,b);}
// Polynomial basis, little-endian, X^128 = X^7 + X^2 + X + 1.
static inline F mul(F a,F b){
    F lo = _mm_clmulepi64_si128(a,b,0x00);
    F hi = _mm_clmulepi64_si128(a,b,0x11);
    F cross = add(_mm_clmulepi64_si128(a,b,0x01),_mm_clmulepi64_si128(a,b,0x10));
    lo = add(lo,_mm_slli_si128(cross,8));
    hi = add(hi,_mm_srli_si128(cross,8));
    F modulus = _mm_set_epi64x(0,0x87);
    F fold0 = _mm_clmulepi64_si128(hi,modulus,0x00);
    F fold1 = _mm_clmulepi64_si128(hi,modulus,0x01);
    F spill = _mm_clmulepi64_si128(_mm_srli_si128(fold1,8),modulus,0x00);
    return add(add(lo,fold0),add(_mm_slli_si128(fold1,8),spill));
}
'''


def native_function(name, c):
    live = set(c.outputs)
    for i in reversed(range(len(c.ops))):
        if c.start + i in live:
            _, a, b = c.ops[i]
            live.update((a, b))
    lines = [f'extern "C" void {name}(const unsigned char* p,unsigned char* out,size_t n){{',
             'for(size_t row=0;row<n;++row){', 'F v0=_mm_setzero_si128();', 'F v1=_mm_set_epi64x(0,1);']
    for i in range(c.inputs):
        if 2+i in live:
            lines.append(f'F v{2+i}=_mm_loadu_si128((const F*)(p+{16*i}));')
    for i, (op, a, b) in enumerate(c.ops, c.start):
        if i in live:
            lines.append(f'F v{i}={op}(v{a},v{b});')
    for j, node in enumerate(c.outputs):
        lines.append(f'_mm_storeu_si128((F*)(out+{16*j}),v{node});')
    lines.extend([f'p+={16*c.inputs}; out+={16*len(c.outputs)};', '}', '}'])
    return '\n'.join(lines)


def time_pair(lib, k, pair, rng):
    rows = 4096
    lengths = (pair['lucas'].inputs, len(pair['lucas'].outputs))
    n_in, n_out = lengths
    raw = rng.randbytes(16*n_in*rows)
    source = ctypes.create_string_buffer(raw)
    targets = {name: ctypes.create_string_buffer(16*n_out*rows) for name in pair}
    functions = {}
    for name, circuit in pair.items():
        fn = getattr(lib, f'{name}_{k}')
        fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t]
        fn.restype = None
        functions[name] = fn
        fn(source, targets[name], rows)
        result = targets[name].raw
        for row in (0, 1, 3, 7, 29, 127, 509, rows-1):
            start = 16*n_in*row
            points = [int.from_bytes(raw[start+16*j:start+16*(j+1)], 'little') for j in range(n_in)]
            expected = b''.join(v.to_bytes(16, 'little') for v in circuit.evaluate(points, 1, gf_mul))
            if result[16*n_out*row:16*n_out*(row+1)] != expected:
                raise AssertionError((name, k, row, 'native GF128 mismatch'))
    samples = {name: [] for name in pair}
    for trial in range(8):
        order = ('lucas', 'borrow') if trial % 2 == 0 else ('borrow', 'lucas')
        for name in order:
            fn, dest = functions[name], targets[name]
            before = time.thread_time_ns()
            fn(source, dest, rows)
            samples[name].append(time.thread_time_ns() - before)
    ratios = [b/a for a, b in zip(samples['lucas'], samples['borrow'])]
    return {'rows_per_call': rows, 'cpu_ns': samples,
            'median_ns_per_column': {n: statistics.median(t)/rows for n,t in samples.items()},
            'median_paired_borrow_over_lucas': statistics.median(ratios)}


def main():
    rng = random.Random(0x501974)
    methods = ('lucas', 'borrow')
    circuits = {k: {name: build(k, name) for name in methods} for k in range(2, 9)}
    panels = {}
    for k, pair in circuits.items():
        row = exhaustive(k, pair)
        row['degree_upper_bounds_by_output_bit'] = {n: [c.degree[i] for i in c.outputs] for n, c in pair.items()}
        assert max(row['degree_upper_bounds_by_output_bit']['borrow']) <= 4
        panels[k] = row
    assert max(circuits[8]['lucas'].degree[i] for i in circuits[8]['lucas'].outputs) == 8
    flags = ['-O3', '-std=c++11', '-msse2', '-mpclmul', '-shared', '-fPIC']
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    if 'pclmulqdq' not in Path('/proc/cpuinfo').read_text().split():
        raise RuntimeError('this benchmark needs x86 PCLMULQDQ')
    source = NATIVE + '\n'.join(native_function(f'{name}_{k}', c) for k, pair in circuits.items() for name,c in pair.items())
    with tempfile.TemporaryDirectory() as directory:
        cpp = Path(directory) / 'columns.cpp'
        so = Path(directory) / 'columns.so'
        cpp.write_text(source)
        subprocess.run(['g++', *flags, str(cpp), '-o', str(so)], check=True)
        lib = ctypes.CDLL(str(so))
        for k, pair in circuits.items():
            panels[k].update(time_pair(lib, k, pair, rng))
    print(json.dumps({'status': 'PASS', 'panels': panels, 'cpu': cpu, 'arch': platform.machine(),
                      'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
                      'flags': flags, 'native_source_sha256': hashlib.sha256(source.encode()).hexdigest(),
                      'serialized_proof_bytes': None, 'complete_verify_ms': None,
                      'scope': 'Column relation on Boolean witness wires. Timings cover resident normalized field inputs and all residual stores. No transcript, challenge normalization, degree homogenization, VOLE reconstruction, payment binding or whole-HMAC weighting is timed.'}, sort_keys=True))


if __name__ == '__main__':
    main()
