"""Measure the SR-1H handoff from bit-packed columns to GF(2^128) keys.

Column c supplies coefficient c of each field element. Witness bit r occupies
bit r % 8 of byte r // 8 in a column. Each output element is 16 little-endian
bytes. In the correction experiment, a selected column is XORed with its tree's
correction. Inputs and challenge masks are synthetic and resident in memory.
"""
import ctypes
import hashlib
import itertools
import json
import os
import platform
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import numpy as np


WIDTH = 195590
COLUMNS = 128
MODES = ('transpose_corrected', 'correct_then_transpose', 'correct_during_transpose')
DEST = Path(__file__).resolve().parents[2] / 'benchmarks' / 'sr1h_corrected_columns_to_field_keys.json'

NATIVE = r'''
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>

// Swap the off-diagonal bit groups of an 8 by 8 tile, in three stages.
static inline uint64_t transpose8(uint64_t x) {
    uint64_t t = (x ^ (x >> 7)) & UINT64_C(0x00aa00aa00aa00aa);
    x ^= t ^ (t << 7);
    t = (x ^ (x >> 14)) & UINT64_C(0x0000cccc0000cccc);
    x ^= t ^ (t << 14);
    t = (x ^ (x >> 28)) & UINT64_C(0x00000000f0f0f0f0);
    return x ^ t ^ (t << 28);
}

template<bool Fuse>
static void emit_keys(const uint8_t* columns, const uint8_t* const* corrections,
                      size_t width, uint8_t* out) {
    const size_t stride = (width + 7) / 8;
    for (size_t pos = 0; pos < stride; ++pos) {
        const size_t live = std::min<size_t>(8, width - 8 * pos);
        for (unsigned group = 0; group < 16; ++group) {
            uint64_t tile = 0;
            for (unsigned lane = 0; lane < 8; ++lane) {
                unsigned column = 8 * group + lane;
                uint8_t b = columns[column * stride + pos];
                if (Fuse) b ^= corrections[column][pos];
                tile |= uint64_t(b) << (8 * lane);
            }
            tile = transpose8(tile);
            for (size_t bit = 0; bit < live; ++bit)
                out[(8 * pos + bit) * 16 + group] = uint8_t(tile >> (8 * bit));
        }
    }
}

extern "C" int convert(unsigned mode, unsigned trees, size_t width,
                       const uint8_t* input, const uint8_t* corrections,
                       const uint8_t* mask, const uint8_t* zero,
                       uint8_t* scratch, uint8_t* out) {
    if ((trees != 15 && trees != 16) || !width || mode > 2) return 1;
    if (mode == 0) {
        emit_keys<false>(input, nullptr, width, out);
        return 0;
    }
    const size_t stride = (width + 7) / 8;
    const uint8_t* by_column[128];
    unsigned column = 0;
    for (unsigned tree = 0; tree < trees; ++tree) {
        const unsigned depth = 128 / trees + unsigned(tree < 128 % trees);
        for (unsigned level = 0; level < depth; ++level, ++column) {
            const bool selected = (mask[column / 8] >> (column % 8)) & 1;
            const uint8_t* corr = corrections + tree * stride;
            by_column[column] = selected ? corr : zero;
            if (mode == 1) {
                uint8_t* dst = scratch + column * stride;
                const uint8_t* src = input + column * stride;
                if (selected) {
                    for (size_t i = 0; i < stride; ++i) dst[i] = src[i] ^ corr[i];
                } else {
                    std::memcpy(dst, src, stride);
                }
            }
        }
    }
    if (mode == 1) emit_keys<false>(scratch, nullptr, width, out);
    else emit_keys<true>(input, by_column, width, out);
    return 0;
}
'''


def digest(data):
    return hashlib.sha256(data).hexdigest()


def stream(label, shape):
    size = int(np.prod(shape))
    data = hashlib.shake_256(label.encode('ascii')).digest(size)
    return np.frombuffer(data, dtype=np.uint8).copy().reshape(shape)


def fixture(trees, width, label, mask=None):
    stride = (width + 7) // 8
    raw = stream(label + '/columns', (COLUMNS, stride))
    corr = stream(label + '/corrections', (trees, stride))
    if mask is None:
        mask = stream(label + '/mask', (16,))
    tail = (1 << (1 + (width - 1) % 8)) - 1
    raw[:, -1] &= tail
    corr[:, -1] &= tail
    depths = [len(range(t, COLUMNS, trees)) for t in range(trees)]
    owners = np.repeat(np.arange(trees), depths)
    selected = np.unpackbits(mask, bitorder='little').astype(bool)
    corrected = raw.copy()
    corrected[selected] ^= corr[owners[selected]]
    # Independent unpack/transpose/pack oracle. Padding never becomes a key.
    bits = np.unpackbits(corrected, axis=1, bitorder='little')[:, :width]
    expected = np.packbits(bits.T, axis=1, bitorder='little').tobytes(order='C')
    return raw, corr, mask, corrected, expected


def bind(lib, trees, width, data):
    raw, corr, mask, corrected, expected = data
    zero = np.zeros(raw.shape[1], dtype=np.uint8)
    scratch = np.empty_like(raw)
    guard = 64
    storage = np.full(len(expected) + 2 * guard, 0xa5, dtype=np.uint8)
    output = storage[guard:-guard]
    def call(mode):
        source = corrected if mode == 0 else raw
        return lib.convert(mode, trees, width, source.ctypes.data, corr.ctypes.data,
                           mask.ctypes.data, zero.ctypes.data, scratch.ctypes.data,
                           output.ctypes.data)
    def check():
        if output.tobytes() != expected:
            raise ValueError('field-element bytes disagree with the independent oracle')
        if np.any(storage[:guard] != 0xa5) or np.any(storage[-guard:] != 0xa5):
            raise ValueError('native output crossed its boundary')
    return call, check, output


def controls(lib):
    count = 0
    for trees, width in itertools.product((15, 16), (1, 7, 8, 9, 63, 64, 65)):
        for mask_byte in (0x00, 0xff, 0x81):
            data = fixture(trees, width, f'control/{trees}/{width}', np.full(16, mask_byte, np.uint8))
            call, check, output = bind(lib, trees, width, data)
            for mode in range(3):
                output[:] = np.bitwise_not(np.frombuffer(data[-1], dtype=np.uint8))
                if call(mode):
                    raise ValueError('valid control rejected')
                check()
                count += 1
    # A hand-built basis vector checks both endianness conventions independently.
    width = 9
    raw = np.zeros((128, 2), np.uint8)
    raw[0, 0], raw[127, 1] = 1, 1
    expected = bytearray(16 * width)
    expected[0], expected[-1] = 1, 128
    data = (raw, np.zeros((16, 2), np.uint8), np.zeros(16, np.uint8), raw.copy(), bytes(expected))
    call, check, output = bind(lib, 16, width, data)
    for mode in range(3):
        output.fill(0xff)
        if call(mode):
            raise ValueError('basis vector rejected')
        check()
        count += 1
    return count


def benchmark(lib, trees, index):
    label = f'sitoshi/sr1h/column-handoff/v1/{trees}/{index}'
    data = fixture(trees, WIDTH, label)
    call, check, output = bind(lib, trees, WIDTH, data)
    for mode in range(3):
        if call(mode):
            raise ValueError('warmup rejected')
        check()
    orders = list(itertools.permutations(range(3)))
    trials = []
    for trial in range(12):
        order = orders[(trial + index) % len(orders)]
        times = {}
        for mode in order:
            output.fill((trial + mode) & 255)
            start = time.thread_time_ns()
            status = call(mode)
            elapsed = time.thread_time_ns() - start
            if status or elapsed <= 0:
                raise ValueError('invalid native trial')
            check()
            times[MODES[mode]] = elapsed
        trials.append({'order': [MODES[m] for m in order], 'thread_cpu_ns': times})
    samples = [r['thread_cpu_ns'] for r in trials]
    ratios = [s[MODES[2]] / s[MODES[1]] for s in samples]
    return {'trees': trees, 'fixture': label, 'challenge_mask_hex': data[2].tobytes().hex(),
            'selected_columns': int(np.unpackbits(data[2]).sum()),
            'field_keys_sha256': digest(data[-1]), 'trials': trials,
            'median_thread_cpu_ms': {m: statistics.median(s[m] for s in samples) / 1e6 for m in MODES},
            'median_paired_fused_over_staged': statistics.median(ratios),
            'fused_faster_pairs': sum(r < 1 for r in ratios)}


def publish(report):
    DEST.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DEST.parent, delete=False) as f:
        tmp = Path(f.name)
    try:
        tmp.write_text(json.dumps(report, indent=2, allow_nan=False) + '\n', encoding='utf-8')
        if json.loads(tmp.read_text(encoding='utf-8')) != report:
            raise ValueError('dataset failed round trip')
        os.replace(tmp, DEST)
    finally:
        if tmp.exists():
            tmp.unlink()


def main():
    permitted = os.sched_getaffinity(0)
    cpu = min(permitted)
    os.sched_setaffinity(0, {cpu})
    if os.sched_getaffinity(0) != {cpu}:
        raise RuntimeError('could not pin benchmark thread')
    flags = ['-std=c++11', '-O3', '-march=native', '-shared', '-fPIC']
    with tempfile.TemporaryDirectory(prefix='sr1h-column-') as work:
        src = Path(work) / 'handoff.cpp'
        so = Path(work) / 'handoff.so'
        src.write_text(NATIVE, encoding='ascii')
        subprocess.run(['g++', *flags, str(src), '-o', str(so)], check=True)
        lib = ctypes.CDLL(str(so))
        lib.convert.argtypes = [ctypes.c_uint, ctypes.c_uint, ctypes.c_size_t] + [ctypes.c_void_p] * 6
        lib.convert.restype = ctypes.c_int
        checks = controls(lib)
        panels = [benchmark(lib, trees, i) for i in range(3) for trees in (15, 16)]
    report = {'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
              'witness_bits': WIDTH, 'columns': COLUMNS, 'field_key_bytes': WIDTH * 16,
              'bytes_in_staged_intermediate': COLUMNS * ((WIDTH + 7) // 8),
              'controls_passed': checks, 'panels': panels, 'cpu_affinity': [cpu],
              'platform': platform.platform(), 'numpy_version': np.__version__,
              'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
              'compiler_flags': flags, 'source_sha256': digest(Path(__file__).read_bytes()),
              'scope': 'Resident synthetic columns, tree corrections and mask. Timings include the Python/native call and output stores. Buffer allocation, oracle checks, seed opening, leaf expansion, Fiat-Shamir, gate evaluation and payment verification are outside timing. Only transpose_corrected starts at the corrected-column boundary of Turn 1759. No cross-run CPU totals are inferred.',
              'complete_payment_proof_bytes': None, 'complete_payment_verify_ms': None}
    publish(report)
    print(json.dumps({'status': 'PASS', 'dataset': 'benchmarks/' + DEST.name,
                      'sha256': digest(DEST.read_bytes()), 'controls_passed': checks,
                      'panels': [{k: p[k] for k in ('trees', 'fixture', 'median_thread_cpu_ms',
                                  'median_paired_fused_over_staged', 'fused_faster_pairs')} for p in panels]}))


if __name__ == '__main__':
    main()
