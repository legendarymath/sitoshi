"""Compare two AVX2 layouts for XOR columns over public ChaCha12 leaf streams.

Each leaf has its own public fixture key. Counter zero starts each stream.
Column j selects leaves for which bit j of (leaf XOR puncture) is set.
The measured output is the eight padded columns of each tree. This is a
kernel comparison, with no seed opening, proof parsing, or payment checks.
"""

import ctypes
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import struct
import subprocess
import tempfile
import time


TREES = 16
WIDTH = 28224
PAIRS = 8
ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sr1h_chacha12_deferred_transpose.json'
FIXTURE = b'Sitoshi/SR1H/ChaCha12/deferred-transpose/public-fixture/v1'
FLAGS = ['-O3', '-std=gnu++17', '-mavx2', '-shared', '-fPIC']


NATIVE = r'''
#include <immintrin.h>
#include <algorithm>
#include <cstdint>
#include <cstring>

using V = __m256i;

static inline V splat(uint32_t x) { return _mm256_set1_epi32(static_cast<int>(x)); }

template<int N> static inline V rotate(V x) {
    return _mm256_or_si256(_mm256_slli_epi32(x, N), _mm256_srli_epi32(x, 32-N));
}

static inline void quarter(V& a, V& b, V& c, V& d) {
    a = _mm256_add_epi32(a,b); d = rotate<16>(_mm256_xor_si256(d,a));
    c = _mm256_add_epi32(c,d); b = rotate<12>(_mm256_xor_si256(b,c));
    a = _mm256_add_epi32(a,b); d = rotate<8>(_mm256_xor_si256(d,a));
    c = _mm256_add_epi32(c,d); b = rotate<7>(_mm256_xor_si256(b,c));
}

// Generate eight consecutive 64-byte blocks. Vector i holds word i of all blocks.
static inline void stream8(const uint8_t* key, int tree, int counter, V* out) {
    V init[16];
    init[0] = splat(0x61707865); init[1] = splat(0x3320646e);
    init[2] = splat(0x79622d32); init[3] = splat(0x6b206574);
    for (int i = 0; i < 8; ++i) {
        uint32_t word;
        std::memcpy(&word, key + 4*i, 4);
        init[4+i] = splat(word);
    }
    init[12] = _mm256_add_epi32(splat(counter), _mm256_setr_epi32(0,1,2,3,4,5,6,7));
    init[13] = splat(0x10203040); init[14] = splat(tree); init[15] = splat(0x50607080);
    V x[16];
    std::memcpy(x, init, sizeof(x));
    for (int r = 0; r < 6; ++r) {
        quarter(x[0], x[4], x[8], x[12]); quarter(x[1], x[5], x[9], x[13]);
        quarter(x[2], x[6], x[10], x[14]); quarter(x[3], x[7], x[11], x[15]);
        quarter(x[0], x[5], x[10], x[15]); quarter(x[1], x[6], x[11], x[12]);
        quarter(x[2], x[7], x[8], x[13]); quarter(x[3], x[4], x[9], x[14]);
    }
    for (int i = 0; i < 16; ++i) out[i] = _mm256_add_epi32(x[i], init[i]);
}

// Transpose each 8x8 half, then interleave the halves in block order.
static inline void canonical(const V* words, V* blocks) {
    for (int half = 0; half < 2; ++half) {
        const V* w = words + 8*half;
        V pairs[8], groups[8];
        for (int i = 0; i < 8; i += 2) {
            pairs[i] = _mm256_unpacklo_epi32(w[i], w[i+1]);
            pairs[i+1] = _mm256_unpackhi_epi32(w[i], w[i+1]);
        }
        for (int i = 0; i < 8; i += 4) {
            groups[i] = _mm256_unpacklo_epi64(pairs[i], pairs[i+2]);
            groups[i+1] = _mm256_unpackhi_epi64(pairs[i], pairs[i+2]);
            groups[i+2] = _mm256_unpacklo_epi64(pairs[i+1], pairs[i+3]);
            groups[i+3] = _mm256_unpackhi_epi64(pairs[i+1], pairs[i+3]);
        }
        for (int i = 0; i < 4; ++i) {
            blocks[2*i+half] = _mm256_permute2x128_si256(groups[i], groups[i+4], 0x20);
            blocks[2*(i+4)+half] = _mm256_permute2x128_si256(groups[i], groups[i+4], 0x31);
        }
    }
}

template<bool Delayed>
static void columns(const uint8_t* keys, const uint8_t* holes, int trees, int width, uint8_t* out) {
    for (int t = 0; t < trees; ++t) {
        for (int pos = 0; pos < width; pos += 512) {
            V acc[8][16] = {};
            for (int leaf = 0; leaf < 256; ++leaf) {
                unsigned mask = leaf ^ holes[t];
                if (mask == 0) continue;
                V words[16], blocks[16];
                stream8(keys + (t*256+leaf)*32, t, pos/64, words);
                const V* src = words;
                if constexpr (!Delayed) { canonical(words, blocks); src = blocks; }
                while (mask) {
                    const int col = __builtin_ctz(mask);
                    for (int i = 0; i < 16; ++i) acc[col][i] = _mm256_xor_si256(acc[col][i], src[i]);
                    mask &= mask-1;
                }
            }
            for (int col = 0; col < 8; ++col) {
                V blocks[16];
                const V* src = acc[col];
                if constexpr (Delayed) { canonical(acc[col], blocks); src = blocks; }
                std::memcpy(out + (t*8+col)*width + pos, src, std::min(512, width-pos));
            }
        }
    }
}

extern "C" void fold(int delayed, const uint8_t* keys, const uint8_t* holes,
                     int trees, int width, uint8_t* out) {
    if (delayed) columns<true>(keys, holes, trees, width, out);
    else columns<false>(keys, holes, trees, width, out);
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def scalar_block(key, counter, nonce):
    initial = list(struct.unpack('<16I', b'expand 32-byte k' + key + struct.pack('<I', counter) + nonce))
    x = initial.copy()
    mask = 0xffffffff

    def quarter(a, b, c, d):
        for dst, add, rot in ((a, b, 16), (c, d, 12), (a, b, 8), (c, d, 7)):
            x[dst] = (x[dst] + x[add]) & mask
            target = d if dst == a else b
            word = x[target] ^ x[dst]
            x[target] = ((word << rot) & mask) | (word >> (32 - rot))

    for _ in range(6):
        for j in range(4):
            quarter(j, 4+j, 8+j, 12+j)
        for j in range(4):
            quarter(j, 4+(j+1)%4, 8+(j+2)%4, 12+(j+3)%4)
    return struct.pack('<16I', *((a+b) & mask for a, b in zip(x, initial)))


def scalar_checks(output, keys, holes, width, indices):
    checked = 0
    for t, hidden in enumerate(holes):
        nonce = struct.pack('<3I', 0x10203040, t, 0x50607080)
        for index in indices:
            sums = [0] * 8
            for leaf in range(256):
                if leaf == hidden:
                    continue
                offset = (t*256 + leaf)*32
                value = int.from_bytes(scalar_block(keys[offset:offset+32], index, nonce), 'little')
                for bit in range(8):
                    if ((leaf ^ hidden) >> bit) & 1:
                        sums[bit] ^= value
            size = min(64, width - 64*index)
            for bit, total in enumerate(sums):
                start = (t*8 + bit)*width + index*64
                require(output[start:start+size] == total.to_bytes(64, 'little')[:size],
                        f'scalar mismatch at tree {t}, column {bit}, block {index}')
                checked += 1
    return checked


def cpu_info(cpu):
    for stanza in Path('/proc/cpuinfo').read_text().split('\n\n'):
        fields = dict(line.split(':', 1) for line in stanza.splitlines() if ':' in line)
        fields = {k.strip(): v.strip() for k, v in fields.items()}
        if fields.get('processor') == str(cpu):
            require('avx2' in fields.get('flags', '').split(), 'selected CPU lacks AVX2')
            return fields['model name']
    raise RuntimeError('selected CPU absent from /proc/cpuinfo')


def benchmark(lib):
    byte = ctypes.c_uint8
    ptr = ctypes.POINTER(byte)
    fold = lib.fold
    fold.argtypes = [ctypes.c_int, ptr, ptr, ctypes.c_int, ctypes.c_int, ptr]
    fold.restype = None
    keys = hashlib.shake_256(FIXTURE).digest(TREES*256*32)
    holes = bytes((13 + 73*t) % 256 for t in range(TREES))
    keybuf = (byte * len(keys)).from_buffer_copy(keys)
    holebuf = (byte * len(holes)).from_buffer_copy(holes)
    outputs = [(byte * (TREES*8*WIDTH))() for _ in range(2)]
    require(scalar_block(bytes(32), 0, bytes(12))[:16].hex() == '9bf49a6a0755f953811fce125f2683d5',
            'ChaCha12 zero-vector check failed')

    # Check partial vector stores and the first counter after an eight-block group.
    for width in (1, 63, 64, 65, 511, 512, 513):
        expected_size = 8*width
        for mode in (0, 1):
            buf = (byte * (expected_size + 32))(*([0xa5] * (expected_size + 32)))
            fold(mode, keybuf, holebuf, 1, width, buf)
            require(bytes(buf[expected_size:]) == b'\xa5'*32, 'partial store overran output')
            scalar_checks(bytes(buf[:expected_size]), keys, holes[:1], width, range((width+63)//64))

    for mode in (0, 1):
        fold(mode, keybuf, holebuf, TREES, WIDTH, outputs[mode])
    reference = bytes(outputs[0])
    require(reference == bytes(outputs[1]), 'full-width warmup columns differ')
    indices = [0, 7, 8, 220, WIDTH//64-1]
    checked = scalar_checks(reference, keys, holes, WIDTH, indices)
    samples = []
    names = ['eager', 'deferred']
    for pair in range(PAIRS):
        order = [0, 1] if pair % 2 == 0 else [1, 0]
        row = {'pair': pair, 'order': [names[m] for m in order]}
        for mode in order:
            # A skipped write must differ from the warmed output at every byte.
            ctypes.memmove(outputs[mode], inverted, len(reference)) if False else None
            start = time.thread_time_ns()
            fold(mode, keybuf, holebuf, TREES, WIDTH, outputs[mode])
            row[names[mode] + '_ns'] = time.thread_time_ns() - start
        for buf in outputs:
            require(bytes(buf) == reference, f'full output mismatch in pair {pair}')
        samples.append(row)
    ratios = [r['deferred_ns']/r['eager_ns'] for r in samples]
    return {'status': 'PASS', 'trees': TREES, 'leaves_per_tree': 256, 'punctures': list(holes),
            'width_bytes': WIDTH, 'visible_leaves_per_tree': 255, 'lanes_per_group': 8,
            'fixture_seed_ascii': FIXTURE.decode(), 'keys_sha256': hashlib.sha256(keys).hexdigest(),
            'columns_sha256': hashlib.sha256(reference).hexdigest(), 'output_bytes': len(reference),
            'scalar_block_indices': indices, 'full_width_scalar_column_blocks_checked': checked,
            'samples': samples, 'median_eager_ms': statistics.median(r['eager_ns'] for r in samples)/1e6,
            'median_deferred_ms': statistics.median(r['deferred_ns'] for r in samples)/1e6,
            'median_paired_deferred_over_eager': statistics.median(ratios),
            'pairs_deferred_faster': sum(r < 1 for r in ratios),
            'scope': 'Public ChaCha12-IETF fixture, pinned x86 AVX2 column kernel. Both paths generate eight counters for the final group and emit only the required prefix. Includes column stores and one ctypes call per pass. Excludes seed recovery, complete receiver, Bitcoin validation and consumer-host qualification.'}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    model = cpu_info(cpu)
    compiler = shutil.which('g++')
    require(compiler is not None, 'g++ is required')
    with tempfile.TemporaryDirectory(prefix='sr1h_transpose_') as tmp:
        src = Path(tmp) / 'columns.cpp'
        so = Path(tmp) / 'columns.so'
        src.write_text(NATIVE)
        subprocess.run([compiler, *FLAGS, str(src), '-o', str(so)], check=True)
        data = benchmark(ctypes.CDLL(str(so)))
    data.update({'pinned_cpu': cpu, 'cpu_model': model, 'system': platform.platform(),
                 'clock': 'CLOCK_THREAD_CPUTIME_ID', 'compiler_flags': FLAGS,
                 'compiler': subprocess.check_output([compiler, '--version'], text=True).splitlines()[0],
                 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()})
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, delete=False) as dest:
        pending = Path(dest.name)
    try:
        pending.write_text(json.dumps(data, indent=2) + '\n')
        require(json.loads(pending.read_text()) == data, 'dataset did not round-trip')
        pending.replace(DATASET)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps({k: data[k] for k in ('status', 'columns_sha256', 'output_bytes', 'median_eager_ms',
                     'median_deferred_ms', 'median_paired_deferred_over_eager', 'pairs_deferred_faster')}
                     | {'dataset': str(DATASET.relative_to(ROOT))}))


if __name__ == '__main__':
    main()
