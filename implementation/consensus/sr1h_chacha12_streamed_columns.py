"""Measure the SR-1H row-generation and column-fold stages on public fixtures.

Keys are independent public 32-byte fixtures, with a zero IETF nonce and a
counter starting at zero for each key. Seed opening, key derivation, transcript
checks, field conversion, and the private HMAC circuit are outside this timer.
"""
import ctypes
import hashlib
import itertools
import json
import os
import platform
import random
import shutil
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import numpy as np
import oqs


TREES = 16
BITS = 225601
ROW_BYTES = (BITS + 7) // 8
BLOCKS = (ROW_BYTES + 63) // 64
WORDS = BLOCKS * 16
ROOT = Path(__file__).resolve().parents[2]
DEST = ROOT / 'benchmarks' / 'sr1h_chacha12_streamed_columns.json'
NATIVE = r'''
#include <algorithm>
#include <cstdint>
#include <cstring>
using U = std::uint32_t;
using V = U __attribute__((vector_size(16)));
static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "receiver requires a little-endian host");
constexpr unsigned trees = 16, bits = 225601;
constexpr unsigned blocks = (bits + 511) / 512, words = blocks * 16;
static V splat(U a) { return V{a,a,a,a}; }
template<int N> static V rot(V x) { return (x << N) | (x >> (32-N)); }
static void quarter(V& a, V& b, V& c, V& d) {
    a += b; d = rot<16>(d ^ a); c += d; b = rot<12>(b ^ c);
    a += b; d = rot<8>(d ^ a); c += d; b = rot<7>(b ^ c);
}
// Four consecutive counter blocks use the four lanes of each vector.
static void generate(const U* key, U* dst) {
    constexpr U sigma[] = {0x61707865,0x3320646e,0x79622d32,0x6b206574};
    V initial[16]{};
    for (int j=0; j<4; ++j) initial[j] = splat(sigma[j]);
    for (int j=0; j<8; ++j) initial[4+j] = splat(key[j]);
    for (unsigned first=0; first<blocks; first+=4) {
        initial[12] = V{first,first+1,first+2,first+3};
        V x[16]; std::memcpy(x, initial, sizeof(x));
        for (int round=0; round<6; ++round) {
            quarter(x[0],x[4],x[8],x[12]); quarter(x[1],x[5],x[9],x[13]);
            quarter(x[2],x[6],x[10],x[14]); quarter(x[3],x[7],x[11],x[15]);
            quarter(x[0],x[5],x[10],x[15]); quarter(x[1],x[6],x[11],x[12]);
            quarter(x[2],x[7],x[8],x[13]); quarter(x[3],x[4],x[9],x[14]);
        }
        for (int j=0; j<16; ++j) x[j] += initial[j];
        for (unsigned lane=0; lane<std::min(4u,blocks-first); ++lane)
            for (int j=0; j<16; ++j) dst[(first+lane)*16+j] = x[j][lane];
    }
}
extern "C" void expand_row(const U* key, U* dst) { generate(key,dst); }
static unsigned label(unsigned i, unsigned hidden) { return hidden ^ i ^ (i>>1); }
static void fold(const U* __restrict row, U* __restrict suffix, U* __restrict column) {
    for (unsigned j=0; j<words; ++j) { suffix[j] ^= row[j]; column[j] ^= suffix[j]; }
}
template<bool Staged> static void receive(const U* keys, const std::uint8_t* hidden,
                                          U* rows, U* suffix, U* columns) {
    std::fill_n(columns, trees*8*words, 0u);
    for (unsigned tree=0; tree<trees; ++tree) {
        const U* tree_keys = keys + tree*256*8;
        U* out = columns + tree*8*words;
        std::fill_n(suffix, words, 0u);
        if constexpr (Staged) {
            for (unsigned i=255; i>0; --i)
                generate(tree_keys+8*label(i,hidden[tree]), rows+(255-i)*words);
        }
        // The transition from Gray(i-1) to Gray(i) toggles ctz(i).
        // Its suffix contributes once to precisely that column.
        for (unsigned i=255; i>0; --i) {
            U* row = Staged ? rows+(255-i)*words : rows;
            if constexpr (!Staged) generate(tree_keys+8*label(i,hidden[tree]),row);
            fold(row,suffix,out+__builtin_ctz(i)*words);
        }
        for (unsigned col=0; col<8; ++col) {
            U* tail = out+col*words+bits/32;
            *tail &= (1u << (bits%32))-1u;
            std::fill(tail+1,out+(col+1)*words,0u);
        }
    }
}
extern "C" void run(int staged, const U* keys, const std::uint8_t* hidden,
                    U* rows, U* suffix, U* columns) {
    if (staged) receive<true>(keys,hidden,rows,suffix,columns);
    else receive<false>(keys,hidden,rows,suffix,columns);
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def scalar_block(key, counter):
    """Scalar ChaCha12 oracle using the column and diagonal index rules."""
    mask = (1 << 32) - 1
    constants = [int.from_bytes(b'expand 32-byte k'[j:j+4], 'little') for j in range(0, 16, 4)]
    initial = constants + list(map(int, key)) + [counter, 0, 0, 0]
    x = initial.copy()
    for _ in range(6):
        for diagonal in (0, 1):
            for i in range(4):
                a, b, c, d = [4*r + (i + diagonal*r) % 4 for r in range(4)]
                for left, right, dest, shift in ((a,b,d,16),(c,d,b,12),(a,b,d,8),(c,d,b,7)):
                    x[left] = (x[left] + x[right]) & mask
                    v = x[dest] ^ x[left]
                    x[dest] = ((v << shift) | (v >> (32-shift))) & mask
    return b''.join(((v+w) & mask).to_bytes(4, 'little') for v, w in zip(x, initial))


def make_oracle(lib, keys, hidden):
    # Index rows by their actual leaf labels. The reference uses no Gray walk.
    rows = np.empty((256, WORDS), dtype='<u4')
    expected = np.zeros((TREES, 8, WORDS), dtype='<u4')
    labels = np.arange(256)
    checks = 0
    for tree in range(TREES):
        for leaf in range(256):
            lib.expand_row(keys[tree, leaf].ctypes.data, rows[leaf].ctypes.data)
        for leaf in (0, 1, int(hidden[tree]), 255):
            for counter in (0, 1, 2, 3, 4, 217, BLOCKS-1):
                native = rows[leaf, 16*counter:16*(counter+1)].tobytes()
                require(native == scalar_block(keys[tree, leaf], counter), 'ChaCha12 mismatch')
                checks += 1
        relative = labels ^ int(hidden[tree])
        for bit in range(8):
            selected = (relative & (1 << bit)) != 0
            expected[tree, bit] = np.bitwise_xor.reduce(rows[selected], axis=0)
    expected[:, :, BITS//32] &= (1 << (BITS % 32)) - 1
    expected[:, :, BITS//32+1:] = 0
    return expected, checks


def stock_fixtures():
    fixtures = []
    for i in range(128):
        message = hashlib.sha256(b'SR1H stock payment control/' + bytes([i])).digest()
        with oqs.Signature('ML-DSA-44') as signer:
            public_key = signer.generate_keypair()
            signature = signer.sign(message)
        fixtures.append((message, signature, public_key))
    return fixtures


def measure(lib):
    key_bytes = hashlib.shake_256(b'Sitoshi SR1H public streamed-column fixture v1').digest(TREES*256*32)
    keys = np.frombuffer(key_bytes, dtype='<u4').reshape(TREES, 256, 8)
    hidden = np.arange(TREES, dtype=np.uint8) * 17
    known = bytes.fromhex('9bf49a6a0755f953811fce125f2683d5')
    require(scalar_block([0]*8, 0).startswith(known), 'zero-key ChaCha12 known answer')
    expected, checks = make_oracle(lib, keys, hidden)
    canonical = expected.view(np.uint8)[:, :, :ROW_BYTES].tobytes()
    buffers = {name: np.zeros((n, WORDS), dtype='<u4') for name, n in [('staged',255), ('streamed',1)]}
    suffix = np.zeros(WORDS, dtype='<u4')
    out = np.zeros_like(expected)
    fixtures = stock_fixtures()
    rounds = []
    with oqs.Signature('ML-DSA-44') as verifier:
        def run_arm(name):
            if name == 'stock':
                for msg, sig, pk in fixtures:
                    require(verifier.verify(msg, sig, pk), 'stock verification failed')
            else:
                lib.run(int(name == 'staged'), keys.ctypes.data, hidden.ctypes.data,
                        buffers[name].ctypes.data, suffix.ctypes.data, out.ctypes.data)

        def check_arm(name):
            if name != 'stock':
                require(np.array_equal(out, expected), name + ' column mismatch')

        msg, sig, pk = fixtures[0]
        require(not verifier.verify(bytes(v ^ 1 for v in msg), sig, pk), 'stock control accepted changed digest')
        for name in ('streamed', 'staged', 'stock'):
            run_arm(name)
            check_arm(name)
        orders = list(itertools.permutations(('staged', 'streamed', 'stock'))) * 2
        random.Random(50119).shuffle(orders)
        for order in orders:
            times = {}
            for name in order:
                start = time.thread_time_ns()
                run_arm(name)
                times[name] = time.thread_time_ns() - start
                check_arm(name)
                require(times[name] > 0, 'invalid thread CPU interval')
            rounds.append({'order': order, 'thread_cpu_ns': times})
    times = [r['thread_cpu_ns'] for r in rounds]
    median = statistics.median
    return {
        'status': 'PASS', 'tree_count': TREES, 'disclosed_rows_per_tree': 255,
        'logical_row_bits': BITS, 'logical_row_bytes': ROW_BYTES,
        'physical_row_stride_bytes': WORDS*4, 'hidden_leaf_labels': hidden.tolist(),
        'row_buffer_bytes': {name: a.nbytes for name, a in buffers.items()},
        'row_buffer_scope': 'Allocated row storage per arm. Suffix, outputs, keys and process memory are additional.',
        'fixture_keys_sha256': hashlib.sha256(key_bytes).hexdigest(),
        'columns_sha256': hashlib.sha256(canonical).hexdigest(),
        'column_layout': 'Tree, then bit 0 through 7 of (leaf XOR hidden), then little-endian row bytes; unused tail bits zero.',
        'oracle_columns': TREES*8, 'scalar_block_comparisons': checks,
        'stock_signatures_per_batch': len(fixtures), 'rounds': rounds,
        'median_staged_ms': median(t['staged'] for t in times)/1e6,
        'median_streamed_ms': median(t['streamed'] for t in times)/1e6,
        'median_paired_streamed_over_staged': median(t['streamed']/t['staged'] for t in times),
        'streamed_faster_pairs': sum(t['streamed'] < t['staged'] for t in times),
        'stock_median_us_per_verify_including_python_binding': median(t['stock'] for t in times)/(1000*len(fixtures)),
        'scope': 'Warm pinned-core generation and fold over public fixture keys. Includes row writes, suffix and column accumulation, output clearing and tail masking. Stock control uses 128 independent keys and digests. Full receiver, opening authentication, P_h and G4 are unmeasured.'
    }


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU pin failed')
    compiler = shutil.which('g++')
    require(compiler is not None, 'g++ required')
    flags = ['-O3', '-std=gnu++17', '-fPIC', '-shared']
    if platform.machine() == 'x86_64':
        flags += ['-march=x86-64', '-mtune=generic']
    with tempfile.TemporaryDirectory(prefix='sr1h_chacha_columns_') as tmp:
        src = Path(tmp) / 'receiver.cpp'
        so = Path(tmp) / 'receiver.so'
        src.write_text(NATIVE, encoding='utf-8')
        subprocess.run([compiler, *flags, str(src), '-o', str(so)], check=True)
        lib = ctypes.CDLL(str(so))
        ptr = ctypes.c_void_p
        lib.expand_row.argtypes = [ptr, ptr]
        lib.expand_row.restype = None
        lib.run.argtypes = [ctypes.c_int, ptr, ptr, ptr, ptr, ptr]
        lib.run.restype = None
        result = measure(lib)
    result['host'] = {'arch': platform.machine(), 'kernel': platform.release(), 'cpu': cpu,
                      'compiler': subprocess.check_output([compiler, '--version'], text=True).splitlines()[0],
                      'flags': flags, 'liboqs': oqs.oqs_version(), 'numpy': np.__version__}
    result['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    DEST.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DEST.parent, delete=False) as f:
        pending = Path(f.name)
    try:
        pending.write_text(json.dumps(result, indent=2, allow_nan=False) + '\n', encoding='utf-8')
        os.replace(pending, DEST)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps({k: result[k] for k in ('status','columns_sha256','row_buffer_bytes','median_staged_ms','median_streamed_ms','median_paired_streamed_over_staged','streamed_faster_pairs','stock_median_us_per_verify_including_python_binding')} | {'dataset': str(DEST.relative_to(ROOT))}))


if __name__ == '__main__':
    main()
