"""Verify and time the corrected-column to GF(2^128) key handoff in SR-1H."""
import ctypes
import fcntl
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

import numpy as np
import z3

ROOT = Path(__file__).resolve().parents[2]
WIDTH = 195590
HEADROOM_NS = 933500  # T1764, rounded as published. A component comparison only.
V09 = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
TITLE = 'SR-1H field-key conversion after the 16-tree opening'

# Each input column has exactly ceil(width/8) bytes. Output key i has column c
# at bit c, with bit zero at the low end of byte zero. Neither side needs padding.
NATIVE = r'''
#include <emmintrin.h>
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>

// Swap the selected bit of the row index with the same bit of the column index.
// Distances below 64 stay inside each 64-bit SIMD lane.
template<int S, uint64_t MASK>
static inline void exchange(__m128i *rows) {
    const __m128i mask = _mm_set1_epi64x(static_cast<long long>(MASK));
    for (unsigned base = 0; base < 128; base += 2*S) {
        for (unsigned j = 0; j < S; ++j) {
            __m128i a = rows[base+j], b = rows[base+j+S];
            __m128i diff = _mm_and_si128(mask, _mm_xor_si128(_mm_srli_epi64(a,S), b));
            rows[base+j] = _mm_xor_si128(a,_mm_slli_epi64(diff,S));
            rows[base+j+S] = _mm_xor_si128(b,diff);
        }
    }
}

extern "C" void field_keys(const uint8_t *columns, size_t width, uint8_t *out) {
    const size_t stride = (width+7)/8;
    alignas(16) __m128i rows[128];
    for (size_t start = 0; start < width; start += 128) {
        const size_t count = std::min<size_t>(128,width-start);
        const size_t bytes = (count+7)/8;
        for (size_t c = 0; c < 128; ++c) {
            const uint8_t *p = columns+c*stride+start/8;
            if (bytes == 16) rows[c] = _mm_loadu_si128(reinterpret_cast<const __m128i *>(p));
            else {
                rows[c] = _mm_setzero_si128();
                std::memcpy(&rows[c],p,bytes);
            }
        }
        exchange<1,0x5555555555555555ULL>(rows);
        exchange<2,0x3333333333333333ULL>(rows);
        exchange<4,0x0f0f0f0f0f0f0f0fULL>(rows);
        exchange<8,0x00ff00ff00ff00ffULL>(rows);
        exchange<16,0x0000ffff0000ffffULL>(rows);
        exchange<32,0x00000000ffffffffULL>(rows);
        for (size_t j = 0; j < 64; ++j) {
            __m128i a = rows[j], b = rows[j+64];
            rows[j] = _mm_unpacklo_epi64(a,b);
            rows[j+64] = _mm_unpackhi_epi64(a,b);
        }
        std::memcpy(out+16*start,rows,16*count);
    }
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def exclude(expr, name):
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(expr)
    result = solver.check()
    require(result == z3.unsat, f'{name}: {result}')
    return str(result)


def prove_handoff():
    a, b = z3.BitVecs('a b', 128)
    checks = {}
    for s in (1, 2, 4, 8, 16, 32, 64):
        if s == 64:
            lo = lambda x: z3.Extract(63, 0, x)
            hi = lambda x: z3.Extract(127, 64, x)
            left, right = z3.Concat(lo(b), lo(a)), z3.Concat(hi(b), hi(a))
        else:
            mask = sum(1 << i for i in range(64) if i & s == 0)
            halves = []
            for bottom in (0, 64):
                x = z3.Extract(bottom + 63, bottom, a)
                y = z3.Extract(bottom + 63, bottom, b)
                diff = (z3.LShR(x, s) ^ y) & mask
                halves.append((x ^ (diff << s), y ^ diff))
            left, right = (z3.Concat(halves[1][i], halves[0][i]) for i in (0, 1))
        different = []
        for j in range(128):
            left_bit = z3.Extract(j-s, j-s, b) if j & s else z3.Extract(j, j, a)
            right_bit = z3.Extract(j, j, b) if j & s else z3.Extract(j+s, j+s, a)
            different.extend((z3.Extract(j, j, left) != left_bit,
                              z3.Extract(j, j, right) != right_bit))
        checks[f'exchange_{s}'] = exclude(z3.Or(*different), f'exchange {s}')
    r, c = z3.BitVecs('initial_row initial_col', 7)
    row, col = r, c
    for s in (1, 2, 4, 8, 16, 32, 64):
        swap = (row ^ col) & s
        row, col = row ^ swap, col ^ swap
    checks['full_index_permutation'] = exclude(z3.Or(row != c, col != r), 'permutation')
    return checks


def sha(data):
    return hashlib.sha256(data).hexdigest()


def replays():
    sources = {
        'release_mldsa44_hint_reference_crossover_z3.py': '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
        'release_sr1h_scalar_range_prefix_deficits_z3.py': '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
    }
    for name, digest in sources.items():
        path = ROOT / 'implementation/formal' / name
        require(sha(path.read_bytes()) == digest, f'replay source changed: {name}')
        p = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, timeout=240)
        require(p.returncode == 0, f'{name} failed: {(p.stdout+p.stderr)[-1500:]!r}')
    return sources


def fixture(width, index):
    stride = (width + 7) // 8
    seed = f'Sitoshi/SR1H/field-key-handoff/v1/{width}/{index}'.encode()
    columns = np.frombuffer(hashlib.shake_256(seed).digest(128 * stride), np.uint8).reshape(128, stride).copy()
    if width % 8:
        columns[:, -1] &= (1 << (width % 8)) - 1
    # Independent byte oracle. Each packed output group contains eight columns.
    bits = np.unpackbits(columns, axis=1, bitorder='little')[:, :width]
    expected = np.packbits(bits.T, axis=1, bitorder='little').tobytes(order='C')
    return columns, expected


def native_benchmark(folder):
    require(platform.machine().lower() in ('x86_64', 'amd64'), 'this SSE2 profile requires x86-64')
    compiler = shutil.which('g++')
    require(compiler is not None, 'missing g++')
    source, library = folder / 'handoff.cpp', folder / 'handoff.so'
    source.write_text(NATIVE, encoding='utf-8')
    flags = ['-O3', '-std=c++11', '-msse2', '-fPIC', '-shared']
    subprocess.run([compiler, *flags, str(source), '-o', str(library)], check=True)
    lib = ctypes.CDLL(str(library))
    convert = lib.field_keys
    convert.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p]
    convert.restype = None
    original = os.sched_getaffinity(0)
    core = min(original)
    os.sched_setaffinity(0, {core})
    panels = []
    controls = (1, 7, 8, 9, 63, 64, 65, 120, 121, 127, 128, 129, 255, 256, 257)
    try:
        for width, index in [(w, 0) for w in controls] + [(WIDTH, i) for i in range(3)]:
            columns, expected = fixture(width, index)
            guarded = np.full(16 * width + 34, 0xa5, dtype=np.uint8)
            output = guarded[17:-17]
            args = (columns.ctypes.data, width, output.ctypes.data)
            convert(*args)
            require(output.tobytes() == expected, f'layout mismatch at {width}/{index}')
            if width == WIDTH:
                samples = []
                for _ in range(12):
                    t = time.clock_gettime_ns(time.CLOCK_THREAD_CPUTIME_ID)
                    convert(*args)
                    elapsed = time.clock_gettime_ns(time.CLOCK_THREAD_CPUTIME_ID) - t
                    samples.append(elapsed)
                require(output.tobytes() == expected, 'timed output mismatch')
                panels.append({'fixture': index, 'input_sha256': sha(columns.tobytes()),
                               'output_sha256': sha(expected), 'raw_thread_cpu_ns': samples,
                               'median_ns': statistics.median(samples), 'max_ns': max(samples),
                               'trials_within_reported_headroom': sum(x <= HEADROOM_NS for x in samples)})
            require(np.all(guarded[:17] == 0xa5) and np.all(guarded[-17:] == 0xa5), 'output overrun')
    finally:
        os.sched_setaffinity(0, original)
    return {'core': core, 'compiler': subprocess.check_output([compiler, '--version'], text=True).splitlines()[0],
            'flags': flags, 'width_controls': list(controls), 'full_width_panels': panels}


def archive(result):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    panels = result['native']['full_width_panels']
    medians = ', '.join(f"{p['median_ns']/1e6:.6f}" for p in panels)
    within = sum(p['trials_within_reported_headroom'] for p in panels)
    entry = (f'\n\n== {TITLE}\n\n'
             'Turn 1764 reports 24.2125 ms from component timings against a 25.146 ms allowance. '
             'Its receiver returns corrected bit columns. The gate checker reads one 128-bit field key per witness bit. '
             'Turn 1763 measured a median of 3.11798 ms for layout conversion on its third 16-tree fixture.\n\n'
             f'A tiled SSE2 conversion took {medians} ms in median thread CPU time on three deterministic fixtures '
             f'of 195,590 keys each. Each fixture ran 12 times on one pinned RunPod core. Of 36 trials, {within} '
             'fit the reported 0.9335 ms remainder. Every output byte matched an independent bit-packing implementation. '
             'Z3 checked the seven exchange stages and their composed index permutation.\n\n'
             'The conversion reads resident corrected columns and writes to a preallocated output. The comparison uses '
             'a budget assembled from separate runs. F36 remains open for independent end-to-end verification of a '
             'serialized proof bound to the payment. SIT-BIP-0501 remains under review.\n')
    with draft.open('r+b') as target:
        fcntl.flock(target, fcntl.LOCK_EX)
        old = target.read()
        if ('== ' + TITLE).encode() in old:
            return 'first verified measurement already archived'
        with tempfile.TemporaryDirectory(dir=str(draft.parent)) as work:
            work = Path(work)
            # Keep the candidate source beside the original for relative imports.
            with tempfile.NamedTemporaryFile(dir=str(draft.parent), suffix='.typ') as src:
                src.write(old + entry.encode()); src.flush()
                pdf = work / 'private-preview.pdf'
                subprocess.run(['typst', 'compile', '--root', str(ROOT), src.name, str(pdf)], cwd=ROOT, check=True)
                require(pdf.read_bytes().startswith(b'%PDF-'), 'private preview missing')
        require(os.path.samestat(os.fstat(target.fileno()), draft.stat()) and draft.read_bytes() == old,
                'draft changed during private compilation')
        try:
            target.seek(0, 2)
            target.write(entry.encode()); target.flush(); os.fsync(target.fileno())
        except BaseException:
            target.truncate(len(old)); target.flush(); os.fsync(target.fileno()); raise
    return 'first verified measurement appended after private compile'


def main():
    pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
    require(sha(pdf.read_bytes()) == V09, 'public v0.9 digest mismatch')
    result = {'proposal': 'SIT-BIP-0501', 'public_v09_sha256': V09, 'z3_version': z3.get_version_string(),
              'z3': prove_handoff(), 'repository_replays': replays(), 'width_bits': WIDTH,
              'comparison_headroom_ns': HEADROOM_NS, 'serialized_payment_proof_bytes': None,
              'complete_payment_verify_ms': None, 'vote': 'WORKING'}
    with tempfile.TemporaryDirectory() as work:
        result['native'] = native_benchmark(Path(work))
    result['scope'] = ('Resident corrected columns to preallocated field keys on synthetic inputs. Timing includes the native call, '
                       'tile loads and output stores. The 0.9335 ms reference is the rounded T1764 remainder from separate runs. '
                       'The experiment measures neither a worst-case CPU bound nor the full payment verifier.')
    result['archive'] = archive(result)
    result['status'] = 'PASS'
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
