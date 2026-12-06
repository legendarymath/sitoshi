"""Compare two XOR projections of disclosed SR-1H rows at the R9.16 width.

For hidden label h, output k contains the XOR of disclosed rows i for which
bit k of (i XOR h) is set. Inputs are public synthetic rows in label order.
The benchmark begins after row generation and ends with eight columns per tree.
"""
import ctypes as ct
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import random
import shutil
import statistics
import subprocess
import tempfile
import time

import oqs

TREES = 16
BITS = 225601
WIDTH = (BITS + 7) // 8
PAYMENTS = 128
ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sr1h_gray_scan_column_benchmark.json'

NATIVE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>

typedef struct OQS_SIG OQS_SIG;
extern int OQS_SIG_verify(const OQS_SIG *, const uint8_t *, size_t,
                          const uint8_t *, size_t, const uint8_t *);

static inline void xor_into(uint8_t *restrict dst,
                            const uint8_t *restrict src, size_t width) {
    for (size_t j = 0; j < width; ++j) dst[j] ^= src[j];
}

void project(unsigned gray, unsigned trees, size_t width, const uint8_t *rows,
             const uint8_t *holes, uint8_t *columns, uint8_t *prefix) {
    for (unsigned t = 0; t < trees; ++t) {
        const uint8_t *base = rows + (size_t)t * 256 * width;
        uint8_t *out = columns + (size_t)t * 8 * width;
        unsigned h = holes[t];
        memset(out, 0, 8 * width);
        if (!gray) {
            for (unsigned i = 0; i < 256; ++i) {
                unsigned selected = i ^ h;
                while (selected) {
                    unsigned k = (unsigned)__builtin_ctz(selected);
                    xor_into(out + k * width, base + i * width, width);
                    selected &= selected - 1;
                }
            }
            continue;
        }
        memset(prefix, 0, width);
        for (unsigned i = 0; i < 256; ++i) {
            if (i != h) xor_into(prefix, base + i * width, width);
            /* Gray(i) and Gray(i+1) differ at ctz(i+1). Each edge
               contributes the current prefix to that bit's interval XOR.
               At the last label Gray(255)=128, so bit 7 closes. */
            unsigned edge = i == 255 ? 7U : (unsigned)__builtin_ctz(i + 1U);
            xor_into(out + edge * width, prefix, width);
        }
        /* Invert g_k = i_k XOR i_(k+1), then change origin to h. */
        for (int k = 6; k >= 0; --k)
            xor_into(out + k * width, out + (k + 1) * width, width);
        for (unsigned k = 0; k < 8; ++k)
            if ((h >> k) & 1U) xor_into(out + k * width, prefix, width);
    }
}

unsigned verify_batch(const OQS_SIG *alg, unsigned count, const uint8_t *messages,
                      const uint8_t *keys, const uint8_t *sigs) {
    unsigned passed = 0;
    for (unsigned i = 0; i < count; ++i)
        passed += OQS_SIG_verify(alg, messages + 32*i, 32, sigs + 2420*i,
                                 2420, keys + 1312*i) == 0;
    return passed;
}
'''


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def native_build(directory):
    # Use the exact liboqs already loaded by the Python signing fixture.
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        parts = line.split(maxsplit=5)
        if len(parts) == 6 and Path(parts[5]).name.startswith('liboqs.so'):
            paths.add(Path(parts[5]).resolve())
    require(len(paths) == 1, f'expected one mapped liboqs, found {paths}')
    library = paths.pop()
    cc = shutil.which('cc') or shutil.which('gcc')
    require(cc, 'C compiler unavailable')
    src = directory / 'columns.c'
    shared = directory / 'columns.so'
    src.write_text(NATIVE, encoding='utf-8')
    flags = ['-std=c11', '-O3', '-fPIC', '-shared']
    subprocess.run([cc, *flags, str(src), str(library), '-o', str(shared)], check=True)
    native = ct.CDLL(str(shared))
    native.project.argtypes = [ct.c_uint, ct.c_uint, ct.c_size_t, ct.c_char_p,
                               ct.c_char_p, ct.c_void_p, ct.c_void_p]
    native.project.restype = None
    native.verify_batch.argtypes = [ct.c_void_p, ct.c_uint, ct.c_char_p,
                                    ct.c_char_p, ct.c_char_p]
    native.verify_batch.restype = ct.c_uint
    stock = ct.CDLL(str(library))
    stock.OQS_SIG_new.argtypes = [ct.c_char_p]
    stock.OQS_SIG_new.restype = ct.c_void_p
    stock.OQS_SIG_free.argtypes = [ct.c_void_p]
    stock.OQS_SIG_free.restype = None
    stock.OQS_version.argtypes = []
    stock.OQS_version.restype = ct.c_char_p
    build = {'compiler': subprocess.check_output([cc, '--version'], text=True).splitlines()[0],
             'flags': flags, 'liboqs': stock.OQS_version().decode(), 'library': str(library)}
    return native, stock, build


def basis_check(native):
    width = 32
    rows = b''.join((1 << i).to_bytes(width, 'little') for i in range(256))
    out = ct.create_string_buffer(8 * width)
    prefix = ct.create_string_buffer(width)
    for h in range(256):
        expected = b''.join(sum(1 << i for i in range(256) if ((i ^ h) >> k) & 1)
                            .to_bytes(width, 'little') for k in range(8))
        for mode in (0, 1):
            native.project(mode, 1, width, rows, bytes([h]), out, prefix)
            require(out.raw == expected, f'basis mismatch at hidden={h}, mode={mode}')


def row_fixture():
    pieces = []
    expected = []
    holes = bytes((17 * t + 29) % 256 for t in range(TREES))
    tail_mask = (1 << (BITS % 8)) - 1 if BITS % 8 else 255
    for t, h in enumerate(holes):
        seed = b'Sitoshi/SR1H/gray-column-fixture/v1/' + bytes([t])
        chunk = bytearray(hashlib.shake_256(seed).digest(256 * WIDTH))
        for i in range(256):
            chunk[(i + 1) * WIDTH - 1] &= tail_mask
        # Python integers give an oracle independent of native byte loops.
        values = [int.from_bytes(chunk[i*WIDTH:(i+1)*WIDTH], 'little') for i in range(256)]
        for k in range(8):
            value = 0
            for i, row in enumerate(values):
                if ((i ^ h) >> k) & 1:
                    value ^= row
            expected.append(value.to_bytes(WIDTH, 'little'))
        pieces.append(chunk)
    return b''.join(pieces), holes, b''.join(expected)


def payment_fixture():
    messages, keys, sigs = [], [], []
    for i in range(PAYMENTS):
        msg = hashlib.sha256(b'Sitoshi/gray-scan/payment/' + i.to_bytes(4, 'big')).digest()
        with oqs.Signature('ML-DSA-44') as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
            require(len(pk) == 1312 and len(sig) == 2420 and signer.verify(msg, sig, pk),
                    f'stock payment fixture {i} failed')
        messages.append(msg)
        keys.append(pk)
        sigs.append(sig)
    require(len(set(keys)) == PAYMENTS, 'repeated payment key')
    return b''.join(messages), b''.join(keys), b''.join(sigs)


def measure(native, alg, payments, rows, holes, expected):
    out = ct.create_string_buffer(len(expected))
    prefix = ct.create_string_buffer(WIDTH)
    names = ('direct', 'gray', 'ml_dsa_44_batch')

    def run(name):
        started = time.thread_time_ns()
        if name == 'ml_dsa_44_batch':
            passed = native.verify_batch(alg, PAYMENTS, *payments)
        else:
            native.project(int(name == 'gray'), TREES, WIDTH, rows, holes, out, prefix)
        elapsed = time.thread_time_ns() - started
        if name == 'ml_dsa_44_batch':
            require(passed == PAYMENTS, 'stock batch verification failed')
        else:
            require(out.raw == expected, f'full-width mismatch for {name}')
        require(elapsed > 0, 'invalid CPU sample')
        return elapsed

    for name in names:
        run(name)
    orders = list(itertools.permutations(names)) * 2
    random.Random(1803).shuffle(orders)
    trials = []
    for order in orders:
        samples = {name: run(name) for name in order}
        trials.append({'order': list(order), 'thread_cpu_ns': samples})
    samples = [trial['thread_cpu_ns'] for trial in trials]
    median = statistics.median
    summary = {'direct_median_ms': median(s['direct'] for s in samples) / 1e6,
               'gray_median_ms': median(s['gray'] for s in samples) / 1e6,
               'median_paired_gray_over_direct': median(s['gray'] / s['direct'] for s in samples),
               'gray_faster_pairs': sum(s['gray'] < s['direct'] for s in samples),
               'stock_median_us_per_verify': median(s['ml_dsa_44_batch'] for s in samples) / (1000 * PAYMENTS),
               'median_gray_stage_over_128_stock_verifies': median(s['gray'] / s['ml_dsa_44_batch'] for s in samples)}
    return trials, summary


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'single-core affinity failed')
    payments = payment_fixture()
    with tempfile.TemporaryDirectory() as tmp:
        native, stock, build = native_build(Path(tmp))
        basis_check(native)
        rows, holes, expected = row_fixture()
        alg = stock.OQS_SIG_new(b'ML-DSA-44')
        require(alg, 'stock ML-DSA-44 unavailable')
        try:
            changed = bytes([payments[0][0] ^ 1]) + payments[0][1:]
            require(native.verify_batch(alg, PAYMENTS, changed, *payments[1:]) == PAYMENTS - 1,
                    'stock batch failed changed-message control')
            trials, summary = measure(native, alg, payments, rows, holes, expected)
        finally:
            stock.OQS_SIG_free(alg)
    report = {'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
              'scope': 'Warm standalone row-to-column reduction on public SHAKE fixtures in label order. Excludes PRG, tree parsing, corrections, field-key conversion and HMAC checks. No debit inferred.',
              'host': {'arch': platform.machine(), 'kernel': platform.release(), 'pinned_cpu': cpu, **build},
              'fixture': {'width_bits': BITS, 'row_bytes': WIDTH, 'trees': TREES,
                          'disclosed_rows_per_tree': 255, 'column_order': 'tree then bit, least significant first',
                          'hidden_labels': list(holes), 'gray_extra_scratch_bytes': WIDTH,
                          'basis_hidden_positions': 256, 'basis_one_hot_labels': 256,
                          'rows_sha256_including_hidden_placeholders': hashlib.sha256(rows).hexdigest(),
                          'expected_columns_sha256': hashlib.sha256(expected).hexdigest(),
                          'stock_payments': PAYMENTS, 'payment_corpus_sha256': hashlib.sha256(b''.join(payments)).hexdigest()},
              'clock': 'thread_time_ns, single native batch per call; output comparisons outside timer',
              'trials': trials, 'summary': summary}
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as f:
        tmp_path = Path(f.name)
        json.dump(report, f, indent=2, allow_nan=False)
        f.write('\n')
    try:
        require(json.loads(tmp_path.read_text(encoding='utf-8')) == report, 'dataset readback failed')
        os.replace(tmp_path, DATASET)
    finally:
        tmp_path.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)),
                      'columns_sha256': report['fixture']['expected_columns_sha256'], **summary}))


if __name__ == '__main__':
    main()
