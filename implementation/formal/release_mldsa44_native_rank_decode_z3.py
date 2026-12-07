"""Check a native ML-DSA-44 hint decoder and archive its first passing receipt.

Run from any directory with the Core pod Python, cc and Typst available.
The experimental frame uses CompactSize(payload length), the stock 2336-byte
prefix and one minimal unsigned big-endian rank. Zero occupies one byte.
"""
import ctypes
import hashlib
import itertools
import json
import math
import os
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
MARK = '// release-mldsa44-native-rank-decode-v1'
ALG = 'ML-DSA-44'
PREFIX = 2336
OFF = [0]
for population in range(81):
    OFF.append(OFF[-1] + math.comb(1024, population))

NATIVE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <assert.h>

typedef struct { uint64_t limb[7]; } Number;
static Number choose[81][1025];
static Number offset[82];

static void add(Number *out, const Number *a, const Number *b) {
    uint64_t carry = 0;
    for (int i = 0; i < 7; ++i) {
        __uint128_t sum = (__uint128_t)a->limb[i] + b->limb[i] + carry;
        out->limb[i] = (uint64_t)sum;
        carry = (uint64_t)(sum >> 64);
    }
    assert(carry == 0);
}

static int compare(const Number *a, const Number *b) {
    for (int i = 6; i >= 0; --i) {
        if (a->limb[i] < b->limb[i]) return -1;
        if (a->limb[i] > b->limb[i]) return 1;
    }
    return 0;
}

static void subtract(Number *a, const Number *b) {
    uint64_t borrow = 0;
    for (int i = 0; i < 7; ++i) {
        uint64_t original = a->limb[i];
        __uint128_t needed = (__uint128_t)b->limb[i] + borrow;
        a->limb[i] = original - (uint64_t)needed;
        borrow = (__uint128_t)original < needed;
    }
    assert(borrow == 0);
}

size_t init_table(void) {
    for (int n = 0; n <= 1024; ++n) choose[0][n].limb[0] = 1;
    for (int k = 1; k <= 80; ++k) {
        for (int n = k; n <= 1024; ++n)
            add(&choose[k][n], &choose[k][n-1], &choose[k-1][n-1]);
    }
    for (int k = 0; k <= 80; ++k)
        add(&offset[k+1], &offset[k], &choose[k][1024]);
    return sizeof(choose) + sizeof(offset);
}

int decode(const uint8_t *wire, size_t length, uint8_t *hint) {
    if (!length || length > 51 || (length > 1 && !wire[0])) return 0;
    Number rank = {{0}};
    for (size_t i = 0; i < length; ++i)
        rank.limb[i/8] |= (uint64_t)wire[length-1-i] << (8*(i%8));
    if (compare(&rank, &offset[81]) >= 0) return 0;
    int lo = 0, hi = 80;
    while (lo < hi) {
        int mid = (lo + hi + 1)/2;
        if (compare(&offset[mid], &rank) <= 0) lo = mid;
        else hi = mid - 1;
    }
    int count = lo;
    subtract(&rank, &offset[count]);
    int positions[80];
    int ceiling = 1023;
    for (int k = count; k > 0; --k) {
        lo = k-1;
        hi = ceiling;
        while (lo < hi) {
            int mid = (lo + hi + 1)/2;
            if (compare(&choose[k][mid], &rank) <= 0) lo = mid;
            else hi = mid-1;
        }
        positions[k-1] = lo;
        subtract(&rank, &choose[k][lo]);
        ceiling = lo-1;
    }
    memset(hint, 0, 84);
    int used = 0;
    for (int row = 0; row < 4; ++row) {
        while (used < count && positions[used] / 256 == row) {
            hint[used] = (uint8_t)(positions[used] % 256);
            ++used;
        }
        hint[80+row] = (uint8_t)used;
    }
    return 1;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def replay_archive():
    previous = Path(__file__).with_name('release_joint_disclosure_amortization_z3.py')
    result = subprocess.run([sys.executable, str(previous)], cwd=ROOT, check=True,
                            stdout=subprocess.PIPE, text=True)
    for line in reversed(result.stdout.splitlines()):
        if not line.startswith('{'):
            continue
        row = json.loads(line)
        if row.get('status') != 'passed' or 'formats' not in row:
            continue
        counts = [row['formats'][fmt]['first_strict_saving_one_group'] for fmt in ('fixed', 'prefixed')]
        require(counts == [322, 644], 'T2637 disclosure thresholds changed')
        require(row['T2632_fixed_rank_B'] == 51 and row['T2619_unsat_cases'] == 23,
                'archived ML-DSA or SIT-BIP-0002 result changed')
        require(row['manifest_pdfs_checked'] >= 13, 'incomplete release manifest replay')
        return {'T2637_thresholds': counts, 'T2632_fixed_rank_B': 51,
                'T2619_unsat_cases': 23, 'manifest_PDFs': row['manifest_pdfs_checked']}
    raise RuntimeError('missing T2637 passing receipt')


def formal_checks():
    rank = z3.Int('rank')

    def search(lo, hi):
        if lo == hi:
            return lo
        mid = (lo + hi + 1) // 2
        return z3.If(rank < OFF[mid], search(lo, mid-1), search(mid, hi))

    count = search(0, 80)
    violation = z3.Or(*[z3.And(OFF[k] <= rank, rank < OFF[k+1], count != k) for k in range(81)])
    solver = z3.Solver()
    solver.add(violation)
    require(solver.check() == z3.unsat, 'population dispatch')
    a, b = z3.BitVecs('a b', 64)
    incoming = z3.BitVec('incoming', 1)
    wide_b = z3.ZeroExt(1, b) + z3.ZeroExt(64, incoming)
    difference = z3.ZeroExt(1, a) - wide_b
    borrow = z3.ULT(z3.ZeroExt(1, a), wide_b)
    native_word = a - z3.Extract(63, 0, wide_b)
    reconstructed = z3.Concat(z3.If(borrow, z3.BitVecVal(1, 1), z3.BitVecVal(0, 1)), native_word)
    solver = z3.Solver()
    solver.add(reconstructed != difference)
    require(solver.check() == z3.unsat, 'limb subtraction with incoming borrow')
    require((OFF[-1]-1).bit_length() <= 408 and OFF[-1] > 1 << 400, 'rank byte bound')


def rank_bytes(value):
    return value.to_bytes(max(1, (value.bit_length()+7)//8), 'big')


def stock_hint(positions):
    ends = [sum(p < bound for p in positions) for bound in (256, 512, 768, 1024)]
    return bytes(p % 256 for p in positions) + bytes(80-len(positions)) + bytes(ends)


def encode(hint):
    require(len(hint) == 84, 'stock hint size')
    positions = []
    start = 0
    for row, end in enumerate(hint[80:]):
        require(start <= end <= 80, 'stock hint boundary')
        positions.extend(row*256 + index for index in hint[start:end])
        start = end
    require(positions == sorted(set(positions)) and hint == stock_hint(positions), 'noncanonical stock hint')
    return rank_bytes(OFF[len(positions)] + sum(math.comb(p, k) for k, p in enumerate(positions, 1)))


def python_decode(wire):
    if not 1 <= len(wire) <= 51 or (len(wire) > 1 and wire[0] == 0):
        raise ValueError('rank length')
    value = int.from_bytes(wire, 'big')
    if value >= OFF[-1]:
        raise ValueError('rank range')
    from bisect import bisect_right
    count = bisect_right(OFF, value)-1
    value -= OFF[count]
    positions = [0]*count
    ceiling = 1023
    for k in range(count, 0, -1):
        lo, hi = k-1, ceiling
        while lo < hi:
            mid = (lo+hi+1)//2
            if math.comb(mid, k) <= value:
                lo = mid
            else:
                hi = mid-1
        positions[k-1] = lo
        value -= math.comb(lo, k)
        ceiling = lo-1
    return stock_hint(positions)


def load_decoder(directory):
    source = directory/'rank.c'
    library = directory/'rank.so'
    source.write_text(NATIVE, encoding='utf-8')
    subprocess.run(['cc', '-std=gnu11', '-O2', '-shared', '-fPIC', str(source), '-o', str(library)], check=True)
    lib = ctypes.CDLL(str(library))
    lib.init_table.argtypes = []
    lib.init_table.restype = ctypes.c_size_t
    lib.decode.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.POINTER(ctypes.c_ubyte)]
    lib.decode.restype = ctypes.c_int
    start = time.process_time_ns()
    size = lib.init_table()
    init_ms = (time.process_time_ns()-start)/1e6
    out = (ctypes.c_ubyte * 84)()

    def decode(wire):
        if not lib.decode(wire, len(wire), out):
            raise ValueError('invalid rank')
        return bytes(out)

    return decode, size, init_ms


def boundary_controls(native):
    cases = 0
    for k in range(81):
        for positions, value in ((list(range(k)), OFF[k]), (list(range(1024-k, 1024)), OFF[k+1]-1)):
            expected = stock_hint(positions)
            wire = rank_bytes(value)
            require(encode(expected) == wire and native(wire) == python_decode(wire) == expected,
                    'cardinality endpoint mismatch')
            cases += 1
    invalid = [b'', bytes(2), bytes([0, 1]), bytes([1])*52, rank_bytes(OFF[-1]), bytes([255])*51]
    for wire in invalid:
        for decoder in (native, python_decode):
            try:
                decoder(wire)
            except ValueError:
                continue
            raise RuntimeError('invalid rank accepted')
    return {'endpoint_checks': cases, 'invalid_encodings_per_decoder': len(invalid)}


def frame(payload):
    require(253 <= len(payload) <= 65535, 'unexpected CompactSize class')
    return b'\xfd' + len(payload).to_bytes(2, 'little') + payload


def payload(wire):
    if wire[:1] != b'\xfd' or int.from_bytes(wire[1:3], 'little') != len(wire)-3 or len(wire)-3 < 253:
        raise ValueError('invalid frame')
    return wire[3:]


def fixture(native):
    rows = []
    with oqs.Signature(ALG) as verifier:
        for group in range(16):
            with oqs.Signature(ALG) as signer:
                key = signer.generate_keypair()
                for payment in range(64):
                    msg = hashlib.sha256(f'Sitoshi/native-rank/v1/{group}/{payment}'.encode()).digest()
                    sig = signer.sign(msg)
                    require(len(sig) == 2420, 'unexpected stock signature size')
                    wire = encode(sig[PREFIX:])
                    require(native(wire) == python_decode(wire) == sig[PREFIX:], 'stock suffix mismatch')
                    restored = sig[:PREFIX] + native(wire)
                    require(restored == sig and verifier.verify(msg, restored, key), 'stock signature replay')
                    if payment == 0:
                        wrong = bytes([msg[0]^1]) + msg[1:]
                        require(not verifier.verify(wrong, restored, key), 'payment binding')
                    rows.append((msg, key, frame(sig), frame(sig[:PREFIX]+wire)))
    return rows


def benchmark(rows, native):
    decoders = {'stock': None, 'python_rank': python_decode, 'native_rank': native}
    rounds = []
    with oqs.Signature(ALG) as verifier:
        def receive(mode, batch):
            decoder = decoders[mode]
            for msg, key, stock, ranked in batch:
                body = payload(ranked if decoder else stock)
                sig = body[:PREFIX] + decoder(body[PREFIX:]) if decoder else body
                if not verifier.verify(msg, sig, key):
                    raise RuntimeError('timed verification failed')

        for mode in decoders:
            receive(mode, rows[:32])
        for order in itertools.permutations(decoders):
            times = {}
            for mode in order:
                start = time.process_time_ns()
                receive(mode, rows)
                times[mode] = time.process_time_ns()-start
            rounds.append(times)
    def ratio(left, right):
        return statistics.median(row[left]/row[right] for row in rounds)
    return {'rounds_cpu_ns': rounds, 'native_to_stock': ratio('native_rank', 'stock'),
            'python_to_stock': ratio('python_rank', 'stock'), 'native_to_python': ratio('native_rank', 'python_rank')}


def archive(receipt):
    import fcntl
    lock = os.open(DRAFT.parent, os.O_RDONLY)
    try:
        fcntl.flock(lock, fcntl.LOCK_EX)
        original = DRAFT.read_bytes()
        if MARK.encode() in original:
            return 'first passing receipt already archived'
        size = receipt['framed_bytes'][-1]
        times = receipt['timing']
        lines = [MARK, '== Native decoding of ML-DSA-44 hint ranks',
                 f"On one pinned Core pod CPU, 1,024 signatures from 16 keys used {size['stock_B']:,} stock relay bytes and {size['rank_B']:,} ranked relay bytes, including each CompactSize length. Both decoders recovered every stock signature byte for byte.",
                 f"Across six balanced timing orders, the median paired receive-and-verify CPU ratio to stock was {times['native_to_stock']:.5f} for native decoding and {times['python_to_stock']:.5f} for table-free Python decoding. Both paths used the same frames and stock liboqs verifier. The native lookup tables occupied {receipt['native_table_B']:,} static bytes and took {receipt['native_init_cpu_ms']:.3f} ms of process CPU time to initialize outside the timing rounds.",
                 'Z3 checked rank population selection and word subtraction with borrow. Endpoint tests covered both ends of all 81 population intervals. The T2637 replay reproduced the 51-byte rank bound, 23 wallet-tree checks and both disclosure thresholds.',
                 'These measurements cover experimental relay framing and warm host verification. Physical verifier pricing and the R6.5 veto remain open.']
        candidate = original + ('\n\n'+'\n\n'.join(lines)+'\n').encode()
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
            staged = Path(out.name)
            out.write(candidate)
        try:
            with tempfile.TemporaryDirectory() as temp:
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(temp)/'preview.pdf')], check=True)
            require(DRAFT.read_bytes() == original, 'concurrent draft edit during preview')
            shutil.copymode(DRAFT, staged)
            os.replace(staged, DRAFT)
        finally:
            staged.unlink(missing_ok=True)
        return 'first passing receipt archived after preview compile'
    finally:
        os.close(lock)


def main():
    replay = replay_archive()
    formal_checks()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as temp:
        native, table_bytes, init_ms = load_decoder(Path(temp))
        controls = boundary_controls(native)
        rows = fixture(native)
        timing = benchmark(rows, native)
    sizes = [{'payments': n, 'stock_B': sum(len(r[2]) for r in rows[:n]),
              'rank_B': sum(len(r[3]) for r in rows[:n])} for n in (16, 64, 256, 1024)]
    require(sizes[-1]['stock_B'] == 2481152, 'stock byte baseline')
    require(all(len(r[3]) <= 2390 for r in rows), 'worst framed bound')
    receipt = {'status': 'passed', 'cpu': cpu, 'archive_replay': replay, 'controls': controls,
               'stock_signatures_reconstructed': len(rows), 'changed_payments_rejected': 16,
               'native_table_B': table_bytes, 'native_init_cpu_ms': init_ms, 'framed_bytes': sizes,
               'timing': timing, 'scope': 'Warm one-core host process CPU including Python framing, native FFI where applicable, reconstruction and stock verification. Table bytes cover static lookup arrays. Fresh keys and signatures. No physical-device or consensus price result.'}
    receipt['draft'] = archive(receipt)
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()
