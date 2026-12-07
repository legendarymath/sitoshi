"""Compare native and Python colex hint decoding on independent ML-DSA-44 payments.

Run with --save-corpus PATH to retain the public signatures. Run with --corpus PATH
on another host to replay exactly those bytes. The surrounding relay protocol must
supply each body length. The experiment uses the stock signature for verification.
"""
import argparse
import bisect
import ctypes as ct
import hashlib
import itertools
import json
import math
import os
import platform
import random
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs

ALG = 'ML-DSA-44'
UNIVERSE, LIMIT, PREFIX, SIG = 1024, 80, 2336, 2420
START = [0]
for count in range(LIMIT + 1):
    START.append(START[-1] + math.comb(UNIVERSE, count))
MAX_BODY = PREFIX + ((START[-1] - 1).bit_length() + 7) // 8

C_SOURCE = r'''
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

enum { U = 1024, K = 80, L = 7, PREFIX = 2336, SIG = 2420, MAX_BODY = 2387 };
typedef struct { uint64_t w[L]; } integer;
static integer choose[K + 1][U + 1], start[K + 2];

static integer add(integer a, const integer *b) {
    uint64_t carry = 0;
    for (int i = 0; i < L; ++i) {
        __uint128_t s = (__uint128_t)a.w[i] + b->w[i] + carry;
        a.w[i] = (uint64_t)s;
        carry = (uint64_t)(s >> 64);
    }
    if (carry) abort();
    return a;
}

static int compare(const integer *a, const integer *b) {
    for (int i = L - 1; i >= 0; --i) {
        if (a->w[i] < b->w[i]) return -1;
        if (a->w[i] > b->w[i]) return 1;
    }
    return 0;
}

static void subtract(integer *a, const integer *b) {
    uint64_t borrow = 0;
    for (int i = 0; i < L; ++i) {
        uint64_t x = a->w[i], y = b->w[i];
        a->w[i] = x - y - borrow;
        borrow = (x < y) || (borrow && x == y);
    }
    if (borrow) abort();
}

size_t init_tables(void) {
    for (int n = 0; n <= U; ++n) choose[0][n].w[0] = 1;
    for (int k = 1; k <= K; ++k)
        for (int n = k; n <= U; ++n)
            choose[k][n] = add(choose[k][n-1], &choose[k-1][n-1]);
    for (int k = 0; k <= K; ++k) start[k+1] = add(start[k], &choose[k][U]);
    return sizeof(choose) + sizeof(start);
}

int decode(const unsigned char *src, size_t size, unsigned char *out) {
    if (size < PREFIX || size > MAX_BODY) return 0;
    if (size > PREFIX && src[size-1] == 0) return 0;
    integer rank = {{0}};
    for (size_t i = 0; i < size-PREFIX; ++i)
        rank.w[i/8] |= (uint64_t)src[PREFIX+i] << (8*(i%8));
    if (compare(&rank, &start[K+1]) >= 0) return 0;
    int lo = 0, hi = K+1;
    while (hi-lo > 1) {
        int mid = (lo+hi)/2;
        if (compare(&start[mid], &rank) <= 0) lo = mid;
        else hi = mid;
    }
    int count = lo, upper = U;
    subtract(&rank, &start[count]);
    uint16_t positions[K];
    for (int j = count; j > 0; --j) {
        lo = j-1;
        hi = upper;
        while (hi-lo > 1) {
            int mid = (lo+hi)/2;
            if (compare(&choose[j][mid], &rank) <= 0) lo = mid;
            else hi = mid;
        }
        positions[j-1] = (uint16_t)lo;
        subtract(&rank, &choose[j][lo]);
        upper = lo;
    }
    for (int i = 0; i < L; ++i) if (rank.w[i]) return 0;
    memcpy(out, src, PREFIX);
    memset(out + PREFIX, 0, SIG-PREFIX);
    int index = 0;
    for (int row = 0; row < 4; ++row) {
        while (index < count && positions[index]/256 == row) {
            out[PREFIX+index] = (unsigned char)(positions[index]%256);
            ++index;
        }
        out[PREFIX+K+row] = (unsigned char)index;
    }
    return index == count;
}

int decode_batch(const unsigned char *src, const uint16_t *sizes, size_t count,
                 unsigned char *out) {
    for (size_t i = 0; i < count; ++i)
        if (!decode(src + i*MAX_BODY, sizes[i], out + i*SIG)) return 0;
    return 1;
}
'''


def packed_hint(positions):
    assert positions == sorted(set(positions)) and len(positions) <= LIMIT
    ends = [bisect.bisect_left(positions, 256 * row) for row in range(1, 5)]
    return bytes(p % 256 for p in positions) + bytes(LIMIT - len(positions)) + bytes(ends)


def rank_bytes(value):
    return value.to_bytes((value.bit_length() + 7) // 8, 'little')


def encode(sig):
    assert len(sig) == SIG
    slots, ends = sig[PREFIX:PREFIX + LIMIT], sig[-4:]
    positions = []
    previous = 0
    for row, end in enumerate(ends):
        assert previous <= end <= LIMIT
        positions.extend(row * 256 + p for p in slots[previous:end])
        previous = end
    assert packed_hint(positions) == sig[PREFIX:]
    value = START[len(positions)] + sum(math.comb(p, j) for j, p in enumerate(positions, 1))
    return sig[:PREFIX] + rank_bytes(value)


def python_decode(body):
    if not PREFIX <= len(body) <= MAX_BODY or (len(body) > PREFIX and body[-1] == 0):
        raise ValueError('invalid length or redundant high byte')
    rank = int.from_bytes(body[PREFIX:], 'little')
    if rank >= START[-1]:
        raise ValueError('unused ordinal')
    k = bisect.bisect_right(START, rank) - 1
    rank -= START[k]
    positions = [0] * k
    upper = UNIVERSE
    for j in range(k, 0, -1):
        lo, hi = j - 1, upper
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if math.comb(mid, j) <= rank:
                lo = mid
            else:
                hi = mid
        positions[j - 1] = upper = lo
        rank -= math.comb(lo, j)
    assert rank == 0
    return body[:PREFIX] + packed_hint(positions)


def load_native(directory):
    source, so = Path(directory) / 'decode.c', Path(directory) / 'decode.so'
    source.write_text(C_SOURCE)
    subprocess.run(['cc', '-O3', '-std=c11', '-fPIC', '-shared', str(source), '-o', str(so)], check=True)
    lib = ct.CDLL(str(so))
    lib.init_tables.argtypes, lib.init_tables.restype = [], ct.c_size_t
    lib.decode.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_void_p]
    lib.decode.restype = ct.c_int
    lib.decode_batch.argtypes = [ct.c_void_p, ct.POINTER(ct.c_uint16), ct.c_size_t, ct.c_void_p]
    lib.decode_batch.restype = ct.c_int
    return lib


def boundary_checks(lib):
    prefix = bytes((i % 251 for i in range(PREFIX)))
    ranks = {0, START[-1] - 1}
    for boundary in START[1:] + [256 ** n for n in range(MAX_BODY - PREFIX)]:
        ranks.update(v for v in (boundary - 1, boundary, boundary + 1) if 0 <= v < START[-1])
    rng = random.Random(2437)
    for k in range(LIMIT + 1):
        sig = prefix + packed_hint(sorted(rng.sample(range(UNIVERSE), k)))
        ranks.add(int.from_bytes(encode(sig)[PREFIX:], 'little'))
    out = ct.create_string_buffer(SIG)
    for rank in sorted(ranks):
        body = prefix + rank_bytes(rank)
        assert lib.decode(body, len(body), out) == 1
        assert out.raw == python_decode(body) and encode(out.raw) == body
    invalid = [prefix[:-1], prefix + b'\x00', prefix + b'\x01\x00', prefix + rank_bytes(START[-1]),
               prefix + b'\xff' * (MAX_BODY - PREFIX), prefix + b'\x01' * (MAX_BODY - PREFIX + 1)]
    for body in invalid:
        assert not lib.decode(body, len(body), out)
        try:
            python_decode(body)
        except ValueError:
            continue
        raise AssertionError('reference accepted invalid body')
    return len(ranks), len(invalid)


def public_corpus(path):
    if path:
        data = json.loads(Path(path).read_text())
        assert data['algorithm'] == ALG
        return [tuple(bytes.fromhex(x) for x in row) for row in data['public_records']]
    records = []
    for i in range(96):
        digest = hashlib.sha256(b'Sitoshi/native-colex/payment/' + i.to_bytes(4, 'big')).digest()
        with oqs.Signature(ALG) as signer:
            pk = signer.generate_keypair()
            records.append((pk, digest, signer.sign(digest)))
    return records


def measure(lib, records, verifier):
    assert len(records) == 96 and len({pk for pk, _, _ in records}) == len(records)
    assert len({msg for _, msg, _ in records}) == len(records)
    assert all(len(pk) == 1312 and len(msg) == 32 and len(sig) == SIG for pk, msg, sig in records)
    bodies = [encode(sig) for _, _, sig in records]
    plain = b''.join(sig for _, _, sig in records)
    lengths = (ct.c_uint16 * len(bodies))(*(len(b) for b in bodies))
    padded = b''.join(body.ljust(MAX_BODY, b'\x00') for body in bodies)
    out = ct.create_string_buffer(len(plain))

    def native():
        if not lib.decode_batch(padded, lengths, len(bodies), out):
            raise ValueError('native decoder rejected public record')
        return out.raw

    def python():
        return b''.join(python_decode(body) for body in bodies)

    def verify(flat):
        for i, (pk, msg, _) in enumerate(records):
            if not verifier.verify(msg, flat[i * SIG:(i + 1) * SIG], pk):
                raise ValueError('stock verification failed')

    assert native() == python() == plain
    verify(plain)
    for i, (pk, msg, sig) in enumerate(records):
        assert not verifier.verify(records[(i + 1) % len(records)][1], sig, pk)
        assert not verifier.verify(msg, bytes([sig[0] ^ 1]) + sig[1:], pk)

    paths = {'stock': lambda: plain, 'native_plus_stock': native, 'python_plus_stock': python}
    times = {name: [] for name in paths}
    for order in itertools.permutations(paths):
        for name in order:
            before = time.thread_time_ns()
            verify(paths[name]())
            times[name].append((time.thread_time_ns() - before) / len(records))
    native_extra = [a - b for a, b in zip(times['native_plus_stock'], times['stock'])]
    python_extra = [a - b for a, b in zip(times['python_plus_stock'], times['stock'])]
    return {'stock_body_bytes': len(plain), 'ranked_body_bytes': sum(map(len, bodies)),
            'saved_body_bytes': len(plain) - sum(map(len, bodies)),
            'encoded_min_max_bytes': [min(map(len, bodies)), max(map(len, bodies))],
            'byte_exact_records_per_decoder': len(records), 'negative_stock_checks': 2 * len(records),
            'thread_ns_per_payment': times,
            'median_thread_ns_per_payment': {k: statistics.median(v) for k, v in times.items()},
            'paired_median_added_ns': {'native': statistics.median(native_extra), 'python': statistics.median(python_extra)},
            'native_faster_than_python_rounds': sum(a < b for a, b in zip(times['native_plus_stock'], times['python_plus_stock']))}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--corpus', help='replay a saved public corpus')
    p.add_argument('--save-corpus', help='write the public corpus to a new file')
    args = p.parse_args()
    if not __debug__:
        raise RuntimeError('run with Python assertions enabled')
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    assert MAX_BODY == 2387
    records = public_corpus(args.corpus)
    corpus = json.dumps({'algorithm': ALG, 'public_records': [[v.hex() for v in row] for row in records]}, separators=(',', ':')).encode()
    with tempfile.TemporaryDirectory() as directory, oqs.Signature(ALG) as verifier:
        lib = load_native(directory)
        before = time.thread_time_ns()
        table_bytes = lib.init_tables()
        init_ns = time.thread_time_ns() - before
        valid, invalid = boundary_checks(lib)
        result = measure(lib, records, verifier)
    if args.save_corpus:
        with open(args.save_corpus, 'xb') as file:
            file.write(corpus)
    print(json.dumps(dict(result, status='PASS', algorithm=ALG, cpu=core, machine=platform.machine(),
                          liboqs=oqs.oqs_version(), python=platform.python_version(),
                          compiler=subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
                          corpus_sha256=hashlib.sha256(corpus).hexdigest(), native_source_sha256=hashlib.sha256(C_SOURCE.encode()).hexdigest(),
                          native_table_bytes=table_bytes, native_table_init_thread_ns=init_ns,
                          legal_boundary_records=valid, rejected_structural_records=invalid, max_legal_body_bytes=MAX_BODY,
                          scope='Warm single-core relay decoding and stock verification on public software signatures. Times include Python dispatch, signature slicing and batch output copies. Native input padding is in-memory scratch. Wire counts cover length-framed bodies only. Table allocation is reported separately from total process memory.')))


if __name__ == '__main__':
    main()
