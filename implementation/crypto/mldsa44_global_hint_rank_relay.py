"""Lossless relay coding for the FIPS 204 ML-DSA-44 hint tail.

Format: the original c_tilde and z bytes followed by one fixed-width unsigned
little-endian rank. Order subsets by cardinality, then by colexicographic
order on 256 * polynomial_index + coefficient_index. A relay peer restores
the stock signature before verification. Protocol negotiation is out of scope.
"""
import ctypes as ct
import hashlib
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

N = 1024
OMEGA = 80
TAIL = 84
STOCK = 2420
PREFIX = STOCK - TAIL
START = [0]
for count in range(OMEGA + 1):
    START.append(START[-1] + math.comb(N, count))
LIMIT = START[-1]
WIDTH = ((LIMIT - 1).bit_length() + 7) // 8
BYTE = ct.c_ubyte
PTR = ct.POINTER(BYTE)

NATIVE = r'''
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>

namespace {
constexpr int n = 1024, omega = 80, limbs = 14;
// Unsigned integers in base 2^32. One spare limb accommodates the
// intermediate product in the exact binomial recurrence.
struct Big {
    std::array<uint32_t, limbs> d{};
    int compare(const Big& b) const {
        for (int j = limbs - 1; j >= 0; --j) {
            if (d[j] != b.d[j]) return d[j] < b.d[j] ? -1 : 1;
        }
        return 0;
    }
    void add(const Big& b) {
        uint64_t carry = 0;
        for (int j = 0; j < limbs; ++j) {
            uint64_t x = uint64_t(d[j]) + b.d[j] + carry;
            d[j] = uint32_t(x);
            carry = x >> 32;
        }
        assert(!carry);
    }
    void subtract(const Big& b) {
        uint64_t borrow = 0;
        for (int j = 0; j < limbs; ++j) {
            uint64_t sub = uint64_t(b.d[j]) + borrow;
            uint64_t old = d[j];
            d[j] = uint32_t(old - sub);
            borrow = old < sub;
        }
        assert(!borrow);
    }
    void scale(unsigned num, unsigned den) {
        uint64_t carry = 0;
        for (int j = 0; j < limbs; ++j) {
            uint64_t x = uint64_t(d[j]) * num + carry;
            d[j] = uint32_t(x);
            carry = x >> 32;
        }
        assert(!carry && den);
        uint64_t rem = 0;
        for (int j = limbs - 1; j >= 0; --j) {
            uint64_t x = (rem << 32) | d[j];
            d[j] = uint32_t(x / den);
            rem = x % den;
        }
        assert(!rem);
    }
};
struct Tables {
    std::array<Big, omega + 2> start{};
    std::array<Big, omega + 1> first{};
    Tables() {
        Big count;
        count.d[0] = first[0].d[0] = 1;
        for (int k = 0; k <= omega; ++k) {
            start[k + 1] = start[k];
            start[k + 1].add(count);
            if (k < omega) {
                count.scale(n - k, k + 1);
                first[k + 1] = first[k];
                first[k + 1].scale(n - 1 - k, k + 1);
            }
        }
    }
};
const Tables tables;
using Mask = std::array<uint8_t, n / 8>;
bool marked(const Mask& mask, int i) { return (mask[i / 8] >> (i % 8)) & 1; }
void mark(Mask& mask, int i) { mask[i / 8] |= uint8_t(1u << (i % 8)); }
// At position i, cut = C(i,left) counts all subsets omitting i.
// When i < left the cut is zero and the remaining positions are forced.
void advance(Big& cut, int i, int left, bool take) {
    if (i && left > int(take)) cut.scale(take ? left : i - left, i);
}
}
extern "C" int encode(const uint8_t* tail, uint8_t* wire) {
    Mask mask{};
    int weight = 0;
    for (int poly = 0; poly < 4; ++poly) {
        int end = tail[omega + poly];
        if (end < weight || end > omega) return 0;
        for (int j = weight; j < end; ++j) {
            if (j > weight && tail[j - 1] >= tail[j]) return 0;
            mark(mask, poly * 256 + tail[j]);
        }
        weight = end;
    }
    for (int j = weight; j < omega; ++j) if (tail[j]) return 0;
    Big rank = tables.start[weight], cut = tables.first[weight];
    int left = weight;
    for (int i = n - 1; left && i >= 0; --i) {
        bool take = marked(mask, i);
        if (take) rank.add(cut);
        advance(cut, i, left, take);
        left -= int(take);
    }
    assert(left == 0);
    for (int j = 0; j < RANK_BYTES; ++j) wire[j] = uint8_t(rank.d[j / 4] >> (8 * (j % 4)));
    return 1;
}
extern "C" int decode(const uint8_t* wire, uint8_t* tail) {
    Big rank;
    for (int j = 0; j < RANK_BYTES; ++j) rank.d[j / 4] |= uint32_t(wire[j]) << (8 * (j % 4));
    if (rank.compare(tables.start[omega + 1]) >= 0) return 0;
    int weight = omega;
    while (rank.compare(tables.start[weight]) < 0) --weight;
    rank.subtract(tables.start[weight]);
    Big cut = tables.first[weight];
    Mask mask{};
    int left = weight;
    for (int i = n - 1; left && i >= 0; --i) {
        bool take = rank.compare(cut) >= 0;
        if (take) { mark(mask, i); rank.subtract(cut); }
        advance(cut, i, left, take);
        left -= int(take);
    }
    assert(!left && rank.compare(Big{}) == 0);
    std::memset(tail, 0, 84);
    int used = 0;
    for (int poly = 0; poly < 4; ++poly) {
        for (int j = 0; j < 256; ++j) if (marked(mask, poly * 256 + j)) tail[used++] = uint8_t(j);
        tail[omega + poly] = uint8_t(used);
    }
    return 1;
}
'''


def stock_tail(positions):
    ordered = sorted(positions)
    if len(set(ordered)) != len(ordered) or len(ordered) > OMEGA:
        raise ValueError('invalid subset')
    out = bytearray(TAIL)
    for j, p in enumerate(ordered):
        if not 0 <= p < N:
            raise ValueError('position outside polynomial vector')
        out[j] = p % 256
    for poly in range(4):
        out[OMEGA + poly] = sum(p < 256 * (poly + 1) for p in ordered)
    return bytes(out)


def oracle_rank(tail):
    begin = 0
    positions = []
    for poly, end in enumerate(tail[OMEGA:]):
        positions.extend(poly * 256 + p for p in tail[begin:end])
        begin = end
    if stock_tail(positions) != tail:
        raise ValueError('noncanonical stock hint')
    return START[len(positions)] + sum(math.comb(p, j) for j, p in enumerate(positions, 1))


def buffer(data):
    return (BYTE * len(data)).from_buffer_copy(data)


def checked_pair(lib, tail):
    raw = buffer(tail)
    packed = (BYTE * WIDTH)()
    restored = (BYTE * TAIL)()
    assert lib.encode(raw, packed) == 1
    assert int.from_bytes(bytes(packed), 'little') == oracle_rank(tail)
    assert lib.decode(packed, restored) == 1 and bytes(restored) == tail
    return raw, packed, restored


def restore_signature(lib, frame):
    if len(frame) != PREFIX + WIDTH:
        raise ValueError('relay frame length')
    tail = (BYTE * TAIL)()
    if not lib.decode(buffer(frame[PREFIX:]), tail):
        raise ValueError('unused rank')
    return frame[:PREFIX] + bytes(tail)


def controls(lib):
    rng = random.Random(0x20444)
    tested = 0
    for k in range(OMEGA + 1):
        for subset, expected in [(range(k), START[k]), (range(N - k, N), START[k + 1] - 1)]:
            raw = stock_tail(subset)
            assert oracle_rank(raw) == expected
            checked_pair(lib, raw)
            tested += 1
        checked_pair(lib, stock_tail(rng.sample(range(N), k)))
        tested += 1
    for invalid in (LIMIT, LIMIT + 1, (1 << (8 * WIDTH)) - 1):
        assert lib.decode(buffer(invalid.to_bytes(WIDTH, 'little')), (BYTE * TAIL)()) == 0
    for offsets, indices in [([81] * 4, []), ([1, 0, 1, 1], [1]), ([2] * 4, [3, 3]), ([2] * 4, [4, 3]), ([0] * 4, [1])]:
        raw = bytearray(TAIL)
        raw[:len(indices)] = bytes(indices)
        raw[OMEGA:] = bytes(offsets)
        assert lib.encode(buffer(raw), (BYTE * WIDTH)()) == 0
    frame = bytes(PREFIX + WIDTH)
    for malformed in (frame[:-1], frame + bytes(1)):
        try:
            restore_signature(lib, malformed)
        except ValueError:
            continue
        raise AssertionError('accepted variable-length relay frame')
    return tested


def timed_batch(op, pairs, decode):
    start = time.thread_time_ns()
    for raw, packed, restored in pairs:
        args = (packed, restored) if decode else (raw, packed)
        if op(*args) != 1:
            raise AssertionError('batch codec error')
    return time.thread_time_ns() - start


def main():
    assert __debug__ and WIDTH <= 14 * 4
    assert LIMIT * N < 1 << (32 * 14)
    assert (1 << (8 * (WIDTH - 1))) < LIMIT <= (1 << (8 * WIDTH))
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as tmp:
        src, so = Path(tmp) / 'hint.cpp', Path(tmp) / 'hint.so'
        src.write_text(NATIVE, encoding='utf-8')
        subprocess.run(['g++', '-std=c++11', '-O3', '-shared', '-fPIC', '-DRANK_BYTES=' + str(WIDTH), str(src), '-o', str(so)], check=True)
        lib = ct.CDLL(str(so))
        for op in (lib.encode, lib.decode):
            op.argtypes = [PTR, PTR]
            op.restype = ct.c_int
        ncontrols = controls(lib)
        samples, weights = [], []
        corpus = hashlib.sha256()
        for key_index in range(4):
            with oqs.Signature('ML-DSA-44') as signer, oqs.Signature('ML-DSA-44') as verifier:
                pk = signer.generate_keypair()
                corpus.update(pk)
                for index in range(16):
                    msg = hashlib.sha256(b'sitoshi/mldsa44/relay-hint/v1' + bytes([key_index, index])).digest()
                    sig = signer.sign(msg)
                    assert len(sig) == STOCK and verifier.verify(msg, sig, pk)
                    pair = checked_pair(lib, sig[PREFIX:])
                    frame = sig[:PREFIX] + bytes(pair[1])
                    restored = restore_signature(lib, frame)
                    assert restored == sig and verifier.verify(msg, restored, pk)
                    assert not verifier.verify(msg + b'!', restored, pk)
                    corpus.update(frame)
                    samples.append(pair)
                    weights.append(sig[-1])
        times = {'encode': [], 'decode': []}
        for rep in range(13):
            for name in (('decode', 'encode') if rep % 2 else ('encode', 'decode')):
                elapsed = timed_batch(getattr(lib, name), samples, name == 'decode')
                if rep:
                    times[name].append(elapsed)
        assert all(bytes(raw) == bytes(restored) for raw, _, restored in samples)
        print(json.dumps({'status': 'PASS', 'machine': platform.machine(), 'pinned_cpu': cpu,
                          'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
                          'liboqs_version': str(oqs.oqs_version()) if hasattr(oqs, 'oqs_version') else None,
                          'stock_bytes': STOCK, 'prefix_bytes': PREFIX, 'stock_hint_bytes': TAIL,
                          'legal_hint_sets': str(LIMIT), 'rank_bits': (LIMIT - 1).bit_length(),
                          'fixed_rank_bytes': WIDTH, 'relay_signature_bytes': PREFIX + WIDTH,
                          'saved_bytes_per_signature': STOCK - PREFIX - WIDTH,
                          'consensus_witness_wu_saved': 0, 'verified_signatures': len(samples),
                          'keypairs': 4, 'synthetic_valid_cases': ncontrols, 'hint_counts': weights,
                          'corpus_sha256': corpus.hexdigest(), 'raw_batch_thread_cpu_ns': times,
                          'median_us_per_tail_including_ctypes': {k: statistics.median(v) / len(samples) / 1000 for k, v in times.items()},
                          'scope': 'The width bound covers every canonical hint set in an independent fixed-width tail field. CPU covers the native tail codec and Python call overhead on resident buffers. Framing, peer negotiation, network latency, whole-device RAM and signature verification are outside the timed region.'}, sort_keys=True))


if __name__ == '__main__':
    main()
