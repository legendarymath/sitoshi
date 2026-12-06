"""Measure an integer range code for the canonical ML-DSA-44 hint field.

The experimental relay item has a known outer length. Its first 2336 bytes
are stock signature bytes. The rest is one MSB-first bitstream. Encode the
positive integer 81-h with Elias gamma, where h is the total number of hints.
Visit the 1024 coefficient positions in polynomial order. At each position,
assign the lower floor(width * hints_left / positions_left) interval values
to a present hint. Use inclusive 32-bit arithmetic-coding intervals, ordinary
quarter-range underflow handling, and zero fill in the last octet. The decoder
requires the unique encoder output, including its exact length and padding.

Run with python3 on the council pod. liboqs receives the stock signature.
"""
import ctypes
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


NATIVE = r'''
#include <cstdint>
#include <cstring>

using u8 = std::uint8_t;
using u32 = std::uint32_t;
using u64 = std::uint64_t;
constexpr u32 quarter = u32(1) << 30;
constexpr u32 half = u32(1) << 31;
constexpr unsigned capacity = 51;

struct Writer {
    u8 bytes[capacity]{};
    unsigned bits = 0;
    void put(unsigned bit) {
        if (bits < 8 * capacity && bit)
            bytes[bits / 8] |= u8(1u << (7 - bits % 8));
        ++bits;
    }
};

struct Reader {
    const u8* bytes;
    unsigned size;
    unsigned bits;
    unsigned get() {
        const unsigned i = bits++;
        return i / 8 < size ? (bytes[i / 8] >> (7 - i % 8)) & 1u : 0u;
    }
};

static u32 split(u32 low, u32 high, unsigned left, unsigned positions) {
    const u64 width = u64(high) - low + 1;
    return u32(low + width * left / positions);
}

// The caller supplies 84 readable stock bytes and 51 writable relay bytes.
extern "C" int encode_tail(const u8* tail, u8* out) {
    u8 present[1024]{};
    unsigned used = 0;
    for (unsigned row = 0; row < 4; ++row) {
        const unsigned end = tail[80 + row];
        if (end < used || end > 80) return 0;
        int previous = -1;
        while (used < end) {
            const int column = tail[used++];
            if (column <= previous) return 0;
            present[256 * row + unsigned(column)] = 1;
            previous = column;
        }
    }
    for (unsigned i = used; i < 80; ++i) if (tail[i]) return 0;
    Writer writer;
    const unsigned count_code = 81 - used;
    int exponent = 0;
    for (unsigned t = count_code; t > 1; t >>= 1) ++exponent;
    for (int i = 0; i < exponent; ++i) writer.put(0);
    for (int i = exponent; i >= 0; --i) writer.put((count_code >> i) & 1);

    u32 low = 0, high = UINT32_MAX;
    unsigned pending = 0;
    auto emit = [&](unsigned bit) {
        writer.put(bit);
        while (pending) { writer.put(1 - bit); --pending; }
    };
    unsigned left = used;
    for (unsigned i = 0; i < 1024; ++i) {
        const unsigned positions = 1024 - i;
        if (!left || left == positions) break;
        const u32 cut = split(low, high, left, positions);
        if (present[i]) { high = cut - 1; --left; }
        else low = cut;
        for (;;) {
            if (high < half) emit(0);
            else if (low >= half) {
                emit(1); low -= half; high -= half;
            } else if (low >= quarter && high < 3 * quarter) {
                ++pending; low -= quarter; high -= quarter;
            } else break;
            low <<= 1;
            high = (high << 1) | 1u;
        }
    }
    ++pending;
    emit(low < quarter ? 0 : 1);
    const unsigned size = (writer.bits + 7) / 8;
    if (size > capacity) return 0;
    std::memcpy(out, writer.bytes, size);
    return int(size);
}

// Publish the stock tail only after its canonical re-encoding matches.
extern "C" int decode_tail(const u8* wire, unsigned size, u8* out) {
    if (!size || size > capacity) return 0;
    Reader reader{wire, size, 0};
    unsigned exponent = 0;
    while (!reader.get()) if (++exponent > 6) return 0;
    unsigned count_code = 1;
    for (unsigned i = 0; i < exponent; ++i)
        count_code = (count_code << 1) | reader.get();
    if (count_code > 81) return 0;
    unsigned left = 81 - count_code;
    u32 low = 0, high = UINT32_MAX, value = 0;
    for (unsigned i = 0; i < 32; ++i) value = (value << 1) | reader.get();
    u8 tail[84]{};
    unsigned used = 0;
    for (unsigned i = 0; i < 1024; ++i) {
        const unsigned positions = 1024 - i;
        bool present = left == positions;
        if (left && left < positions) {
            const u32 cut = split(low, high, left, positions);
            present = value < cut;
            if (present) high = cut - 1;
            else low = cut;
            for (;;) {
                u32 offset;
                if (high < half) offset = 0;
                else if (low >= half) offset = half;
                else if (low >= quarter && high < 3 * quarter) offset = quarter;
                else break;
                low = (low - offset) << 1;
                high = ((high - offset) << 1) | 1u;
                value = ((value - offset) << 1) | reader.get();
            }
        }
        if (present) { tail[used++] = u8(i % 256); --left; }
        if (i % 256 == 255) tail[80 + i / 256] = u8(used);
    }
    u8 canonical[capacity];
    if (encode_tail(tail, canonical) != int(size)) return 0;
    if (std::memcmp(canonical, wire, size)) return 0;
    std::memcpy(out, tail, sizeof(tail));
    return 1;
}
'''


def width_certificate():
    # At each normalized step W >= 2^30. A nonempty ideal child has
    # width >= W/1024. Integer rounding therefore preserves at least
    # (1 - 2^-20) of that child's ideal width. Over <=1024 steps,
    # Bernoulli's inequality bounds the retained fraction above 1/2.
    # The ideal branch probabilities multiply to 1/C(1024,h).
    # Each normalization doubles width and the final width is <=2^32.
    # Hence normalizations < log2(C) + 1. Termination spends two more
    # bits including the settlement of all deferred underflow bits.
    assert (1 << 20) - 1024 > (1 << 19)
    bounds = []
    for h in range(81):
        header = 2 * (81 - h).bit_length() - 1
        ceil_log_c = (math.comb(1024, h) - 1).bit_length()
        bounds.append(header + ceil_log_c + 3)
    assert max(bounds) <= 51 * 8
    return {'upper_bound_bits': max(bounds), 'worst_bound_counts': [h for h, b in enumerate(bounds) if b == max(bounds)], 'counts_checked': len(bounds)}


def stock_tail(points):
    ordered = sorted(points)
    columns = bytes(p % 256 for p in ordered)
    ends = bytes(sum(p < end for p in ordered) for end in (256, 512, 768, 1024))
    return columns.ljust(80, b'\0') + ends


def positions(tail):
    result = []
    begin = 0
    for row, end in enumerate(tail[80:]):
        result.extend(256 * row + col for col in tail[begin:end])
        begin = end
    assert stock_tail(result) == tail
    return result


def oracle(points):
    # Independent encoder using a half-open interval and unbounded integers.
    selected = set(points)
    left = len(selected)
    code = bin(81 - left)[2:]
    bits = [0] * (len(code) - 1) + [int(c) for c in code]
    lo, end, debt = 0, 2**32, 0
    q = 2**30
    for i in range(1024):
        n = 1024 - i
        if left in (0, n):
            break
        cut = lo + (end - lo) * left // n
        if i in selected:
            end, left = cut, left - 1
        else:
            lo = cut
        while True:
            if end <= 2*q or lo >= 2*q:
                bit = int(lo >= 2*q)
                bits.extend([bit] + [1-bit] * debt)
                debt, offset = 0, bit * 2*q
            elif lo >= q and end <= 3*q:
                debt, offset = debt + 1, q
            else:
                break
            lo, end = 2 * (lo - offset), 2 * (end - offset)
    bit = int(lo >= q)
    bits.extend([bit] + [1-bit] * (debt + 1))
    bits.extend([0] * (-len(bits) % 8))
    return bytes(sum(b << (7-j) for j, b in enumerate(bits[i:i+8])) for i in range(0, len(bits), 8))


def rank_control(points, offsets):
    # Same external length information as the range codec. Use one byte
    # for rank zero. This comparison measures byte counts only.
    rank = offsets[len(points)] + sum(math.comb(p, j) for j, p in enumerate(points, 1))
    return max(1, (rank.bit_length() + 7) // 8)


def run(lib):
    enc, dec = lib.encode_tail, lib.decode_tail
    enc.argtypes = [ctypes.c_char_p, ctypes.c_void_p]
    dec.argtypes = [ctypes.c_char_p, ctypes.c_uint, ctypes.c_void_p]
    enc.restype = dec.restype = ctypes.c_int
    packed, restored = ctypes.create_string_buffer(51), ctypes.create_string_buffer(84)

    def check(tail):
        expected = oracle(positions(tail))
        size = enc(tail, packed)
        assert 0 < size <= 51 and expected == packed.raw[:size]
        assert dec(expected, size, restored) and restored.raw == tail
        assert not dec(expected + b'\0', size + 1, restored)
        return expected

    rng = random.Random(1778)
    synthetic = 0
    for h in range(81):
        for pts in (range(h), range(1024-h, 1024), rng.sample(range(1024), h)):
            check(stock_tail(pts))
            synthetic += 1
    empty = check(stock_tail([]))
    assert not dec(empty[:-1] + bytes([empty[-1] ^ 1]), len(empty), restored)
    assert not dec(b'', 0, restored)
    for bad in (b'\x01' + bytes(83), bytes(80) + bytes([2, 2, 2, 2]), bytes(80) + bytes([0, 0, 0, 81]), bytes(80) + bytes([1, 0, 0, 0])):
        assert not enc(bad, packed)

    offsets = [0]
    for h in range(80):
        offsets.append(offsets[-1] + math.comb(1024, h))
    samples, ranks, counts = [], [], []
    corpus = hashlib.sha256()
    with oqs.Signature('ML-DSA-44') as verifier:
        for key_id in range(4):
            with oqs.Signature('ML-DSA-44') as signer:
                pk = signer.generate_keypair()
                corpus.update(pk)
                for j in range(16):
                    msg = b'Sitoshi ML-DSA relay range test\0' + bytes([key_id, j])
                    sig = signer.sign(msg)
                    assert len(sig) == 2420
                    wire = check(sig[2336:])
                    assert dec(wire, len(wire), restored)
                    rebuilt = sig[:2336] + restored.raw
                    assert rebuilt == sig and verifier.verify(msg, rebuilt, pk)
                    corpus.update(sig)
                    pts = positions(restored.raw)
                    samples.append((sig[2336:], wire))
                    ranks.append(rank_control(pts, offsets))
                    counts.append(len(pts))

    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    def batch(mode):
        if mode == 'encode':
            for tail, wire in samples:
                assert enc(tail, packed) == len(wire)
        else:
            for _, wire in samples:
                assert dec(wire, len(wire), restored) == 1
    modes = ['encode', 'decode']
    raw = {k: [] for k in modes}
    for k in modes:
        batch(k)
    for trial in range(12):
        for k in (modes if trial % 2 == 0 else modes[::-1]):
            start = time.thread_time_ns()
            batch(k)
            raw[k].append(time.thread_time_ns() - start)
    sizes = [len(w) for _, w in samples]
    return {'status': 'PASS', 'liboqs': oqs.oqs_version(), 'arch': platform.machine(), 'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0], 'pinned_cpu': cpu, 'width_certificate': width_certificate(), 'synthetic_cases': synthetic, 'verified_signatures': len(samples), 'corpus_sha256': corpus.hexdigest(), 'hint_counts': counts, 'range_tail_bytes': sizes, 'variable_rank_tail_bytes': ranks, 'median_relay_signature_bytes': 2336 + statistics.median(sizes), 'median_bytes_saved_vs_fixed_51': statistics.median(51-s for s in sizes), 'median_bytes_saved_vs_variable_rank': statistics.median(r-s for r, s in zip(ranks, sizes)), 'median_us_per_tail': {k: statistics.median(v) / (1000 * len(samples)) for k, v in raw.items()}, 'raw_batch_thread_cpu_ns': raw, 'consensus_wu_saved': 0, 'scope': 'Fresh stock signatures. Size comparison uses the same corpus and known relay-item length. Timings include the Python loop, ctypes call and native codec on resident buffers. Decode includes canonical re-encoding. The variable-rank control supplies sizes only. Peer framing, device RAM and liboqs verification are outside the timer.'}


def main():
    if not __debug__:
        raise RuntimeError('Verification requires Python assertions')
    width_certificate()
    with tempfile.TemporaryDirectory() as directory:
        src = Path(directory) / 'range.cpp'
        so = Path(directory) / 'range.so'
        src.write_text(NATIVE, encoding='utf-8')
        subprocess.run(['g++', '-std=c++11', '-O3', '-fPIC', '-shared', str(src), '-o', str(so)], check=True)
        print(json.dumps(run(ctypes.CDLL(str(so))), sort_keys=True))


if __name__ == '__main__':
    main()
