"""Falcon-padded-512 first-disclosure transport experiment. Run from any directory.

The 897-byte funded key is canonical. The two research codecs are local to this
experiment. Each uses a one-byte format tag and an 870-byte payload. Bitcoin
transaction serialization and key commitments always use the restored key.
Use --archive on the Core pod to privately compile and append the measured result.
"""
import argparse
import ctypes
import hashlib
import itertools
import json
import os
from pathlib import Path
import statistics
import subprocess
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
Q = 12289
KEYS = 96
ALGORITHM = 'Falcon-padded-512'
GROUP_TAG = 0xa0
TERNARY_TAG = 0xa1
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
GROUPS = (17,) * 30 + (2,)
TRITS = (29,) * 17 + (19,)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def certificate():
    results = {}

    def check(name, formula, expected=z3.unsat):
        solver = z3.Solver()
        solver.add(formula)
        result = solver.check()
        require(result == expected, f'{name}: {result}')
        results[name] = str(result)

    digit, high, low, rank = z3.Ints('digit high low rank')
    check('ordinary_coefficient_split', z3.And(digit >= 0, digit < Q - 1, z3.Or(digit / 4096 >= 3, digit != 4096 * (digit / 4096) + digit % 4096)))
    check('ordinary_coefficient_inverse', z3.And(high >= 0, high < 3, low >= 0, low < 4096, z3.Or((4096 * high + low) / 4096 != high, (4096 * high + low) % 4096 != low)))
    check('exception_outside_three_trits', z3.And(high >= 0, high < 3, low >= 0, low < 4096, 4096 * high + low == Q - 1))
    for base, width, bits in [(3, 29, 46), (3, 19, 31), (Q, 17, 231), (Q, 2, 28)]:
        limit = base ** width
        name = f'base_{base}_digits_{width}'
        check(name + '_fit', z3.And(rank >= 0, rank < limit, rank >= 2 ** bits))
        check(name + '_short_control', z3.And(rank >= 0, rank < limit, rank >= 2 ** (bits - 1)), z3.sat)
    check('fast_mode_below_selector', z3.And(rank >= 0, rank < 2 ** (512 * 12 + 17 * 46 + 31), rank >= 2 ** 6959))
    check('group_mode_below_selector', z3.And(rank >= 0, rank < 2 ** (30 * 231 + 28), rank >= 2 ** 6959))
    remainder, limb = z3.Ints('remainder limb')
    dividend = remainder * 2 ** 32 + limb
    check('native_division_width', z3.And(remainder >= 0, remainder < Q, limb >= 0, limb < 2 ** 32, z3.Or(dividend >= 2 ** 64, dividend / Q >= 2 ** 32)))
    return results


def coefficients(pk):
    require(len(pk) == 897 and pk[0] == 9, 'unexpected Falcon public key header')
    value = int.from_bytes(pk[1:], 'big')
    digits = [(value >> (14 * (511 - i))) & 16383 for i in range(512)]
    require(max(digits) < Q, 'noncanonical funded coefficient')
    return digits


def ordinary(digits):
    value = 0
    for digit in digits:
        value = (value << 14) | digit
    return b'\x09' + value.to_bytes(896, 'big')


def pack_groups(digits, sizes, base):
    packed = offset = start = 0
    for count in sizes:
        group = 0
        for digit in reversed(digits[start:start + count]):
            group = group * base + digit
        packed |= group << offset
        offset += (base ** count - 1).bit_length()
        start += count
    require(start == len(digits), 'incomplete group schedule')
    return packed


def encodings(digits):
    grouped = pack_groups(digits, GROUPS, Q)
    if Q - 1 in digits:
        ternary = grouped | (1 << 6959)
    else:
        lows = sum((digit & 4095) << (12 * i) for i, digit in enumerate(digits))
        highs = pack_groups([digit >> 12 for digit in digits], TRITS, 3)
        ternary = lows | (highs << 6144)
    return (bytes([GROUP_TAG]) + grouped.to_bytes(870, 'little'), bytes([TERNARY_TAG]) + ternary.to_bytes(870, 'little'))


NATIVE = r'''
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <oqs/oqs.h>

namespace {
constexpr unsigned q = 12289;
using Digits = std::array<uint16_t, 512>;
uint64_t bits(const uint8_t* p, unsigned offset, unsigned count) {
    const unsigned shift = offset % 8;
    const unsigned bytes = (shift + count + 7) / 8;
    uint64_t v = 0;
    for (unsigned i = 0; i < bytes; ++i) v |= uint64_t(p[offset / 8 + i]) << (8 * i);
    return (v >> shift) & ((uint64_t(1) << count) - 1);
}
struct TritTable {
    uint16_t high[243][5];
    TritTable() {
        for (unsigned k = 0; k < 243; ++k) {
            unsigned t = k;
            for (unsigned j = 0; j < 5; ++j, t /= 3) high[k][j] = uint16_t((t % 3) << 12);
        }
    }
};
const TritTable table;

bool unpack_fast(const uint8_t* p, Digits& d) {
    if (p[869] & 0xe0) return false;
    for (unsigned i = 0; i < 256; ++i) {
        const uint8_t* s = p + 3 * i;
        d[2*i] = s[0] | ((s[1] & 15u) << 8);
        d[2*i+1] = (s[1] >> 4) | (unsigned(s[2]) << 4);
    }
    unsigned offset = 6144, pos = 0;
    while (pos < d.size()) {
        const unsigned count = std::min(29u, 512u - pos);
        const unsigned width = count == 29 ? 46 : 31;
        uint64_t v = bits(p, offset, width);
        offset += width;
        unsigned left = count;
        while (left >= 5) {
            const auto& chunk = table.high[v % 243];
            v /= 243;
            for (unsigned j = 0; j < 5; ++j) d[pos++] |= chunk[j];
            left -= 5;
        }
        for (unsigned j = 0; j < left; ++j, v /= 3) d[pos++] |= uint16_t((v % 3) << 12);
        if (v) return false;
    }
    return true;
}

bool unpack_groups(const uint8_t* p, Digits& d, bool require_exception) {
    if (p[869] & (require_exception ? 0x40 : 0xc0)) return false;
    unsigned offset = 0, pos = 0;
    bool exceptional = false;
    while (pos < d.size()) {
        const unsigned count = std::min(17u, 512u - pos);
        const unsigned width = count == 17 ? 231 : 28;
        const unsigned words = (width + 31) / 32;
        uint32_t limbs[8] = {};
        for (unsigned j = 0; j < words; ++j)
            limbs[j] = uint32_t(bits(p, offset + 32*j, std::min(32u, width - 32*j)));
        offset += width;
        unsigned used = words;
        for (unsigned j = 0; j < count; ++j) {
            uint64_t carry = 0;
            for (unsigned k = used; k > 0; --k) {
                const uint64_t v = (carry << 32) | limbs[k-1];
                limbs[k-1] = uint32_t(v / q);
                carry = v % q;
            }
            while (used && !limbs[used-1]) --used;
            d[pos++] = uint16_t(carry);
            exceptional |= carry == q - 1;
        }
        if (used) return false;
    }
    return !require_exception || exceptional;
}
}

extern "C" int decode(int mode, const uint8_t* wire, size_t length, uint8_t* out) {
    if (length != 871 || (mode != 1 && mode != 2) || wire[0] != (mode == 1 ? 0xa0 : 0xa1)) return 0;
    Digits d;
    const uint8_t* p = wire + 1;
    const bool fallback = mode == 2 && (p[869] & 0x80);
    if (mode == 1 || fallback) {
        if (!unpack_groups(p, d, fallback)) return 0;
    } else if (!unpack_fast(p, d)) return 0;
    *out++ = 9;
    for (unsigned i = 0; i < 512; i += 4) {
        const uint64_t v = (uint64_t(d[i]) << 42) | (uint64_t(d[i+1]) << 28) | (uint64_t(d[i+2]) << 14) | d[i+3];
        for (unsigned j = 0; j < 7; ++j) *out++ = uint8_t(v >> (48 - 8*j));
    }
    return 1;
}

extern "C" int verify_panel(int mode, size_t count, size_t payments, const uint8_t* keys, const uint8_t* messages, const uint8_t* signatures) {
    static OQS_SIG* algorithm = OQS_SIG_new("Falcon-padded-512");
    if (!algorithm || algorithm->length_public_key != 897 || algorithm->length_signature != 666 || payments > 4) return 0;
    uint8_t restored[897];
    for (size_t i = 0; i < count; ++i) {
        const uint8_t* pk = keys + i * (mode ? 871 : 897);
        if (mode) {
            if (!decode(mode, pk, 871, restored)) return 0;
            pk = restored;
        }
        for (size_t j = 0; j < payments; ++j) {
            const size_t index = 4*i+j;
            if (OQS_SIG_verify(algorithm, messages + 32*index, 32, signatures + 666*index, 666, pk) != OQS_SUCCESS) return 0;
        }
    }
    return 1;
}
'''


def bind(directory):
    source, lib = directory / 'codec.cpp', directory / 'codec.so'
    source.write_text(NATIVE, encoding='utf-8')
    subprocess.run(['g++', '-std=c++14', '-O3', '-fPIC', '-shared', str(source), '-o', str(lib), '-I/usr/local/include', '-L/usr/local/lib', '-Wl,-rpath,/usr/local/lib', '-loqs', '-pthread'], check=True)
    native = ctypes.CDLL(str(lib))
    native.decode.argtypes = [ctypes.c_int, ctypes.c_char_p, ctypes.c_size_t, ctypes.c_void_p]
    native.verify_panel.argtypes = [ctypes.c_int, ctypes.c_size_t, ctypes.c_size_t] + [ctypes.c_char_p] * 3
    native.decode.restype = native.verify_panel.restype = ctypes.c_int
    return native


def decoded(native, mode, data):
    out = ctypes.create_string_buffer(897)
    return out.raw if native.decode(mode, data, len(data), out) else None


def controls(native):
    d = [0] * 512
    for pos in range(512):
        d[pos] = Q - 1
        wire = encodings(d)[1]
        require(decoded(native, 2, wire) == ordinary(d), f'exception at {pos}')
        d[pos] = 0
    for digit in (0, 4095, 4096, 8191, 8192, Q - 2, Q - 1):
        d = [digit] * 512
        for mode, wire in enumerate(encodings(d), 1):
            require(decoded(native, mode, wire) == ordinary(d), f'boundary {digit}')
    zero = bytes(870)
    def candidate(value):
        return bytes([TERNARY_TAG]) + value.to_bytes(870, 'little')
    invalid = [candidate(0)[:-1], candidate(0) + b'\x00', bytes([GROUP_TAG]) + zero, candidate(1 << 6957), candidate(1 << 6959), candidate((1 << 6959) | (1 << 6958)), candidate((3 ** 29) << 6144), candidate((3 ** 19) << (6144 + 17 * 46)), candidate((1 << 6959) | Q ** 17), candidate((1 << 6959) | ((Q ** 2) << (30 * 231)) | (Q - 1))]
    require(all(decoded(native, 2, wire) is None for wire in invalid), 'accepted noncanonical input')
    return len(invalid)


def benchmark(native):
    keys = [bytearray() for _ in range(3)]
    messages, signatures = bytearray(), bytearray()
    exceptional = 0
    distinct = set()
    for i in range(KEYS):
        with oqs.Signature(ALGORITHM) as signer:
            pk = signer.generate_keypair()
            distinct.add(pk)
            d = coefficients(pk)
            grouped, ternary = encodings(d)
            exceptional += int(Q - 1 in d)
            for mode, key in enumerate([pk, grouped, ternary]):
                if mode:
                    require(decoded(native, mode, key) == pk, f'key {i} mode {mode}')
                keys[mode].extend(key)
            for j in range(4):
                msg = hashlib.sha256(b'Sitoshi/Falcon/ternary/' + i.to_bytes(4, 'big') + bytes([j])).digest()
                sig = signer.sign(msg)
                require(len(sig) == 666, 'signature framing')
                messages.extend(msg)
                signatures.extend(sig)
    require(len(distinct) == KEYS, 'duplicate panel key')
    keys = [bytes(key) for key in keys]
    messages, signatures = bytes(messages), bytes(signatures)
    orderings = list(itertools.permutations(range(3)))
    panels = {}
    for n in (1, 4):
        samples = [[], [], []]
        for mode in range(3):
            require(native.verify_panel(mode, KEYS, n, keys[mode], messages, signatures), 'warm-up verification')
        for r in range(18):
            for mode in orderings[r % len(orderings)]:
                start = time.thread_time_ns()
                ok = native.verify_panel(mode, KEYS, n, keys[mode], messages, signatures)
                elapsed = time.thread_time_ns() - start
                require(ok, 'timed verification')
                samples[mode].append(elapsed)
        def ratio(a, b):
            return statistics.median(x / y for x, y in zip(samples[a], samples[b]))
        panels[n] = {'ordinary_grouped_ternary_thread_ns': samples, 'ternary_over_ordinary': ratio(2, 0), 'grouped_over_ordinary': ratio(1, 0), 'ternary_over_grouped': ratio(2, 1)}
    return {'keys': KEYS, 'exceptional_keys': exceptional, 'payments_signed': KEYS * 4, 'ordinary_framed_key_bytes': KEYS * (3 + 897), 'research_framed_key_bytes': KEYS * (3 + 871), 'fixture_sha256': hashlib.sha256(keys[0] + messages + signatures).hexdigest(), 'timings': panels}


def archive(panel):
    import fcntl
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    marker = '// release-falcon-ternary-disclosure-v1'
    one, four = panel['timings'][1], panel['timings'][4]
    section = f'''\n\n{marker}
== Falcon first-disclosure decoding on one core

Turn 1379 restored 32 funded Falcon keys from 870-byte payloads. Its grouped decoder plus signature verification took 1.2166 times the ordinary verifier time for one payment per disclosure and 1.0539 times for four.

A second decoder separates 12 low bits from each coefficient and decodes five high ternary digits per table lookup. The coefficient 12,288 selects a grouped encoding of the entire key. Both forms occupy 870 payload bytes. One research format byte and a three-byte CompactSize give 874 bytes per framed disclosure. The ordinary framed key occupies 900 bytes.

The paired RunPod panel restored {panel['keys']} independently generated public keys byte for byte. Of those keys, {panel['exceptional_keys']} used the exceptional path. Across 18 rounds on one pinned core, the median paired ratios of ternary decoding plus verification to ordinary verification were {one['ternary_over_ordinary']:.5f} for one payment per disclosure and {four['ternary_over_ordinary']:.5f} for four. Against the same-run grouped decoder the corresponding ratios were {one['ternary_over_grouped']:.5f} and {four['ternary_over_grouped']:.5f}. Each payment used a 666-byte Falcon-padded-512 signature. These measurements cover public-key transport and host verification. Device RAM and physical leakage remain open. SIT-BIP-0002 R6.26 retains its frozen charges.

Turn 1382 separately measured complete single-spend SLH-DSA verification at 435.367 microseconds with stock liboqs, 133.072 with scalar FORS and 139.748 with eight-lane FORS. Turn 1377 measured 122.2248 milliseconds across 1,024 independent signatures using cross-key verification. The single-spend and cross-key panels answer different scheduling questions.
'''
    with tempfile.TemporaryDirectory(dir=draft.parent) as tmp:
        folder = Path(tmp)
        with draft.open('r+b') as handle:
            fcntl.flock(handle, fcntl.LOCK_EX)
            original = handle.read()
            if marker.encode() in original:
                return 'previous measured panel already archived'
            candidate = draft.parent / (folder.name + '.typ')
            try:
                candidate.write_bytes(original + section.encode())
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(folder / 'private.pdf')], cwd=ROOT, check=True)
                require(draft.read_bytes() == original, 'draft changed during private compile')
                handle.seek(0, os.SEEK_END)
                try:
                    handle.write(section.encode())
                    handle.flush()
                    os.fsync(handle.fileno())
                except BaseException:
                    handle.truncate(len(original))
                    raise
            finally:
                candidate.unlink(missing_ok=True)
    return 'measured panel appended after private compile'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    require(hashlib.sha256(public.read_bytes()).hexdigest() == PUBLIC_SHA, 'public v0.7 digest mismatch')
    facts = certificate()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as tmp:
        native = bind(Path(tmp))
        rejected = controls(native)
        panel = benchmark(native)
    record = {'status': 'PASS', 'algorithm': ALGORITHM, 'cpu': cpu, 'z3_version': z3.get_version_string(), 'certificate': facts, 'exception_positions_checked': 512, 'invalid_encodings_rejected': rejected, 'panel': panel, 'public_v07_sha256': PUBLIC_SHA}
    if args.archive:
        record['draft'] = archive(panel)
    print(json.dumps(record, sort_keys=True))


if __name__ == '__main__':
    main()
