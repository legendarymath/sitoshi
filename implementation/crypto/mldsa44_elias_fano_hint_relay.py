"""Lossless ML-DSA-44 relay payload experiment. Run with python3 on the Core pod."""
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import tempfile
import time

import oqs

PREFIX = 2336
SIZE = 2420
KEYS = 96
C_SOURCE = r'''
#include <stddef.h>
#include <stdint.h>
#include <string.h>

enum { PREFIX = 2336, SIZE = 2420, OMEGA = 80, ROWS = 4 };

static unsigned width(unsigned n) {
    unsigned w = 0;
    while (n && (2u << w) * n <= 1024u) ++w;
    return w;
}

static unsigned payload_bits(unsigned n, unsigned w) {
    return n ? n * (w + 1) + (1023u >> w) : 0;
}

static unsigned bit(const uint8_t *p, unsigned i) {
    return (p[i / 8] >> (i % 8)) & 1u;
}

static void set_bit(uint8_t *p, unsigned i) {
    p[i / 8] |= (uint8_t)(1u << (i % 8));
}

/* The body starts with a count. Its low-bit stream and unary high-bit
   stream are consecutive, LSB first. Unused final bits must be zero. */
size_t pack_sig(const uint8_t *src, size_t len, uint8_t *dst, size_t cap) {
    if (len != SIZE) return 0;
    const uint8_t *hint = src + PREFIX;
    unsigned n = hint[OMEGA + ROWS - 1];
    if (n > OMEGA) return 0;
    unsigned w = width(n), bits = payload_bits(n, w);
    size_t bytes = (bits + 7) / 8;
    uint8_t packed[84] = {0};
    if (bytes > sizeof packed || cap < PREFIX + 1 + bytes) return 0;
    unsigned start = 0;
    for (unsigned row = 0; row < ROWS; ++row) {
        unsigned end = hint[OMEGA + row];
        if (end < start || end > n) return 0;
        for (unsigned i = start; i < end; ++i) {
            if (i > start && hint[i] <= hint[i - 1]) return 0;
            unsigned pos = 256 * row + hint[i];
            for (unsigned j = 0; j < w; ++j)
                if ((pos >> j) & 1u) set_bit(packed, i * w + j);
            set_bit(packed, n * w + (pos >> w) + i);
        }
        start = end;
    }
    for (unsigned i = n; i < OMEGA; ++i) if (hint[i]) return 0;
    memcpy(dst, src, PREFIX);
    dst[PREFIX] = (uint8_t)n;
    memcpy(dst + PREFIX + 1, packed, bytes);
    return PREFIX + 1 + bytes;
}

size_t unpack_sig(const uint8_t *src, size_t len, uint8_t *dst, size_t cap) {
    if (len < PREFIX + 1 || cap < SIZE) return 0;
    unsigned n = src[PREFIX];
    if (n > OMEGA) return 0;
    unsigned w = width(n), bits = payload_bits(n, w);
    size_t bytes = (bits + 7) / 8;
    if (len != PREFIX + 1 + bytes) return 0;
    const uint8_t *p = src + PREFIX + 1;
    if ((bits % 8) && (p[bytes - 1] >> (bits % 8))) return 0;
    uint8_t hint[84] = {0};
    unsigned count = 0, previous = 0, base = n * w;
    for (unsigned j = 0; j < bits - base; ++j) {
        if (!bit(p, base + j)) continue;
        if (count >= n) return 0;
        unsigned pos = (j - count) << w;
        for (unsigned k = 0; k < w; ++k) pos |= bit(p, count * w + k) << k;
        if (pos >= 1024 || (count && pos <= previous)) return 0;
        hint[count++] = (uint8_t)(pos % 256);
        ++hint[OMEGA + pos / 256];
        previous = pos;
    }
    if (count != n) return 0;
    for (unsigned row = 1; row < ROWS; ++row) hint[OMEGA + row] += hint[OMEGA + row - 1];
    memcpy(dst, src, PREFIX);
    memcpy(dst + PREFIX, hint, sizeof hint);
    return SIZE;
}

size_t decode_batch(const uint8_t *records, const uint16_t *lens, size_t count, uint8_t *dst) {
    for (size_t i = 0; i < count; ++i)
        if (!unpack_sig(records + i * SIZE, lens[i], dst + i * SIZE, SIZE)) return i;
    return count;
}
'''


def require(condition, label):
    if not condition:
        raise ValueError(label)


def native(path):
    src = path / 'hint.c'
    lib = path / 'hint.so'
    src.write_text(C_SOURCE, encoding='ascii')
    subprocess.run(['cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC', str(src), '-o', str(lib)], check=True)
    dll = ct.CDLL(str(lib))
    for fn in (dll.pack_sig, dll.unpack_sig):
        fn.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_void_p, ct.c_size_t]
        fn.restype = ct.c_size_t
    dll.decode_batch.argtypes = [ct.c_char_p, ct.POINTER(ct.c_uint16), ct.c_size_t, ct.c_void_p]
    dll.decode_batch.restype = ct.c_size_t
    return dll


def call(fn, data, capacity=SIZE):
    destination = ct.create_string_buffer(b'\xa5' * SIZE, SIZE)
    size = fn(data, len(data), destination, capacity)
    if size == 0:
        require(destination.raw == b'\xa5' * SIZE, 'rejection changed destination')
        return None
    return destination.raw[:size]


def standard_hint(positions):
    coords = bytes(pos % 256 for pos in positions)
    ends = bytes(sum(pos < boundary for pos in positions) for boundary in (256, 512, 768, 1024))
    return coords.ljust(80, b'\0') + ends


def positions_from(sig):
    h = sig[PREFIX:]
    result = []
    start = 0
    for row, end in enumerate(h[80:]):
        result.extend(256 * row + coord for coord in h[start:end])
        start = end
    require(h == standard_hint(result) and result == sorted(set(result)), 'noncanonical stock hint')
    return result


def oracle(prefix, positions):
    n = len(positions)
    if not n:
        return prefix + b'\0'
    w = (1024 // n).bit_length() - 1
    low = [(pos >> j) & 1 for pos in positions for j in range(w)]
    high = []
    previous = 0
    for pos in positions:
        group = pos >> w
        high.extend([0] * (group - previous))
        high.append(1)
        previous = group
    high.extend([0] * ((1023 >> w) - previous))
    stream = low + high
    value = sum(b << j for j, b in enumerate(stream))
    return prefix + bytes([n]) + value.to_bytes((len(stream) + 7) // 8, 'little')


def trimmed(sig, n):
    # The enclosing record length supplies n, so only the first three row ends travel.
    h = sig[PREFIX:]
    record = sig[:PREFIX] + h[:n] + h[80:83]
    inferred = len(record) - PREFIX - 3
    restored = record[:PREFIX] + record[PREFIX:-3].ljust(80, b'\0') + record[-3:] + bytes([inferred])
    require(restored == sig, 'trim control round trip')
    return record


def controls(dll):
    rng = random.Random(2423)
    prefix = bytes(PREFIX)
    sizes = []
    for n in range(81):
        panels = [list(range(n)), list(range(1024 - n, 1024)), sorted(rng.sample(range(1024), n))]
        for positions in panels:
            sig = prefix + standard_hint(positions)
            encoded = call(dll.pack_sig, sig)
            require(encoded == oracle(prefix, positions), 'encoder disagrees with oracle')
            require(call(dll.unpack_sig, encoded) == sig, 'structural round trip')
            require(len(encoded) <= len(trimmed(sig, n)), 'trimmed control shorter')
            sizes.append(len(encoded))
    good = oracle(prefix, [0, 512])
    duplicate = prefix + bytes([2]) + (3 << 18).to_bytes(3, 'little')
    bad = [good[:-1], good + b'\0', prefix, prefix + b'\x51', duplicate,
           good[:-1] + bytes([good[-1] | 128]), prefix + b'\x02\0\0\0']
    for item in bad:
        require(call(dll.unpack_sig, item) is None, 'bad relay payload accepted')
    valid = prefix + standard_hint([0, 1])
    for index, value in [(1, 0), (3, 1), (80, 3), (81, 0), (83, 81)]:
        item = bytearray(valid)
        item[PREFIX + index] = value
        require(call(dll.pack_sig, bytes(item)) is None, 'bad standard hint accepted')
    require(call(dll.pack_sig, valid, PREFIX) is None, 'short encode destination')
    require(call(dll.unpack_sig, good, SIZE - 1) is None, 'short decode destination')
    return min(sizes), max(sizes)


def run(dll):
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    structural = controls(dll)
    records, originals, trim_lengths, counts = [], [], [], []
    with oqs.Signature('ML-DSA-44') as verifier:
        for i in range(KEYS):
            digest = hashlib.sha256(b'Sitoshi/relay/hint/' + i.to_bytes(4, 'big')).digest()
            with oqs.Signature('ML-DSA-44') as signer:
                key = signer.generate_keypair()
                sig = signer.sign(digest)
            require(len(key) == 1312 and len(sig) == SIZE, 'unexpected backend profile')
            positions = positions_from(sig)
            record = call(dll.pack_sig, sig)
            require(record == oracle(sig[:PREFIX], positions), 'real signature encoder mismatch')
            restored = call(dll.unpack_sig, record)
            require(restored == sig and verifier.verify(digest, restored, key), 'stock verification')
            require(not verifier.verify(bytes([digest[0] ^ 1]) + digest[1:], restored, key), 'digest binding')
            changed = call(dll.unpack_sig, bytes([record[0] ^ 1]) + record[1:])
            require(changed is not None and not verifier.verify(digest, changed, key), 'challenge binding')
            counts.append(len(positions))
            trim_lengths.append(len(trimmed(sig, len(positions))))
            records.append(record)
            originals.append(sig)
    lengths = list(map(len, records))
    packed = b''.join(rec.ljust(SIZE, b'\0') for rec in records)
    lens = (ct.c_uint16 * KEYS)(*lengths)
    output = ct.create_string_buffer(KEYS * SIZE)
    expected = b''.join(originals)
    timings = []
    for trial in range(12):
        begin = time.thread_time_ns()
        for _ in range(32):
            require(dll.decode_batch(packed, lens, KEYS, output) == KEYS, 'batch decode')
        elapsed = time.thread_time_ns() - begin
        require(output.raw == expected, 'timed output mismatch')
        if trial:
            timings.append(elapsed / (32 * KEYS))
    return {'status': 'PASS', 'algorithm': 'ML-DSA-44', 'liboqs': oqs.oqs_version(),
            'machine': platform.machine(), 'cpu': cpu, 'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
            'codec_sha256': hashlib.sha256(C_SOURCE.encode('ascii')).hexdigest(),
            'corpus_sha256': hashlib.sha256(expected).hexdigest(), 'independent_keys': KEYS,
            'stock_verifications': KEYS, 'cryptographic_rejections': KEYS * 2,
            'structural_min_max_bytes_all_counts': structural, 'hint_counts': counts,
            'native_signature_bytes_total': KEYS * SIZE, 'trimmed_bytes_total': sum(trim_lengths),
            'elias_fano_bytes_total': sum(lengths), 'elias_fano_bytes_min_median_max': [min(lengths), statistics.median(lengths), max(lengths)],
            'saved_vs_trimmed_total': sum(trim_lengths) - sum(lengths),
            'decode_thread_ns_per_signature': timings, 'median_decode_thread_ns_per_signature': statistics.median(timings),
            'scope': 'Fresh software keys and synthetic payment digests. Record bodies only. Timings cover warm native decoding and a full output copy on one Linux core. Bitcoin transaction framing, network negotiation, cold-cache costs and liboqs verification are outside the timer.'}


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(run(native(Path(directory))), sort_keys=True))
