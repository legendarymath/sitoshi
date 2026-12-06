"""Measure reversible Falcon-padded-512 signature encodings on independent keys.

The research formats each pay a one-byte selector. Both carry the stock header
and nonce. Public keys and funding assumptions are identical across all rows.
The two-item first-use witness excludes the transaction body and spend script.
No timing or size threshold is a condition for publishing the measurements.
"""
import ctypes
import hashlib
import itertools
import json
import math
import os
import platform
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs


ALGORITHM = 'Falcon-padded-512'
COUNT = 1024
N = 512
SIG_BYTES = 666
PREFIX = 41
SCALE = 14
TOTAL = 1 << SCALE
LOWER = 1 << 23
MODES = ('stock', 'trim', 'rans')
DEST = Path(__file__).resolve().parents[2] / 'benchmarks/falcon_signature_coefficient_wire.json'


# Stateless native reader. State and tables are supplied by the caller so that
# table setup and compiler startup are outside the measured payment path.
READER = r'''
#include <stddef.h>
#include <stdint.h>
#include <string.h>

enum { SIG = 666, PREFIX = 41, N = 512, LOW_BYTES = 320, SCALE = 14 };
static const uint32_t lower = 1u << 23;

static int put_bit(uint8_t *out, size_t *pos, unsigned bit) {
    if (*pos >= SIG * 8u) return 0;
    if (bit) out[*pos >> 3] |= (uint8_t)(1u << (7u - (*pos & 7u)));
    ++*pos;
    return 1;
}

int restore(const uint8_t *src, size_t len, const uint16_t *freq,
            const uint16_t *base, const uint8_t *symbol, uint8_t *out) {
    if (len < 2 || src[1] != 0x39) return 0;
    memset(out, 0, SIG);
    if (src[0] == 1) {
        /* Each of 512 stock coefficients takes at least nine bits and ends in 1. */
        if (len < 1 + PREFIX + 576 || len > 1 + SIG || src[len - 1] == 0) return 0;
        memcpy(out, src + 1, len - 1);
        return 1;
    }
    size_t cursor = 1 + PREFIX + LOW_BYTES;
    if (src[0] != 2 || len < cursor + 4) return 0;
    const uint8_t *lo = src + 1 + PREFIX;
    memcpy(out, src + 1, PREFIX);
    uint32_t state = (uint32_t)src[cursor] | ((uint32_t)src[cursor+1] << 8)
                   | ((uint32_t)src[cursor+2] << 16) | ((uint32_t)src[cursor+3] << 24);
    cursor += 4;
    if (state < lower || state >= (lower << 8)) return 0;
    size_t pos = PREFIX * 8u;
    for (unsigned i = 0; i < N; ++i) {
        unsigned slot = state & ((1u << SCALE) - 1u);
        unsigned hi = symbol[slot];
        state = freq[hi] * (state >> SCALE) + slot - base[hi];
        while (state < lower) {
            if (cursor == len) return 0;
            state = (state << 8) | src[cursor++];
        }
        unsigned low = 0;
        for (unsigned j = 0; j < 5; ++j) {
            unsigned p = 5*i + j;
            low |= ((unsigned)(lo[p >> 3] >> (p & 7)) & 1u) << j;
        }
        unsigned z = (hi << 5) | low;
        unsigned mag = (z + 1u) >> 1;
        if (mag > 2047) return 0;
        unsigned first = ((z & 1u) << 7) | (mag & 127u);
        for (int j = 7; j >= 0; --j)
            if (!put_bit(out, &pos, (first >> j) & 1u)) return 0;
        for (unsigned j = 0; j < (mag >> 7); ++j)
            if (!put_bit(out, &pos, 0)) return 0;
        if (!put_bit(out, &pos, 1)) return 0;
    }
    return cursor == len && state == lower;
}
'''


def model():
    # Fixed integer model for the high bits of zigzag-coded coefficients. The
    # symmetric binomial has variance 96 in bucket units. No training corpus,
    # floating-point calculation or transmitted frequency table is required.
    weights = [math.comb(384, 192+i) + math.comb(384, 193+i) for i in range(128)]
    denominator = sum(weights)
    shares = [divmod((TOTAL - 128) * w, denominator) for w in weights]
    freq = [1 + whole for whole, _ in shares]
    order = sorted(range(128), key=lambda i: (-shares[i][1], i))
    for i in order[:TOTAL - sum(freq)]:
        freq[i] += 1
    base = list(itertools.accumulate([0] + freq[:-1]))
    assert base[-1] + freq[-1] == TOTAL
    return freq, base


def compile_reader(directory, freq, base):
    source = directory / 'reader.c'
    library = directory / 'reader.so'
    source.write_text(READER, encoding='ascii')
    subprocess.run(['cc', '-std=c11', '-O3', '-Wall', '-Wextra', '-Werror', '-fPIC', '-shared', str(source), '-o', str(library)], check=True)
    c_reader = ctypes.CDLL(str(library)).restore
    u16p = ctypes.POINTER(ctypes.c_uint16)
    c_reader.argtypes = [ctypes.c_char_p, ctypes.c_size_t, u16p, u16p, ctypes.c_char_p, ctypes.c_void_p]
    c_reader.restype = ctypes.c_int
    frequencies = (ctypes.c_uint16 * 128)(*freq)
    offsets = (ctypes.c_uint16 * 128)(*base)
    lookup = b''.join(bytes([i]) * f for i, f in enumerate(freq))
    output = ctypes.create_string_buffer(SIG_BYTES)

    def read(blob):
        if not c_reader(blob, len(blob), frequencies, offsets, lookup, output):
            raise ValueError('invalid research encoding')
        return output.raw
    return read


def coefficients(signature):
    assert len(signature) == SIG_BYTES and signature[0] == 0x39
    pos = PREFIX * 8

    def bit():
        nonlocal pos
        if pos >= SIG_BYTES * 8:
            raise ValueError('truncated stock coefficient')
        value = (signature[pos >> 3] >> (7 - (pos & 7))) & 1
        pos += 1
        return value

    values = []
    for _ in range(N):
        negative = bit()
        magnitude = 0
        for _ in range(7):
            magnitude = magnitude * 2 + bit()
        while not bit():
            magnitude += 128
            if magnitude > 2047:
                raise ValueError('stock coefficient out of range')
        assert magnitude or not negative
        values.append(2 * magnitude - negative)
    used = (pos + 7) // 8
    assert not any(signature[used:])
    assert signature[used-1] & ((1 << ((-pos) % 8)) - 1) == 0
    assert used == len(signature.rstrip(b'\0'))
    return values, used


def encode(signature, freq, base):
    values, used = coefficients(signature)
    low = sum((v & 31) << (5*i) for i, v in enumerate(values)).to_bytes(320, 'little')
    state = LOWER
    emitted = bytearray()
    for value in reversed(values):
        hi = value >> 5
        f = freq[hi]
        limit = ((LOWER >> SCALE) << 8) * f
        while state >= limit:
            emitted.append(state & 255)
            state >>= 8
        state = ((state // f) << SCALE) + (state % f) + base[hi]
    assert LOWER <= state < LOWER * 256
    blob = b'\x02' + signature[:PREFIX] + low + state.to_bytes(4, 'little') + emitted[::-1]
    return {'stock': signature, 'trim': b'\x01' + signature[:used], 'rans': blob}


def compact_size(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    raise ValueError('item exceeds fixture bounds')


def first_use_witness(pk, sig):
    return b'\x02' + compact_size(len(pk)) + pk + compact_size(len(sig)) + sig


def expect_rejection(reader, blob):
    try:
        reader(blob)
    except ValueError:
        return
    raise AssertionError('noncanonical test vector accepted')


def collect(reader, freq, base, verifier):
    rows, sizes = [], []
    for i in range(COUNT):
        with oqs.Signature(ALGORITHM) as signer:
            pk = signer.generate_keypair()
            msg = hashlib.sha256(b'Sitoshi/FalconSignatureWire/v1\0' + i.to_bytes(4, 'big') + pk).digest()
            original = signer.sign(msg)
        assert len(pk) == 897 and verifier.verify(msg, original, pk)
        blobs = encode(original, freq, base)
        for mode in ('trim', 'rans'):
            assert reader(blobs[mode]) == original
        altered = bytes([msg[0] ^ 1]) + msg[1:]
        assert not verifier.verify(altered, reader(blobs['rans']), pk)
        expect_rejection(reader, blobs['rans'][:-1])
        expect_rejection(reader, blobs['rans'] + b'\0')
        expect_rejection(reader, blobs['trim'] + b'\0')
        expect_rejection(reader, b'\xff' + blobs['rans'][1:])
        sizes.append({'fixture': i, 'signature_B': {m: len(blobs[m]) for m in MODES},
                      'first_use_witness_B': {m: len(first_use_witness(pk, blobs[m])) for m in MODES}})
        rows.append((pk, msg, blobs))
    assert len({pk for pk, _, _ in rows}) == COUNT
    return rows, sizes


def panel(n, rows, sizes, reader, verifier):
    sample = rows[:n]
    def replay(mode):
        start = time.thread_time_ns()
        for pk, msg, blobs in sample:
            sig = blobs[mode] if mode == 'stock' else reader(blobs[mode])
            if not verifier.verify(msg, sig, pk):
                raise AssertionError('verification failed during timed replay')
        return time.thread_time_ns() - start

    for mode in MODES:
        replay(mode)
    rounds = []
    for order in itertools.permutations(MODES):
        rounds.append({'order': list(order), 'thread_ns': {m: replay(m) for m in order}})
    result = {'n': n, 'rounds': rounds}
    for field in ('signature_B', 'first_use_witness_B'):
        result[field] = {m: sum(entry[field][m] for entry in sizes[:n]) for m in MODES}
    result['median_decode_and_verify_thread_ns'] = {m: statistics.median(r['thread_ns'][m] for r in rounds) for m in MODES}
    result['paired_rans_minus_trim_thread_ns'] = [r['thread_ns']['rans'] - r['thread_ns']['trim'] for r in rounds]
    result['trim_minus_rans_wire_B'] = result['first_use_witness_B']['trim'] - result['first_use_witness_B']['rans']
    return result


def main():
    if not __debug__:
        raise RuntimeError('run with Python assertions enabled')
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    assert os.sched_getaffinity(0) == {core}
    freq, base = model()
    with tempfile.TemporaryDirectory() as tmp, oqs.Signature(ALGORITHM) as verifier:
        reader = compile_reader(Path(tmp), freq, base)
        rows, sizes = collect(reader, freq, base, verifier)
        panels = [panel(n, rows, sizes, reader, verifier) for n in (16, 64, 256, 1024)]
    data = {'status': 'PASS', 'algorithm': ALGORITHM, 'machine': platform.machine(),
            'kernel': platform.release(), 'cpu': core, 'python': platform.python_version(),
            'liboqs': oqs.oqs_version(), 'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'frequency_table': freq, 'distinct_keys': len(rows), 'panels': panels, 'fixtures': sizes,
            'scope': 'Fresh independent random keys on each run. Stock 897-byte public key in every two-item witness. Each alternative includes one selector byte. Timings include Python dispatch, native restoration where required, and stock liboqs verification. No claim of consensus admission, aggregation, or FN-DSA conformance.'}
    DEST.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DEST.parent, delete=False) as staged:
        json.dump(data, staged, indent=2, allow_nan=False)
        staged.write('\n')
    try:
        assert json.loads(Path(staged.name).read_text(encoding='utf-8')) == data
        os.replace(staged.name, DEST)
    finally:
        Path(staged.name).unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DEST), 'panels': [
        {k: p[k] for k in ('n', 'first_use_witness_B', 'trim_minus_rans_wire_B', 'median_decode_and_verify_thread_ns')} for p in panels]}))


if __name__ == '__main__':
    main()
