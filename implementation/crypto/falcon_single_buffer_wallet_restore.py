"""Measure RAM needed to restore an authenticated Falcon-padded-512 backup.

A wallet may place verified plaintext at the right edge of its key buffer.
Each frame occupies at most its native width. After staging the current frame,
all unread payload therefore fits to the right of the current output frame.
The decoder copies the directory before it writes the first output byte.

The archive is wallet-local. Outer authentication must finish before decode.
Device I/O, authentication, signing, and the Python harness are outside the
native decoder RAM measurement. The Rice decoder has data-dependent timing.
"""
import ctypes as ct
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


ALG = 'Falcon-padded-512'
SIZE = 1281
NATIVE = 0x59
PACKED = 0xA7
WIDTHS = (6,) * 16 + (8,) * 8
U8 = ct.c_ubyte
PTR = ct.POINTER(U8)
GUARD = 32


C_SOURCE = r'''
#include <stdint.h>
#include <stddef.h>

enum { SIZE = 1281, FRAMES = 24, NATIVE = 0x59, PACKED = 0xa7 };

/* src is disjoint from dst or equals dst + SIZE - n. The caller owns SIZE
   writable bytes at dst. On rejection clear the entire destination. */
int restore(uint8_t *dst, const uint8_t *src, size_t n) {
    uint8_t lengths[FRAMES], frame[64];
    size_t pos, out = 1, total = 0;
    if (n == 0 || n > SIZE) goto reject;
    if (src[0] == NATIVE && n == SIZE) {
        pos = 1;
        for (unsigned b = 0; b < FRAMES; ++b) lengths[b] = b < 16 ? 48 : 64;
    } else if (src[0] == PACKED && n >= 25 && n < SIZE) {
        pos = 25;
        for (unsigned b = 0; b < FRAMES; ++b) {
            unsigned count = src[1 + b], limit = b < 16 ? 48 : 64;
            if (!count || count > limit) goto reject;
            lengths[b] = (uint8_t)count;
            total += count;
        }
        if (total != n - pos) goto reject;
    } else goto reject;

    dst[0] = NATIVE;
    for (unsigned b = 0; b < FRAMES; ++b) {
        unsigned w = b < 16 ? 6 : 8, k = b < 16 ? 2 : 4;
        unsigned len = lengths[b], raw = (len == 8 * w);
        unsigned bit = 0, acc = 0, live = 0;
        for (unsigned j = 0; j < len; ++j) frame[j] = src[pos + j];
        pos += len;
        for (unsigned j = 0; j < 64; ++j) {
            unsigned code = 0, width = raw ? w : k, quotient = 0;
            if (!raw) {
                for (;;) {
                    if (bit >= 8 * len) goto reject;
                    unsigned v = (frame[bit >> 3] >> (7 - (bit & 7))) & 1u;
                    ++bit;
                    if (!v) break;
                    if (++quotient > (((1u << w) - 2) >> k)) goto reject;
                }
            }
            for (unsigned t = 0; t < width; ++t) {
                if (bit >= 8 * len) goto reject;
                code = (code << 1) | ((frame[bit >> 3] >> (7 - (bit & 7))) & 1u);
                ++bit;
            }
            if (raw) {
                if (code == (1u << (w - 1))) goto reject;
            } else {
                unsigned u = (quotient << k) | code;
                if (u > (1u << w) - 2) goto reject;
                int x = (u & 1u) ? -(int)(1 + (u >> 1)) : (int)(u >> 1);
                code = (unsigned)x & ((1u << w) - 1);
            }
            acc = (acc << w) | code;
            live += w;
            if (live >= 8) {
                live -= 8;
                dst[out++] = (uint8_t)(acc >> live);
            }
        }
        if (live || (bit + 7) / 8 != len) goto reject;
        if ((bit & 7) && (frame[len - 1] & ((1u << (8 - (bit & 7))) - 1))) goto reject;
    }
    if (out == SIZE && pos == n) return 1;
reject:
    for (size_t i = 0; i < SIZE; ++i) dst[i] = 0;
    return 0;
}
'''


def bits_to_bytes(bits):
    bits += '0' * (-len(bits) % 8)
    return int(bits, 2).to_bytes(len(bits) // 8, 'big')


def encode(native):
    if len(native) != SIZE or native[0] != NATIVE:
        raise ValueError('unexpected Falcon key encoding')
    frames = []
    pos = 1
    for w in WIDTHS:
        raw = native[pos:pos + 8 * w]
        pos += len(raw)
        bits = ''.join(format(x, '08b') for x in raw)
        k = 2 if w == 6 else 4
        symbols = []
        for start in range(0, len(bits), w):
            v = int(bits[start:start + w], 2)
            if v >= 1 << (w - 1):
                v -= 1 << w
            if v == -(1 << (w - 1)):
                raise ValueError('reserved coefficient')
            u = 2 * v if v >= 0 else -2 * v - 1
            symbols.append('1' * (u >> k) + '0' + format(u % (1 << k), f'0{k}b'))
        compact = bits_to_bytes(''.join(symbols))
        frames.append(compact if len(compact) < len(raw) else raw)
    candidate = bytes([PACKED, *(len(f) for f in frames)]) + b''.join(frames)
    return candidate if len(candidate) < SIZE else native


def native_fixture(kind):
    pieces = [bytes([NATIVE])]
    for b, w in enumerate(WIDTHS):
        x = (1 << (w - 1)) - 1 if kind == 'raw' or (kind == 'mixed' and b % 2) else 0
        pieces.append(bits_to_bytes(format(x, f'0{w}b') * 64))
    return b''.join(pieces)


def checked(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def compile_decoder(tmp):
    source = tmp / 'restore.c'
    source.write_text(C_SOURCE)
    flags = ['-std=c11', '-O2', '-fPIC', '-fstack-usage', '-ffreestanding', '-fno-builtin', '-fno-tree-loop-distribute-patterns', '-fno-stack-protector']
    subprocess.run(['gcc', *flags, '-c', 'restore.c', '-o', 'restore.o'], cwd=tmp, check=True)
    stack = (tmp / 'restore.su').read_text().splitlines()
    entries = [line.split('\t') for line in stack if line.split('\t')[0].endswith(':restore')]
    checked(len(entries) == 1 and entries[0][2].strip() == 'static', 'no static decoder stack measurement')
    symbols = subprocess.check_output(['nm', '-u', 'restore.o'], cwd=tmp, text=True).strip()
    checked(not symbols, 'decoder uses external routines: ' + symbols)
    library = tmp / 'restore.so'
    subprocess.run(['gcc', '-shared', 'restore.o', '-o', str(library)], cwd=tmp, check=True)
    lib = ct.CDLL(str(library))
    lib.restore.argtypes = [PTR, PTR, ct.c_size_t]
    lib.restore.restype = ct.c_int
    return lib, int(entries[0][1]), flags


def decode(lib, record, inplace):
    checked(len(record) <= SIZE, 'oversized harness input')
    arena = (U8 * (SIZE + 2 * GUARD))()
    ct.memset(arena, 0xD3, len(arena))
    dest = ct.cast(ct.byref(arena, GUARD), PTR)
    source_owner = None
    if inplace:
        source = ct.cast(ct.byref(arena, GUARD + SIZE - len(record)), PTR)
        ct.memmove(source, record, len(record))
    else:
        source_owner = (U8 * max(1, len(record)))()
        ct.memmove(source_owner, record, len(record))
        source = ct.cast(source_owner, PTR)
    before = time.thread_time_ns()
    ok = lib.restore(dest, source, len(record))
    elapsed = time.thread_time_ns() - before
    checked(bytes(arena[:GUARD]) == bytes([0xD3]) * GUARD and bytes(arena[-GUARD:]) == bytes([0xD3]) * GUARD, 'output guard changed')
    if source_owner is not None:
        checked(bytes(source_owner[:len(record)]) == record, 'disjoint source modified')
    return ok, ct.string_at(dest, SIZE), elapsed


def controls(lib):
    for kind in ('raw', 'mixed', 'compact'):
        original = native_fixture(kind)
        record = encode(original)
        if kind == 'raw':
            checked(record == original, 'raw fallback missing')
        else:
            checked(record[0] == PACKED, 'expected compact wallet record')
            raw_blocks = [n == 8 * w for n, w in zip(record[1:25], WIDTHS)]
            checked(sum(raw_blocks) == (12 if kind == 'mixed' else 0), 'frame selection')
        for inplace in (False, True):
            checked(decode(lib, record, inplace)[:2] == (1, original), 'fixture ' + kind)
    mixed = encode(native_fixture('mixed'))
    # The last frame is raw. Its first byte can encode the forbidden -128.
    late_failure = mixed[:-64] + b'\x80' + mixed[-63:]
    bad = [b'', b'\x00', mixed[:-1], mixed + b'\x00', mixed[:1] + b'\xff' + mixed[2:], late_failure]
    for record in bad:
        for inplace in (False, True):
            checked(decode(lib, record, inplace)[:2] == (0, bytes(SIZE)), 'malformed record or partial secret retained')


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    order_rng = random.Random(1664)
    rows = []
    with tempfile.TemporaryDirectory() as directory:
        lib, stack, flags = compile_decoder(Path(directory))
        controls(lib)
        for case in range(32):
            message = b'Sitoshi/disposable-wallet-payment/' + case.to_bytes(4, 'big')
            with oqs.Signature(ALG) as enrolled:
                pub = enrolled.generate_keypair()
                original = enrolled.export_secret_key()
            record = encode(original)
            times = {False: [], True: []}
            for trial in range(17):
                first = bool(order_rng.getrandbits(1))
                for mode in (first, not first):
                    ok, restored, ns = decode(lib, record, mode)
                    checked(ok and restored == original, 'enrollment mismatch')
                    if trial:
                        times[mode].append(ns)
            ok, signing_key, _ = decode(lib, record, True)
            checked(ok and signing_key == original, 'signing key mismatch')
            with oqs.Signature(ALG, secret_key=signing_key) as signer:
                sig = signer.sign(message)
            with oqs.Signature(ALG) as verifier:
                checked(verifier.verify(message, sig, pub), 'valid payment rejected')
                checked(not verifier.verify(message + b'!', sig, pub), 'changed payment accepted')
            rows.append({'case': case, 'record_bytes': len(record), 'compact': record[0] == PACKED, 'inplace_decoder_and_buffers_bytes': SIZE + stack, 'disjoint_decoder_and_buffers_bytes': SIZE + len(record) + stack, 'median_inplace_ns': statistics.median(times[True]), 'median_disjoint_ns': statistics.median(times[False])})
    lengths = [row['record_bytes'] for row in rows]
    print(json.dumps({'status': 'PASS', 'algorithm': ALG, 'machine': platform.machine(), 'cpu': cpu, 'liboqs': oqs.oqs_version(), 'gcc': subprocess.check_output(['gcc', '-dumpfullversion'], text=True).strip(), 'compile_flags': flags, 'decoder_static_stack_bytes': stack, 'external_object_symbols': [], 'keys': len(rows), 'valid_payments': len(rows), 'changed_payments_rejected': len(rows), 'compact_keys': sum(row['compact'] for row in rows), 'saved_resident_buffer_bytes_min_median_max': [min(lengths), statistics.median(lengths), max(lengths)], 'rows': rows, 'scope': 'Caller supplies authenticated plaintext directly in the destination allocation. Static compiled frame plus explicit buffers. Timings include ctypes dispatch and exclude input staging. This does not measure total device RAM, physical leakage, or FN-DSA conformance.'}))


if __name__ == '__main__':
    main()
