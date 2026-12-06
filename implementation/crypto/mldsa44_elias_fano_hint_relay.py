"""Compare three relay encodings of the ML-DSA-44 hint field on one Linux CPU.

All frames start with a Bitcoin CompactSize count. Keys and message digests are
shared request context. Each record keeps the stock signature prefix. Trim puts
four cumulative endpoints before the occupied hint bytes. Elias–Fano numbers
positions across the four polynomials from 0 through 1023. It sends count h,
ceil(h/2) low-nibble bytes, then the little-endian bitvector with a one at
(position >> 4) + ordinal. The vector has h+63 bits for h>0. Empty lists send
only h. All unused bits are zero. The native decoder needs one signature buffer.
"""
import ctypes as ct
import hashlib
import itertools
import json
import os
from pathlib import Path
import random
import statistics
import subprocess
import tempfile
import time

import oqs

SIG_BYTES = 2420
PREFIX = 2336
OMEGA = 80
KEYS = 8
SIZES = (16, 64, 256, 1024)
NAMES = ('stock', 'trim', 'elias_fano')


def compact_count(n):
    if 1 <= n < 253:
        return bytes([n])
    if 253 <= n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    raise ValueError('unsupported panel count')


def positions(signature):
    if len(signature) != SIG_BYTES:
        raise ValueError('unexpected signature length')
    tail = signature[PREFIX:]
    result = []
    start = 0
    for poly, end in enumerate(tail[OMEGA:]):
        if not start <= end <= OMEGA:
            raise ValueError('invalid endpoint')
        indices = tail[start:end]
        if any(a >= b for a, b in zip(indices, indices[1:])):
            raise ValueError('non-increasing hint indices')
        result.extend(256 * poly + index for index in indices)
        start = end
    if any(tail[start:OMEGA]):
        raise ValueError('nonzero stock padding')
    return result


def records(signature):
    hints = positions(signature)
    h = len(hints)
    prefix = signature[:PREFIX]
    trim = prefix + signature[-4:] + signature[PREFIX:PREFIX+h]
    low = bytearray((h + 1) // 2)
    high = bytearray((h + 70) // 8 if h else 0)
    for i, pos in enumerate(hints):
        low[i // 2] |= (pos & 15) << (4 * (i % 2))
        bit = (pos >> 4) + i
        high[bit // 8] |= 1 << (bit % 8)
    return signature, trim, prefix + bytes([h]) + low + high


C_SOURCE = r'''
#include <stddef.h>
#include <stdint.h>
#include <string.h>

enum { PREFIX=2336, OMEGA=80, SIG=2420, PK=1312, KEYS=8 };
typedef int (*verify_fn)(const void *, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *);

static size_t trim_decode(const uint8_t *src, size_t len, uint8_t *tail) {
    if (len < 4) return 0;
    unsigned h = src[3];
    if (h > OMEGA || len < 4u+h) return 0;
    unsigned start = 0;
    for (unsigned p=0; p<4; ++p) {
        unsigned end = src[p];
        if (end < start || end > h) return 0;
        for (unsigned j=start+1; j<end; ++j)
            if (src[4+j-1] >= src[4+j]) return 0;
        start = end;
    }
    memcpy(tail, src+4, h);
    memset(tail+h, 0, OMEGA-h);
    memcpy(tail+OMEGA, src, 4);
    return 4u+h;
}

static size_t ef_decode(const uint8_t *src, size_t len, uint8_t *tail) {
    if (!len || src[0] > OMEGA) return 0;
    unsigned h = src[0], nlow = (h+1)/2;
    unsigned nbits = h ? h+63 : 0;
    unsigned nhigh = (nbits+7)/8;
    size_t used = 1u+nlow+nhigh;
    if (len < used) return 0;
    const uint8_t *low = src+1, *high = low+nlow;
    if ((h & 1) && (low[nlow-1] & 0xf0)) return 0;
    unsigned seen = 0;
    int previous = -1;
    memset(tail, 0, OMEGA+4);
    for (unsigned b=0; b<nhigh; ++b) {
        unsigned mask = high[b];
        while (mask) {
            unsigned bit = 8*b + (unsigned)__builtin_ctz(mask);
            if (seen >= h || bit >= nbits || bit-seen > 63) return 0;
            unsigned nibble = (low[seen/2] >> (4*(seen & 1))) & 15;
            unsigned pos = 16*(bit-seen) + nibble;
            if ((int)pos <= previous) return 0;
            tail[seen++] = (uint8_t)(pos & 255);
            ++tail[OMEGA+(pos >> 8)];
            previous = (int)pos;
            mask &= mask-1;
        }
    }
    if (seen != h) return 0;
    for (unsigned p=1; p<4; ++p) tail[OMEGA+p] += tail[OMEGA+p-1];
    return used;
}

/* All modes receive the same keys and messages and call the same verifier.
   With out set, materialize the full corpus for an independent byte comparison. */
int panel(int mode, const uint8_t *src, size_t len, size_t expected,
          const uint8_t *keys, const uint8_t *messages, const void *ctx,
          verify_fn verify, uint8_t *out) {
    if (!len || mode < 0 || mode > 2) return 1;
    size_t count = *src++, header = 1;
    if (count == 253 && len >= 3) {
        count = src[0] | ((size_t)src[1] << 8);
        if (count < 253) return 2;
        src += 2; header = 3;
    } else if (count >= 253) return 2;
    if (!count || count != expected) return 3;
    len -= header;
    uint8_t restored[SIG];
    for (size_t i=0; i<count; ++i) {
        const uint8_t *signature = src;
        size_t used = SIG;
        if (mode) {
            if (len < PREFIX) return 4;
            size_t tail = mode == 1 ? trim_decode(src+PREFIX, len-PREFIX, restored+PREFIX)
                                    : ef_decode(src+PREFIX, len-PREFIX, restored+PREFIX);
            if (!tail) return 5;
            memcpy(restored, src, PREFIX);
            signature = restored;
            used = PREFIX+tail;
        } else if (len < SIG) return 4;
        if (out) memcpy(out+i*SIG, signature, SIG);
        if (verify && verify(ctx, messages+32*i, 32, signature, SIG, keys+PK*(i%KEYS))) return 6;
        src += used; len -= used;
    }
    return len ? 7 : 0;
}
'''


def load_oqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and Path(fields[5]).name.startswith('liboqs.so'):
            paths.add(Path(fields[5]).resolve())
    if len(paths) != 1:
        raise RuntimeError(f'expected one mapped liboqs, got {paths}')
    lib = ct.CDLL(str(paths.pop()))
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = ct.c_char_p
    return lib


def bind_panel(folder):
    source = folder / 'relay.c'
    shared = folder / 'relay.so'
    source.write_text(C_SOURCE)
    subprocess.run(['cc', '-std=c11', '-O3', '-Wall', '-Wextra', '-Werror',
                    '-shared', '-fPIC', str(source), '-o', str(shared)], check=True)
    panel = ct.CDLL(str(shared)).panel
    panel.argtypes = [ct.c_int, ct.c_char_p, ct.c_size_t, ct.c_size_t,
                      ct.c_char_p, ct.c_char_p, ct.c_void_p, ct.c_void_p, ct.c_void_p]
    panel.restype = ct.c_int
    return panel


def codec_controls(panel):
    rng = random.Random(2089)
    cases = [sorted(rng.sample(range(1024), h)) for h in range(81)]
    cases.extend([[0], [1023], [15, 16, 255, 256, 511, 512, 767, 768, 1023]])
    for hints in cases:
        tail = bytearray(84)
        tail[:len(hints)] = bytes(pos % 256 for pos in hints)
        tail[80:] = bytes(sum(pos < edge for pos in hints) for edge in (256, 512, 768, 1024))
        signature = bytes(PREFIX) + tail
        for mode, record in enumerate(records(signature)):
            frame = b'\x01' + record
            out = ct.create_string_buffer(SIG_BYTES)
            if panel(mode, frame, len(frame), 1, None, None, None, None, out) or out.raw != signature:
                raise RuntimeError(f'codec control failed at h={len(hints)}, mode={mode}')
            for bad in (frame[:-1], frame+b'\x00'):
                if panel(mode, bad, len(bad), 1, None, None, None, None, out) == 0:
                    raise RuntimeError('accepted incorrect frame length')
    return len(cases)


def fixtures():
    messages = [hashlib.sha256(b'Sitoshi/ML44/hint-relay/' + i.to_bytes(4, 'little')).digest()
                for i in range(max(SIZES))]
    signatures = [None] * len(messages)
    keys = []
    for k in range(KEYS):
        with oqs.Signature('ML-DSA-44') as signer:
            pk = signer.generate_keypair()
            if len(pk) != 1312:
                raise RuntimeError('unexpected public key length')
            keys.append(pk)
            for i in range(k, len(messages), KEYS):
                signatures[i] = signer.sign(messages[i])
    return b''.join(keys), b''.join(messages), signatures


def measure(panel, keys, messages, signatures, ctx, verify):
    encoded = [records(sig) for sig in signatures]
    rows = []
    for n in SIZES:
        frames = [compact_count(n) + b''.join(row[m] for row in encoded[:n]) for m in range(3)]
        expected = b''.join(signatures[:n])
        out = ct.create_string_buffer(len(expected))
        for mode, frame in enumerate(frames):
            rc = panel(mode, frame, len(frame), n, keys, messages, ctx, verify, out)
            if rc or out.raw != expected:
                raise RuntimeError(f'round trip or verification failed: n={n}, mode={mode}, rc={rc}')
        orders = list(itertools.permutations(range(3))) * 2
        random.Random(n).shuffle(orders)
        samples = [[] for _ in frames]
        for order in orders:
            for mode in order:
                frame = frames[mode]
                start = time.thread_time_ns()
                rc = panel(mode, frame, len(frame), n, keys, messages, ctx, verify, None)
                elapsed = time.thread_time_ns() - start
                if rc or elapsed <= 0:
                    raise RuntimeError('timed verification failed')
                samples[mode].append(elapsed)
        rows.append({'signatures': n, 'modes': {
            name: {'frame_B': len(frames[m]), 'saved_vs_stock_B': len(frames[0])-len(frames[m]),
                   'median_batch_verify_ms': statistics.median(samples[m])/1e6,
                   'median_paired_cpu_ratio': statistics.median(t/s for t, s in zip(samples[m], samples[0])),
                   'batch_cpu_ns': samples[m]}
            for m, name in enumerate(NAMES)}})
    return rows


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as tmp:
        panel = bind_panel(Path(tmp))
        controls = codec_controls(panel)
        keys, messages, signatures = fixtures()
        lib = load_oqs()
        ctx = lib.OQS_SIG_new(b'ML-DSA-44')
        if not ctx:
            raise RuntimeError('OQS_SIG_new failed')
        try:
            rows = measure(panel, keys, messages, signatures, ctx, ct.cast(lib.OQS_SIG_verify, ct.c_void_p))
        finally:
            lib.OQS_SIG_free(ctx)
    corpus = hashlib.sha256(keys + messages + b''.join(signatures)).hexdigest()
    print(json.dumps({'status': 'PASS', 'liboqs': lib.OQS_version().decode(), 'cpu': cpu,
                      'codec_control_cases': controls, 'fixture_sha256': corpus, 'rows': rows,
                      'scope': 'Fresh keys and signed fixture digests. Times cover frame parsing, reconstruction and stock ML-DSA verification on one pinned host thread. Frame sizes cover the count and signatures. Transport, keys, transaction parsing and sighash computation are outside this panel.'}))


if __name__ == '__main__':
    main()
