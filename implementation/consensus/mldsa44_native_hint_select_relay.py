"""Measure native receive-and-verify costs for ML-DSA-44 signature relay.

The experimental select format numbers hint positions 0..1023 in polynomial
order. For position x of zero-based rank i, store its low nibble and set bit
(x >> 4) + i. An 80-hint limit bounds both arrays. Bit and nibble numbering
within each byte start at the least significant end. Each batch begins with
CompactSize(count). Keys and payment digests are common receiver context.
"""
import ctypes as ct
import hashlib
import itertools
import json
import os
import platform
import random
import shutil
import statistics
import struct
import subprocess
import tempfile
import time
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/mldsa44_native_hint_select_relay.json'
SIZES = (16, 64, 256, 1024)
MODES = ('stock', 'trim', 'select')
PREFIX, SIG, PK = 2336, 2420, 1312

C_SOURCE = r'''
#include <stddef.h>
#include <stdint.h>
#include <string.h>

enum { PREFIX = 2336, SIG = 2420, PK = 1312, OMEGA = 80 };
typedef struct OQS_SIG OQS_SIG;
typedef int (*verify_fn)(const OQS_SIG *, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *);

/* Return consumed bytes, or zero for an invalid or truncated record. */
static size_t expand(int mode, const uint8_t *src, size_t len, uint8_t *dst) {
    if (len < PREFIX + 1) return 0;
    const uint8_t *tail = src + PREFIX;
    size_t avail = len - PREFIX;
    uint8_t *indices = dst + PREFIX, *ends = indices + OMEGA;
    memcpy(dst, src, PREFIX);
    memset(indices, 0, OMEGA + 4);
    if (mode == 1) {
        if (avail < 4) return 0;
        unsigned n = tail[3];
        if (n > OMEGA || avail < 4u + n) return 0;
        unsigned start = 0;
        for (unsigned p = 0; p < 4; ++p) {
            unsigned end = tail[p];
            if (end < start || end > n) return 0;
            for (unsigned j = start + 1; j < end; ++j)
                if (tail[4+j] <= tail[4+j-1]) return 0;
            start = end;
        }
        memcpy(indices, tail + 4, n);
        memcpy(ends, tail, 4);
        return PREFIX + 4 + n;
    }
    if (mode != 2) return 0;
    unsigned n = tail[0];
    if (n > OMEGA) return 0;
    unsigned low_bytes = (n + 1) / 2, bit_count = 63 + n;
    unsigned map_bytes = (bit_count + 7) / 8;
    size_t used = 1u + low_bytes + map_bytes;
    if (avail < used) return 0;
    const uint8_t *low = tail + 1, *map = low + low_bytes;
    if ((n & 1u) && (low[low_bytes-1] & 0xf0)) return 0;
    unsigned rank = 0;
    int previous = -1;
    for (unsigned b = 0; b < map_bytes; ++b) {
        unsigned bits = map[b];
        while (bits) {
            unsigned slot = 8*b + (unsigned)__builtin_ctz(bits);
            if (rank >= n || slot >= bit_count) return 0;
            unsigned high = slot - rank; /* rank earlier set bits imply slot >= rank */
            if (high >= 64) return 0;
            unsigned nibble = (low[rank/2] >> (4*(rank%2))) & 15u;
            int x = (int)(16*high + nibble);
            if (x <= previous) return 0;
            indices[rank++] = (uint8_t)(x & 255);
            ++ends[(unsigned)x / 256];
            previous = x;
            bits &= bits - 1;
        }
    }
    if (rank != n) return 0;
    for (unsigned p = 1; p < 4; ++p) ends[p] += ends[p-1];
    return PREFIX + used;
}

/* Exact-byte comparison is used only during the untimed conformance pass.
   Stock signatures go directly to liboqs. Compact paths pay for expansion. */
int receive(int mode, const uint8_t *frame, size_t len, unsigned count,
            const uint8_t *gold, const uint8_t *messages, const uint8_t *keys,
            const OQS_SIG *ctx, verify_fn verify) {
    if (!count || count > 1024 || !len) return -1;
    size_t off;
    if (count < 253) {
        if (frame[0] != count) return -1;
        off = 1;
    } else {
        if (len < 3 || frame[0] != 253 || frame[1] != (count & 255u) ||
            frame[2] != (count >> 8)) return -1;
        off = 3;
    }
    uint8_t scratch[SIG];
    for (unsigned i = 0; i < count; ++i) {
        const uint8_t *sig = frame + off;
        size_t used = SIG;
        if (mode == 0) {
            if (len - off < SIG) return -1;
        } else {
            used = expand(mode, sig, len-off, scratch);
            if (!used) return -1;
            sig = scratch;
        }
        off += used;
        if (gold && memcmp(sig, gold + i*SIG, SIG)) return -3;
        if (verify && verify(ctx, messages + i*32, 32, sig, SIG, keys + (i%8)*PK)) return -2;
    }
    return off == len ? 0 : -1;
}
'''


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def count_prefix(n):
    return bytes([n]) if n < 253 else b'\xfd' + struct.pack('<H', n)


def encode(sig):
    require(len(sig) == SIG, 'unexpected signature size')
    indices, ends = sig[PREFIX:-4], sig[-4:]
    start, positions = 0, []
    for poly, end in enumerate(ends):
        require(start <= end <= 80, 'invalid hint delimiter')
        part = indices[start:end]
        require(all(a < b for a, b in zip(part, part[1:])), 'unordered hints')
        positions.extend(256 * poly + k for k in part)
        start = end
    require(not any(indices[start:]), 'nonzero stock hint padding')
    n = len(positions)
    lows = bytearray((n + 1) // 2)
    bitmap = bytearray((63 + n + 7) // 8)
    for rank, pos in enumerate(positions):
        lows[rank // 2] |= (pos & 15) << (4 * (rank % 2))
        slot = (pos >> 4) + rank
        bitmap[slot // 8] |= 1 << (slot % 8)
    prefix = sig[:PREFIX]
    return sig, prefix + ends + indices[:n], prefix + bytes([n]) + lows + bitmap


def synthetic(positions):
    indices, ends = bytearray(), bytearray()
    for p in range(4):
        indices.extend(x % 256 for x in positions if x // 256 == p)
        ends.append(len(indices))
    return bytes(PREFIX) + indices.ljust(80, b'\0') + ends


def check_codec(receive):
    def check(mode, record, gold, expected):
        frame = b'\x01' + record
        rc = receive(mode, frame, len(frame), 1, gold, None, None, None, None)
        require(rc == expected, f'codec control mode={mode} got={rc} expected={expected}')

    # Cover every single position, every cardinality, and all polynomial edges.
    rng = random.Random(2089)
    cases = [[x] for x in range(1024)]
    cases += [sorted(rng.sample(range(1024), n)) for n in range(81)]
    cases += [list(range(944, 1024)), [0, 15, 16, 255, 256, 511, 512, 767, 768, 1023]]
    for positions in cases:
        sig = synthetic(positions)
        for mode, record in enumerate(encode(sig)):
            check(mode, record, sig, 0)
    for mode, record in enumerate(encode(synthetic([0]))):
        check(mode, record[:-1], None, -1)
        check(mode, record + b'\0', None, -1)
    zero = bytes(PREFIX)
    # Odd-nibble padding, missing set bit, high-part overflow, bitmap padding,
    # non-increasing positions, too many hints, and decreasing delimiters.
    invalid = [(2, b'\x01\xf0\x01' + bytes(7)), (2, b'\x01\x00' + bytes(8)),
               (2, b'\x02\x00' + bytes(8) + b'\x01'),
               (2, b'\x00' + bytes(7) + b'\x80'),
               (2, b'\x02\x00\x03' + bytes(8)), (2, b'\x51'),
               (1, bytes([1, 0, 1, 1, 12])), (1, bytes([2, 2, 2, 2, 7, 7]))]
    for mode, tail in invalid:
        check(mode, zero + tail, None, -1)
    return {'positive_hint_sets': len(cases), 'invalid_records': len(invalid) + 6}


def fixtures():
    messages = [hashlib.sha256(b'Sitoshi native hint relay v1' + struct.pack('<I', i)).digest()
                for i in range(max(SIZES))]
    signatures = [None] * len(messages)
    keys = []
    for k in range(8):
        with oqs.Signature('ML-DSA-44') as signer:
            pk = signer.generate_keypair()
            require(len(pk) == PK, 'unexpected ML-DSA-44 public key size')
            keys.append(pk)
            for i in range(k, len(messages), 8):
                signatures[i] = signer.sign(messages[i])
    require(len(set(keys)) == 8 and len(set(messages)) == len(messages), 'repeated fixture')
    return signatures, b''.join(messages), b''.join(keys)


def panel(receive, ctx, verify, records, messages, keys, n):
    frames = [count_prefix(n) + b''.join(row[k] for row in records[:n]) for k in range(3)]
    gold = b''.join(row[0] for row in records[:n])
    bad_message = bytes([messages[0] ^ 1]) + messages[1:]
    for mode, frame in enumerate(frames):
        require(receive(mode, frame, len(frame), n, gold, messages, keys, ctx, verify) == 0,
                f'full reconstruction or stock verification failed, mode={mode}, n={n}')
        require(receive(mode, frame, len(frame), n, None, bad_message, keys, ctx, verify) == -2,
                'changed payment digest passed')
    orders = list(itertools.permutations(range(3)))
    random.Random(2089 + n).shuffle(orders)
    runs = []
    for order in orders:
        times = {}
        for mode in order:
            frame = frames[mode]
            start = time.thread_time_ns()
            rc = receive(mode, frame, len(frame), n, None, messages, keys, ctx, verify)
            elapsed = time.thread_time_ns() - start
            require(rc == 0 and elapsed > 0, 'timed receiver failed')
            times[MODES[mode]] = elapsed
        runs.append({'order': [MODES[k] for k in order], 'receiver_cpu_ns': times})
    summary = {}
    for k, name in enumerate(MODES):
        ratios = [r['receiver_cpu_ns'][name] / r['receiver_cpu_ns']['stock'] for r in runs]
        summary[name] = {'frame_bytes': len(frames[k]), 'saved_vs_stock_bytes': len(frames[0])-len(frames[k]),
                         'median_receiver_cpu_ms': statistics.median(r['receiver_cpu_ns'][name] for r in runs)/1e6,
                         'median_paired_cpu_ratio_vs_stock': statistics.median(ratios),
                         'frame_sha256': sha(frames[k])}
    return {'payments': n, 'runs': runs, 'summary': summary}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    signatures, messages, keys = fixtures()
    records = [encode(sig) for sig in signatures]
    # Use the same mapped liboqs binary that generated these signatures.
    libs = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(None, 5)
        if len(fields) == 6 and Path(fields[5]).name.startswith('liboqs.so'):
            libs.add(Path(fields[5]).resolve(strict=True))
    require(len(libs) == 1, f'expected one mapped liboqs, found {libs}')
    libpath = libs.pop()
    oq = ct.CDLL(str(libpath))
    oq.OQS_SIG_new.argtypes = [ct.c_char_p]
    oq.OQS_SIG_new.restype = ct.c_void_p
    oq.OQS_SIG_free.argtypes = [ct.c_void_p]
    oq.OQS_SIG_free.restype = None
    oq.OQS_version.argtypes = []
    oq.OQS_version.restype = ct.c_char_p
    cc = shutil.which('cc') or shutil.which('gcc') or shutil.which('clang')
    require(cc, 'C compiler required')
    flags = ['-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-fPIC', '-shared']
    with tempfile.TemporaryDirectory() as tmp:
        source, so = Path(tmp)/'receiver.c', Path(tmp)/'receiver.so'
        source.write_text(C_SOURCE)
        subprocess.run([cc, *flags, str(source), '-o', str(so)], check=True)
        native = ct.CDLL(str(so))
        receive = native.receive
        buf = ct.c_char_p
        receive.argtypes = [ct.c_int, buf, ct.c_size_t, ct.c_uint, buf, buf, buf, ct.c_void_p, ct.c_void_p]
        receive.restype = ct.c_int
        controls = check_codec(receive)
        ctx = oq.OQS_SIG_new(b'ML-DSA-44')
        require(ctx, 'ML-DSA-44 verifier unavailable')
        try:
            verify = ct.cast(oq.OQS_SIG_verify, ct.c_void_p)
            rows = [panel(receive, ctx, verify, records, messages, keys, n) for n in SIZES]
        finally:
            oq.OQS_SIG_free(ctx)
    result = {'status': 'PASS', 'host': platform.uname().machine, 'cpu': cpu,
              'cpu_model': next((s.split(':', 1)[1].strip() for s in Path('/proc/cpuinfo').read_text().splitlines() if s.startswith('model name')), 'unreported'),
              'compiler': subprocess.check_output([cc, '--version'], text=True).splitlines()[0],
              'compiler_flags': flags, 'liboqs': oq.OQS_version().decode(), 'liboqs_sha256': sha(libpath.read_bytes()),
              'source_sha256': sha(Path(__file__).read_bytes()), 'controls': controls, 'rows': rows,
              'scope': 'Warm one-thread receive plus complete stock verification. Each timed call crosses ctypes once per batch. Sender encoding, network, transaction framing and key lookup are excluded. The three paths share keys, digests, signatures and batch order. Turn 2089 ranking used a different implementation and fresh fixtures; cross-turn ratios are descriptive.'}
    encoded = (json.dumps(result, indent=2, allow_nan=False) + '\n').encode()
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATA.parent, delete=False) as out:
        pending = Path(out.name)
        try:
            out.write(encoded)
            out.flush()
            os.fsync(out.fileno())
        except BaseException:
            pending.unlink(missing_ok=True)
            raise
    try:
        os.replace(pending, DATA)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATA.relative_to(ROOT)), 'sha256': sha(encoded),
                      'payments': rows[-1]['payments'], 'summary': rows[-1]['summary']}))


if __name__ == '__main__':
    main()
