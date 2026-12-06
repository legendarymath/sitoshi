"""Measure reversible ML-DSA-44 hint transports on a pinned Linux CPU.

Each wire measurement covers one witness stack containing the public key and
signature. Transaction fields, scripts, control blocks and consensus pricing
are outside this measurement. The native timed path receives serialized
signatures and calls the same liboqs verifier for all three transports.
"""
import ctypes as ct
import hashlib
import itertools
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

ROOT = Path(__file__).resolve().parents[2]
DEST = ROOT / 'benchmarks' / 'mldsa44_hint_elias_fano_wire.json'
MODES = ('stock', 'trim', 'elias_fano')
PANELS = (16, 64, 256, 1024)
PREFIX, OMEGA, LANES, PK_BYTES = 2336, 80, 4, 1312
SIG_BYTES = PREFIX + OMEGA + LANES
U8P = ct.c_char_p
SIZE = ct.c_size_t

NATIVE = r'''
#include <stddef.h>
#include <stdint.h>
#include <string.h>

enum { PREFIX = 2336, HINT = 84, OMEGA = 80, PK = 1312, SIG = 2420 };

static unsigned bit(const uint8_t *p, unsigned i) {
    return (p[i / 8] >> (i % 8)) & 1u;
}

/* trim stores the used local indices followed by the four cumulative ends. */
static int trim(const uint8_t *p, size_t len, uint8_t *dst) {
    if (len < 4 || len > HINT) return 0;
    unsigned used = (unsigned)len - 4, start = 0;
    for (unsigned lane = 0; lane < 4; ++lane) {
        unsigned end = p[used + lane];
        if (end < start || end > used) return 0;
        for (unsigned i = start + 1; i < end; ++i)
            if (p[i - 1] >= p[i]) return 0;
        start = end;
    }
    if (start != used) return 0;
    memset(dst, 0, HINT);
    memcpy(dst, p, used);
    memcpy(dst + OMEGA, p + used, 4);
    return 1;
}

/* EF stores count, packed low bits, then a fixed-length high-bit vector.
   Both bit streams are LSB-first and share their boundary byte. */
static int ef(const uint8_t *p, size_t len, uint8_t *dst) {
    if (!len || p[0] > OMEGA) return 0;
    unsigned n = p[0];
    memset(dst, 0, HINT);
    if (!n) return len == 1;
    unsigned low = 0;
    while ((2u << low) * n <= 1024) ++low;
    unsigned high_bits = (1024u >> low) + n - 1;
    unsigned total = n * low + high_bits;
    if (len != 1u + (total + 7u) / 8u) return 0;
    ++p;
    if ((total % 8) && (p[total / 8] >> (total % 8))) return 0;
    int previous = -1;
    unsigned found = 0;
    for (unsigned pos = 0; pos < high_bits; ++pos) {
        if (!bit(p, n * low + pos)) continue;
        if (found >= n) return 0;
        unsigned id = (pos - found) << low;
        for (unsigned j = 0; j < low; ++j)
            id |= bit(p, found * low + j) << j;
        if (id >= 1024 || (int)id <= previous) return 0;
        dst[found++] = (uint8_t)(id % 256);
        ++dst[OMEGA + id / 256];
        previous = (int)id;
    }
    if (found != n) return 0;
    for (unsigned lane = 1; lane < 4; ++lane)
        dst[OMEGA + lane] += dst[OMEGA + lane - 1];
    return 1;
}

int decode_tail(int mode, const uint8_t *p, size_t len, uint8_t *dst) {
    if (mode == 1) return trim(p, len, dst);
    if (mode == 2) return ef(p, len, dst);
    return 0;
}

/* Opaque handle and public OQS_SIG_verify ABI, supplied by the Python host. */
struct OQS_SIG;
typedef int (*verify_fn)(const struct OQS_SIG *, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *);

int verify_panel(int mode, const struct OQS_SIG *alg, verify_fn verify,
                 const uint8_t *keys, const uint8_t *messages,
                 const uint8_t *wire, const size_t *ends, size_t count) {
    uint8_t restored[SIG];
    for (size_t i = 0; i < count; ++i) {
        const uint8_t *sig = wire + ends[i];
        size_t len = ends[i + 1] - ends[i];
        if (mode == 0) {
            if (len != SIG) return 0;
        } else {
            if (len < PREFIX || len > SIG) return 0;
            if (!decode_tail(mode, sig + PREFIX, len - PREFIX, restored + PREFIX)) return 0;
            memcpy(restored, sig, PREFIX);
            sig = restored;
        }
        if (verify(alg, messages + 32 * i, 32, sig, SIG, keys + PK * i) != 0) return 0;
    }
    return 1;
}
'''


def hint_ids(tail):
    assert len(tail) == 84
    ids = []
    start = 0
    for lane, end in enumerate(tail[OMEGA:]):
        assert start <= end <= OMEGA
        indices = tail[start:end]
        assert all(a < b for a, b in zip(indices, indices[1:]))
        ids.extend(256 * lane + x for x in indices)
        start = end
    assert not any(tail[start:OMEGA])
    return ids


def stock_tail(ids):
    indices = bytes(x % 256 for x in ids)
    ends = bytes(sum(x < limit for x in ids) for limit in (256, 512, 768, 1024))
    return indices.ljust(OMEGA, b'\0') + ends


def ef_encode(ids):
    n = len(ids)
    if n == 0:
        return b'\0'
    low = (1024 // n).bit_length() - 1
    low_mask = (1 << low) - 1
    word = 0
    for i, x in enumerate(ids):
        word |= (x & low_mask) << (low * i)
        word |= 1 << (n * low + (x >> low) + i)
    bits = n * low + (1024 >> low) + n - 1
    return bytes([n]) + word.to_bytes((bits + 7) // 8, 'little')


def tails(tail):
    ids = hint_ids(tail)
    return tail, tail[:len(ids)] + tail[OMEGA:], ef_encode(ids)


def build_native(tmp):
    src = tmp / 'hint_wire.c'
    so = tmp / 'hint_wire.so'
    src.write_text(NATIVE, encoding='utf-8')
    subprocess.run(['cc', '-std=c11', '-O3', '-Wall', '-Wextra', '-fPIC', '-shared', str(src), '-o', str(so)], check=True)
    native = ct.CDLL(str(so))
    native.decode_tail.argtypes = [ct.c_int, U8P, SIZE, ct.c_void_p]
    native.decode_tail.restype = ct.c_int
    native.verify_panel.argtypes = [ct.c_int, ct.c_void_p, ct.c_void_p, U8P, U8P, U8P, ct.POINTER(SIZE), SIZE]
    native.verify_panel.restype = ct.c_int
    return native


def check_codecs(native):
    rng = random.Random(1545)
    vectors = [sorted(rng.sample(range(1024), n)) for n in range(OMEGA + 1)]
    vectors.extend(([0], [1023], [0, 255, 256, 511, 512, 767, 768, 1023], list(range(944, 1024))))
    buf = ct.create_string_buffer(84)
    for ids in vectors:
        stock = stock_tail(ids)
        for mode, data in enumerate(tails(stock)[1:], 1):
            assert native.decode_tail(mode, data, len(data), buf) == 1 and buf.raw == stock
            assert native.decode_tail(mode, data[:-1], len(data) - 1, buf) == 0
    # A trimmed tail has variable-length index data. Appending a byte can
    # describe a different legal hint set, so test explicit inconsistent ends.
    invalid = [(1, bytes([2, 1, 2, 2, 2, 2])), (1, bytes([1, 0, 0, 0])),
               (2, bytes([81])), (2, bytes([0, 0])), (2, ef_encode([5, 5])),
               (2, b'\x01\0\0'), (2, ef_encode([0]) + b'\0')]
    dirty_pad = bytearray(ef_encode([7]))
    dirty_pad[-1] |= 128
    invalid.append((2, bytes(dirty_pad)))
    for mode, data in invalid:
        assert native.decode_tail(mode, data, len(data), buf) == 0
    return len(vectors)


def open_oqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        parts = line.split(maxsplit=5)
        if len(parts) == 6:
            path = Path(parts[5])
            if path.name == 'liboqs.so' or path.name.startswith('liboqs.so.'):
                paths.add(path.resolve())
    assert len(paths) == 1, f'Expected one loaded liboqs, found {paths}'
    path = paths.pop()
    lib = ct.CDLL(str(path))
    lib.OQS_SIG_new.argtypes = [U8P]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = U8P
    return lib, path


def corpus(native):
    keys, messages = [], []
    records = [[] for _ in MODES]
    counts = []
    buf = ct.create_string_buffer(84)
    with oqs.Signature('ML-DSA-44') as reader:
        for i in range(max(PANELS)):
            msg = hashlib.sha256(b'Sitoshi/MLDSA44/hint-wire/v1' + i.to_bytes(4, 'little')).digest()
            with oqs.Signature('ML-DSA-44') as signer:
                pk = signer.generate_keypair()
                sig = signer.sign(msg)
            assert len(pk) == PK_BYTES and len(sig) == SIG_BYTES
            assert reader.verify(msg, sig, pk)
            assert not reader.verify(bytes([msg[0] ^ 1]) + msg[1:], sig, pk)
            keys.append(pk)
            messages.append(msg)
            tail = sig[PREFIX:]
            counts.append(tail[-1])
            for mode, encoded in enumerate(tails(tail)):
                if mode:
                    assert native.decode_tail(mode, encoded, len(encoded), buf) == 1 and buf.raw == tail
                records[mode].append(sig[:PREFIX] + encoded)
    assert len(set(keys)) == len(keys)
    return b''.join(keys), b''.join(messages), records, counts


def compact_size_len(n):
    assert 0 <= n <= 65535
    return 1 if n < 253 else 3


def measure(native, lib, keys, msgs, records):
    wires = [b''.join(rows) for rows in records]
    ends = [(SIZE * (len(rows) + 1))(*itertools.accumulate(map(len, rows), initial=0)) for rows in records]
    verify = ct.cast(lib.OQS_SIG_verify, ct.c_void_p)
    alg = lib.OQS_SIG_new(b'ML-DSA-44')
    assert alg
    panels = []
    try:
        for n in PANELS:
            def run(mode):
                ok = native.verify_panel(mode, alg, verify, keys, msgs, wires[mode], ends[mode], n)
                if ok != 1:
                    raise ValueError(f'Native verify failed for {MODES[mode]} at panel {n}')
            for mode in range(3):
                run(mode)
            rounds = []
            for order in itertools.permutations(range(3)):
                times = {}
                for mode in order:
                    start = time.thread_time_ns()
                    run(mode)
                    times[MODES[mode]] = time.thread_time_ns() - start
                rounds.append({'order': [MODES[m] for m in order], 'thread_ns': times})
            # CompactSize item count, then CompactSize length and data per item.
            wire_bytes = {name: sum(1 + compact_size_len(PK_BYTES) + PK_BYTES + compact_size_len(len(sig)) + len(sig) for sig in rows[:n]) for name, rows in zip(MODES, records)}
            medians = {name: statistics.median(r['thread_ns'][name] for r in rounds) for name in MODES}
            delta = statistics.median(r['thread_ns']['elias_fano'] - r['thread_ns']['trim'] for r in rounds)
            panels.append({'signers': n, 'key_sig_stack_B': wire_bytes, 'trim_minus_ef_B': wire_bytes['trim'] - wire_bytes['elias_fano'], 'median_thread_ns': medians, 'median_paired_ef_minus_trim_ns': delta, 'rounds': rounds})
    finally:
        lib.OQS_SIG_free(alg)
    return panels


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    assert os.sched_getaffinity(0) == {cpu}
    with tempfile.TemporaryDirectory() as tmp:
        native = build_native(Path(tmp))
        boundary_vectors = check_codecs(native)
        keys, msgs, records, counts = corpus(native)
        lib, lib_path = open_oqs()
        panels = measure(native, lib, keys, msgs, records)
    assert all(p['key_sig_stack_B']['elias_fano'] < p['key_sig_stack_B']['stock'] for p in panels)
    digest = hashlib.sha256(keys + msgs + b''.join(records[0])).hexdigest()
    out = {'status': 'PASS', 'algorithm': 'ML-DSA-44', 'proposal': 'SIT-BIP-0002 first-use key and signature transport experiment', 'scope': 'Two-item key/signature stack. Timings include native transport decoding, prefix copy when needed, and stock liboqs verification. Keys and serialized signatures are resident in memory.', 'platform': platform.platform(), 'pinned_cpu': cpu, 'liboqs_version': lib.OQS_version().decode(), 'liboqs_path': str(lib_path), 'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0], 'compiler_flags': '-std=c11 -O3 -Wall -Wextra -fPIC -shared', 'corpus_sha256': digest, 'independent_keys': len(counts), 'changed_payments_rejected': len(counts), 'synthetic_vectors': boundary_vectors, 'hint_counts': counts, 'panels': panels}
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DEST.parent, delete=False) as f:
        tmp_path = Path(f.name)
        try:
            json.dump(out, f, indent=2, allow_nan=False)
            f.write('\n')
        except BaseException:
            tmp_path.unlink(missing_ok=True)
            raise
    try:
        assert json.loads(tmp_path.read_text()) == out
        os.replace(tmp_path, DEST)
    finally:
        tmp_path.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DEST.relative_to(ROOT)), 'panels': [{k: v for k, v in p.items() if k != 'rounds'} for p in panels]}))


if __name__ == '__main__':
    main()
