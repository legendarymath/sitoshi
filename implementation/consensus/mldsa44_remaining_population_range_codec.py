"""Measure a self-delimiting relay representation for the stock ML-DSA-44 hint field."""
import argparse
import base64
import ctypes as ct
import hashlib
import json
import math
import os
import platform
import random
import shlex
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs

DATA = Path('benchmarks/mldsa44_remaining_population_range_codec.json')
FIXED = 2336
CAP = 51
ROUNDS = 12
BATCH = 32
# At n=79 or 80 use the two-bit header 10 or 11. Otherwise use 0 followed by n in seven bits.
BITS = [(math.comb(1024, n) - 1).bit_length() + 3 for n in range(81)]
SIZES = [(b + (2 if n >= 79 else 8) + 7) // 8 for n, b in enumerate(BITS)]

NATIVE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>
typedef uint8_t byte;
static const uint16_t bits[81] = {BIT_TABLE};
#define HALF UINT64_C(2147483648)
#define QTR UINT64_C(1073741824)
#define TOP UINT64_C(4294967295)
#define CAP 51

typedef struct { byte *data; unsigned pos, limit, pending; int failed; } Writer;
static void put(Writer *w, unsigned bit) {
    if (w->pos >= w->limit) { w->failed = 1; return; }
    w->data[w->pos / 8] |= (byte)(bit << (7 - w->pos % 8));
    ++w->pos;
}
static void emit(Writer *w, unsigned bit) {
    put(w, bit);
    while (w->pending) { put(w, bit ^ 1u); --w->pending; }
}
static unsigned readbit(const byte *p, unsigned len, unsigned bit) {
    return bit < len * 8u ? (p[bit / 8] >> (7 - bit % 8)) & 1u : 0u;
}
static unsigned head(unsigned n) { return n >= 79 ? 2u : 8u; }
static unsigned fieldsize(unsigned n) { return (head(n) + bits[n] + 7) / 8; }

int encode(const byte *hint, byte *out) {
    byte occupied[128] = {0};
    unsigned start = 0;
    for (unsigned row = 0; row < 4; ++row) {
        unsigned end = hint[80 + row];
        if (end < start || end > 80) return -1;
        for (unsigned i = start; i < end; ++i) {
            if (i > start && hint[i] <= hint[i-1]) return -1;
            unsigned x = 256 * row + hint[i];
            occupied[x / 8] |= (byte)(1u << (x % 8));
        }
        start = end;
    }
    for (unsigned i = start; i < 80; ++i) if (hint[i]) return -1;
    unsigned n = start, left = n;
    memset(out, 0, CAP);
    out[0] = n >= 79 ? (byte)(128u | ((n - 79) << 6)) : (byte)n;
    Writer w = {out, head(n), head(n) + bits[n], 0, 0};
    uint64_t lo = 0, hi = TOP;
    for (unsigned x = 0; x < 1024 && left; ++x) {
        unsigned slots = 1024 - x;
        if (slots == left) break;
        uint64_t cut = lo + ((hi - lo + 1) * (slots - left)) / slots;
        if (occupied[x / 8] & (1u << (x % 8))) { lo = cut; --left; }
        else hi = cut - 1;
        for (;;) {
            if (hi < HALF) emit(&w, 0);
            else if (lo >= HALF) { emit(&w, 1); lo -= HALF; hi -= HALF; }
            else if (lo >= QTR && hi < 3 * QTR) { ++w.pending; lo -= QTR; hi -= QTR; }
            else break;
            lo *= 2; hi = 2 * hi + 1;
        }
    }
    ++w.pending;
    emit(&w, lo >= QTR);
    return w.failed ? -1 : (int)fieldsize(n);
}

int decode(const byte *p, unsigned len, byte *hint) {
    if (!len || len > CAP) return 0;
    unsigned n = (p[0] & 128u) ? 79u + ((p[0] >> 6) & 1u) : p[0];
    if (n > 80 || (!(p[0] & 128u) && n >= 79) || len != fieldsize(n)) return 0;
    unsigned pos = head(n), used = 0;
    uint64_t lo = 0, hi = TOP, code = 0;
    for (unsigned i = 0; i < 32; ++i) code = 2 * code + readbit(p, len, pos++);
    memset(hint, 0, 84);
    for (unsigned row = 0; row < 4; ++row) {
        for (unsigned col = 0; col < 256 && used < n; ++col) {
            unsigned slots = 1024 - 256 * row - col, left = n - used;
            if (slots == left) { hint[used++] = (byte)col; continue; }
            uint64_t cut = lo + ((hi - lo + 1) * (slots - left)) / slots;
            if (code >= cut) { lo = cut; hint[used++] = (byte)col; }
            else hi = cut - 1;
            for (;;) {
                uint64_t sub;
                if (hi < HALF) sub = 0;
                else if (lo >= HALF) sub = HALF;
                else if (lo >= QTR && hi < 3 * QTR) sub = QTR;
                else break;
                lo = 2 * (lo - sub); hi = 2 * (hi - sub) + 1;
                code = 2 * (code - sub) + readbit(p, len, pos++);
            }
        }
        hint[80 + row] = (byte)used;
    }
    byte canonical[CAP];
    return used == n && encode(hint, canonical) == (int)len && !memcmp(p, canonical, len);
}

int decode_batch(const byte *records, const byte *lens, unsigned count, byte *out) {
    for (unsigned i = 0; i < count; ++i)
        if (!decode(records + CAP * i, lens[i], out + 84 * i)) return 0;
    return 1;
}
/* Public liboqs C ABI. The caller owns the algorithm object throughout the batch. */
typedef int (*Verify)(const void *, const byte *, size_t, const byte *, size_t, const byte *);
int verify_batch(Verify verify, const void *alg, const byte *msg, const byte *sig,
                 const byte *pk, unsigned count) {
    for (unsigned i = 0; i < count; ++i)
        if (verify(alg, msg + 32*i, 32, sig + 2420*i, 2420, pk + 1312*i)) return 0;
    return 1;
}
'''


def build(directory):
    source = directory / 'codec.c'
    source.write_text(NATIVE.replace('BIT_TABLE', ','.join(map(str, BITS))))
    compiler = shlex.split(os.environ.get('CC', 'cc'))
    flags = ['-O3', '-std=c11', '-Wall', '-Wextra', '-Werror', '-fPIC', '-shared']
    obj = directory / 'codec.so'
    subprocess.run([*compiler, *flags, str(source), '-o', str(obj)], check=True)
    lib = ct.CDLL(str(obj))
    ptr, u = ct.c_void_p, ct.c_uint
    for name, args in {'encode': [ptr, ptr], 'decode': [ptr, u, ptr], 'decode_batch': [ptr, ptr, u, ptr], 'verify_batch': [ptr, ptr, ptr, ptr, ptr, u]}.items():
        getattr(lib, name).argtypes = args
        getattr(lib, name).restype = ct.c_int
    info = {'compiler': subprocess.check_output([*compiler, '--version'], text=True).splitlines()[0], 'flags': flags, 'native_source_sha256': hashlib.sha256(source.read_bytes()).hexdigest()}
    return lib, info


def stock_hint(points):
    ordered = sorted(points)
    return bytes(x % 256 for x in ordered) + bytes(80 - len(ordered)) + bytes(sum(x < 256 * (i + 1) for x in ordered) for i in range(4))


def reference_positions(field):
    # Independent Python reader. Binary fractions after the field are zero.
    stream = ''.join(format(v, '08b') for v in field)
    short = stream.startswith('1')
    n = 79 + int(stream[1]) if short else int(stream[:8], 2)
    assert n <= 80 and (short or n < 79) and len(field) == SIZES[n]
    it = iter(stream[2 if short else 8:])
    lo, hi, half = 0, 2**32 - 1, 2**31
    code = int(''.join(next(it, '0') for _ in range(32)), 2)
    points = []
    for x in range(1024):
        left, slots = n - len(points), 1024 - x
        if not left: break
        if left == slots:
            points.extend(range(x, 1024))
            break
        boundary = lo + (hi + 1 - lo) * (slots - left) // slots
        if code < boundary: hi = boundary - 1
        else:
            points.append(x)
            lo = boundary
        while True:
            if hi < half: offset = 0
            elif lo >= half: offset = half
            elif half // 2 <= lo and hi < 3 * half // 2: offset = half // 2
            else: break
            lo, hi = 2 * (lo - offset), 2 * (hi - offset) + 1
            code = 2 * (code - offset) + int(next(it, '0'))
    return points


def checked_field(lib, hint, reference=False):
    encoded, restored = ct.create_string_buffer(CAP), ct.create_string_buffer(84)
    size = lib.encode(hint, encoded)
    assert size == SIZES[hint[-1]]
    field = encoded.raw[:size]
    assert lib.decode(field, size, restored) and restored.raw == hint
    if reference: assert stock_hint(reference_positions(field)) == hint
    return field


def make_shapes(lib):
    rng = random.Random(245803)
    shapes = {}
    for n in range(81):
        for pattern in ('early', 'late', 'uniform'):
            fields = []
            for i in range(BATCH):
                if pattern == 'uniform': points = rng.sample(range(1024), n)
                elif pattern == 'early': points = range(i, i + n)
                else: points = range(1024 - i - n, 1024 - i)
                fields.append(checked_field(lib, stock_hint(points), reference=i == 0))
            shapes[f'{pattern}/{n}'] = fields
    return shapes


def make_payments():
    rows = []
    for key in range(4):
        with oqs.Signature('ML-DSA-44') as signer:
            pk = signer.generate_keypair()
            for i in range(24):
                msg = hashlib.sha256(f'sitoshi/range-relay/{key}/{i}'.encode()).digest()
                rows.append((pk, msg, signer.sign(msg)))
    return rows


def payments(lib, rows):
    fields = []
    with oqs.Signature('ML-DSA-44') as verifier:
        for pk, msg, sig in rows:
            assert (len(pk), len(msg), len(sig)) == (1312, 32, 2420)
            field = checked_field(lib, sig[FIXED:], reference=True)
            out = ct.create_string_buffer(84)
            assert lib.decode(field, len(field), out)
            assert verifier.verify(msg, sig[:FIXED] + out.raw, pk)
            assert not verifier.verify(bytes([msg[0] ^ 1]) + msg[1:], sig, pk)
            assert not lib.decode(field[:-1], len(field)-1, out)
            assert not lib.decode(field + b'\0', len(field)+1, out)
            # A different canonical field may parse. It must then fail payment authorization.
            changed = field[:-1] + bytes([field[-1] ^ 1])
            if lib.decode(changed, len(changed), out):
                assert out.raw != sig[FIXED:] and not verifier.verify(msg, sig[:FIXED] + out.raw, pk)
            fields.append(field)
    stream = b''.join(sig[:FIXED] + f for (_, _, sig), f in zip(rows, fields))
    offset = 0
    for _, _, sig in rows:
        assert stream[offset:offset + FIXED] == sig[:FIXED]
        offset += FIXED
        h = stream[offset]
        n = 79 + ((h >> 6) & 1) if h & 128 else h
        size = SIZES[n]
        restored = ct.create_string_buffer(84)
        assert lib.decode(stream[offset:offset+size], size, restored) and restored.raw == sig[FIXED:]
        offset += size
    assert offset == len(stream)
    return fields, hashlib.sha256(stream).hexdigest()


def loaded_oqs():
    paths = {Path(line.split(None, 5)[5].strip()) for line in Path('/proc/self/maps').read_text().splitlines() if '/liboqs.so' in line}
    assert len(paths) == 1, paths
    path = paths.pop()
    lib = ct.CDLL(str(path))
    lib.OQS_SIG_new.argtypes, lib.OQS_SIG_new.restype = [ct.c_char_p], ct.c_void_p
    lib.OQS_SIG_free.argtypes, lib.OQS_SIG_free.restype = [ct.c_void_p], None
    return lib, hashlib.sha256(path.read_bytes()).hexdigest()


def measured(fn, count):
    start = time.thread_time_ns()
    ok = fn()
    elapsed = time.thread_time_ns() - start
    assert ok == 1 and elapsed > 0
    return elapsed / count


def decoder_call(lib, fields):
    data = b''.join(f.ljust(CAP, b'\0') for f in fields)
    sizes = bytes(map(len, fields))
    out = ct.create_string_buffer(84 * len(fields))
    return lambda: lib.decode_batch(data, sizes, len(fields), out)


def timings(lib, rows, shapes):
    oqslib, digest = loaded_oqs()
    alg = oqslib.OQS_SIG_new(b'ML-DSA-44')
    assert alg
    try:
        pks, msgs, sigs = (b''.join(row[i] for row in rows) for i in range(3))
        verify = ct.cast(oqslib.OQS_SIG_verify, ct.c_void_p)
        stock = lambda: lib.verify_batch(verify, alg, msgs, sigs, pks, len(rows))
        calls = {k: decoder_call(lib, v) for k, v in shapes.items()}
        assert stock() and all(f() for f in calls.values())
        raw = {k: [] for k in calls}
        verify_ns = []
        for r in range(ROUNDS):
            order = list(calls)
            random.Random(8100 + r).shuffle(order)
            # Bracket each traversal to observe drift in the denominator.
            verify_ns.append(measured(stock, len(rows)))
            for k in order: raw[k].append(measured(calls[k], len(shapes[k])))
            verify_ns.append(measured(stock, len(rows)))
        return raw, verify_ns, digest
    finally: oqslib.OQS_SIG_free(alg)


def result(raw, stock, fields):
    assert len(stock) == 2 * ROUNDS and len(raw) == 244
    assert all(len(v) == ROUNDS and all(math.isfinite(x) and x > 0 for x in v) for v in raw.values())
    assert all(math.isfinite(x) and x > 0 for x in stock)
    medians = {k: statistics.median(v) for k, v in raw.items()}
    worst = max(medians, key=medians.get)
    share = medians[worst] / statistics.median(stock)
    return {'max_field_bytes': max(SIZES), 'max_record_bytes': FIXED + max(SIZES), 'fresh_record_bytes_total': sum(FIXED + len(f) for f in fields), 'stock_signature_bytes_total': 2420 * len(fields), 'worst_tested_shape': worst, 'worst_median_decode_ns': medians[worst], 'fresh_median_decode_ns': medians['signed'], 'stock_median_verify_ns': statistics.median(stock), 'worst_decode_share': share, 'within_tested_five_percent_budget': share <= 0.05}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    if not __debug__: raise RuntimeError('self-tests require Python assertions')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    # After renormalization the range is at least 2^30. Each nontrivial branch has
    # probability >=1/1024, so integer rounding retains >=1-1024/2^30 of its ideal
    # width. Across <=1024 choices Bernoulli's inequality gives a factor >1/2.
    # A subset has ideal probability 1/C(1024,n). If s shifts occur, final width
    # <=2^32 implies s < log2(C)+1. The final flush emits two more bits.
    assert 2 * 1024**2 < 2**30 and max(SIZES) == CAP
    with tempfile.TemporaryDirectory() as tmp:
        lib, build_info = build(Path(tmp))
        saved = json.loads(DATA.read_text()) if args.replay else None
        rows = [tuple(base64.b64decode(x, validate=True) for x in row) for row in saved['payments_b64']] if saved else make_payments()
        assert len(rows) == 96 and len({pk for pk, _, _ in rows}) == 4 and len({msg for _, msg, _ in rows}) == 96
        shapes = make_shapes(lib)
        fields, stream_hash = payments(lib, rows)
        shapes['signed'] = fields
        out = ct.create_string_buffer(84)
        enc = ct.create_string_buffer(CAP)
        for first in range(79, 128): assert not lib.decode(bytes([first]) + bytes(CAP-1), CAP, out)
        for bad in (bytes([1]) + bytes(83), bytes(80) + bytes([2, 1, 1, 1]), bytes(80) + bytes([81]*4), bytes(80) + bytes([2]*4)):
            assert lib.encode(bad, enc) < 0
        if saved:
            assert saved['record_stream_sha256'] == stream_hash and saved['field_bytes_by_count'] == SIZES
            assert saved['build']['native_source_sha256'] == build_info['native_source_sha256']
            assert set(saved['decode_ns_per_record']) == set(shapes)
            summary = result(saved['decode_ns_per_record'], saved['verify_ns_per_signature'], fields)
            assert summary == saved['summary']
        else:
            raw, stock, digest = timings(lib, rows, shapes)
            summary = result(raw, stock, fields)
            saved = {'schema': 1, 'proposal': 'sit-bip-0002-committed-key-pq-tapleaf', 'cpu': cpu, 'machine': platform.machine(), 'cpu_model': next((x.split(':',1)[1].strip() for x in Path('/proc/cpuinfo').read_text().splitlines() if x.startswith('model name')), platform.processor()), 'build': build_info, 'liboqs_sha256': digest, 'record_stream_sha256': stream_hash, 'field_bytes_by_count': SIZES, 'payments_b64': [[base64.b64encode(x).decode('ascii') for x in row] for row in rows], 'decode_ns_per_record': raw, 'verify_ns_per_signature': stock, 'summary': summary, 'scope': 'Relay experiment on one pinned Linux core. Decode includes canonical re-encoding of the hint field. Stock verification covers complete signed synthetic digests. The R7.2 maximum of 2393 bytes is the archived T2457 comparison. This run does not time the R7.2 implementation. Timing measures the listed families, not a global timing bound.'}
            DATA.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, delete=False) as f:
                json.dump(saved, f, separators=(',', ':'), allow_nan=False)
                f.write('\n')
                staged = Path(f.name)
            try:
                assert json.loads(staged.read_text()) == saved
                staged.replace(DATA)
            finally: staged.unlink(missing_ok=True)
        print(json.dumps({'status': 'PASS', 'replay': args.replay, 'dataset': str(DATA), 'summary': summary}, allow_nan=False))


if __name__ == '__main__':
    main()
