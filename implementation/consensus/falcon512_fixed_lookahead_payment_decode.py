"""Measure coefficient decoding and full Falcon-padded-512 verification on valid payments."""
import argparse
import ctypes as C
import hashlib
import json
import os
import platform
import re
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs


SUITE = 'Falcon-padded-512'
DATA = Path('benchmarks/falcon512_fixed_lookahead_payment_decode.json')
SCHEMA = 'falcon512-payment-decode-v1'
KEYS = 2
SLOTS = 64
REPEATS = 16
KINDS = ('scalar', 'lookahead', 'stock_full')
ORDERS = ('four_at_a_time', 'all_slots')
CONDITIONS = tuple((kind, order) for kind in KINDS for order in ORDERS)
# Every condition occupies each timing position once. Ordered adjacent pairs balance, too.
BASE_ORDER = (0, 1, 5, 2, 4, 3)
V = C.c_void_p
I = C.c_int
Z = C.c_size_t
COEFFS = C.c_int16 * 512

NATIVE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>

#define BODY 625u
#define SIG 666u
#define N 512u

typedef int (*decoder)(const uint8_t *, int16_t *);

static int padding_ok(const uint8_t *p, unsigned bits) {
    unsigned byte = bits >> 3;
    unsigned used = bits & 7u;
    if (used) {
        if (p[byte] & ((1u << (8u - used)) - 1u)) return 0;
        ++byte;
    }
    for (; byte < BODY; ++byte) if (p[byte]) return 0;
    return 1;
}

/* Reference reader. A byte carries the sign and low seven magnitude bits.
   Each following zero before the stop bit adds 128 to the magnitude. */
static int scalar(const uint8_t *sig, int16_t *out) {
    if (sig[0] != 0x39) return 0;
    const uint8_t *p = sig + 41;
    uint32_t acc = 0;
    unsigned pos = 0, left = 0;
    for (unsigned i = 0; i < N; ++i) {
        if (pos == BODY) return 0;
        acc = (acc << 8) | p[pos++];
        unsigned prefix = (acc >> left) & 255u;
        int mag = (int)(prefix & 127u);
        for (;;) {
            if (!left) {
                if (pos == BODY) return 0;
                acc = (acc << 8) | p[pos++];
                left = 8;
            }
            if ((acc >> --left) & 1u) break;
            mag += 128;
            if (mag > 2047) return 0;
        }
        if ((prefix & 128u) && !mag) return 0;
        out[i] = (int16_t)((prefix & 128u) ? -mag : mag);
    }
    return padding_ok(p, 8u * pos - left);
}

/* The longest valid coefficient uses 24 bits. Four consecutive bytes cover
   that coefficient at every bit alignment. The final load stays in bounds. */
static int lookahead(const uint8_t *sig, int16_t *out) {
    if (sig[0] != 0x39) return 0;
    const uint8_t *p = sig + 41;
    unsigned bit = 0;
    for (unsigned i = 0; i < N; ++i) {
        unsigned pos = bit >> 3;
        uint32_t w = 0;
        if (pos + 4 <= BODY) {
            w = ((uint32_t)p[pos] << 24) | ((uint32_t)p[pos+1] << 16)
              | ((uint32_t)p[pos+2] << 8) | p[pos+3];
        } else {
            for (unsigned j = 0; pos + j < BODY; ++j)
                w |= (uint32_t)p[pos+j] << (24u - 8u*j);
        }
        w <<= bit & 7u;
        unsigned high = (unsigned)__builtin_clz((w << 8) | 1u);
        if (high > 15u) return 0;
        bit += 9u + high;
        if (bit > 8u * BODY) return 0;
        int mag = (int)((w >> 24) & 127u) + (int)(high << 7);
        if ((w >> 31) && !mag) return 0;
        out[i] = (int16_t)((w >> 31) ? -mag : mag);
    }
    return padding_ok(p, bit);
}

int decode_one(const uint8_t *sig, int mode, int16_t *out) {
    return (mode ? lookahead : scalar)(sig, out);
}

int decode_many(const uint8_t *sigs, const uint8_t *order, size_t count, int mode) {
    decoder decode = mode ? lookahead : scalar;
    int16_t out[N];
    for (size_t j = 0; j < count; ++j) {
        if (!decode(sigs + SIG * order[j], out)) return 0;
        /* Make all output stores observable without timing a second pass. */
        __asm__ __volatile__("" : : "m"(out) : "memory");
    }
    return 1;
}

struct OQS_SIG;
typedef int (*verify_fn)(const struct OQS_SIG *, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *);
int stock_many(verify_fn verify, const struct OQS_SIG *ctx, const uint8_t *pk,
               const uint8_t *msgs, const uint8_t *sigs, const uint8_t *order,
               size_t count) {
    for (size_t j = 0; j < count; ++j) {
        unsigned slot = order[j];
        if (verify(ctx, msgs + 32u*slot, 32, sigs + SIG*slot, SIG, pk) != 0)
            return 0;
    }
    return 1;
}
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def build(directory):
    source = directory / 'decode.c'
    binary = directory / 'decode.so'
    source.write_text(NATIVE)
    flags = ['-std=gnu11', '-O3', '-march=native', '-fPIC', '-shared']
    cc = os.environ.get('CC', 'cc')
    subprocess.run([cc, *flags, str(source), '-o', str(binary)], check=True)
    native = C.CDLL(str(binary))
    native.decode_one.argtypes = [V, I, V]
    native.decode_many.argtypes = [V, V, Z, I]
    native.stock_many.argtypes = [V, V, V, V, V, V, Z]
    for fn in (native.decode_one, native.decode_many, native.stock_many):
        fn.restype = I
    compiler = subprocess.check_output([cc, '--version'], text=True).splitlines()[0]
    return native, {'compiler': compiler, 'flags': flags, 'native_source_sha256': sha(NATIVE.encode())}


def loaded_oqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        parts = line.split(None, 5)
        if len(parts) == 6 and re.fullmatch(r'liboqs\.so(?:\.[\w.-]+)?', Path(parts[5]).name):
            paths.add(parts[5])
    require(len(paths) == 1, 'expected one mapped liboqs shared object: ' + str(paths))
    path = Path(paths.pop())
    lib = C.CDLL(str(path))
    lib.OQS_SIG_new.argtypes = [C.c_char_p]
    lib.OQS_SIG_new.restype = V
    lib.OQS_SIG_free.argtypes = [V]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = C.c_char_p
    return lib, {'path': str(path), 'sha256': sha(path.read_bytes()), 'version': lib.OQS_version().decode()}


def encode(coefficients):
    word = bits = 0
    for value in coefficients:
        mag = abs(value)
        require(mag <= 2047, 'coefficient magnitude')
        high, low = divmod(mag, 128)
        width = 9 + high
        prefix = (128 if value < 0 else 0) | low
        word = (word << width) | (prefix << (high + 1)) | 1
        bits += width
    require(bits <= 5000, 'body overflow')
    body = (word << (-bits % 8)).to_bytes((bits + 7) // 8, 'big')
    return body.ljust(625, b'\0')


def check_decode(native, signature, expected=None):
    require(len(signature) == 666, 'signature width')
    one, two = COEFFS(), COEFFS()
    require(native.decode_one(signature, 0, one) == 1, 'scalar rejected')
    require(native.decode_one(signature, 1, two) == 1, 'lookahead rejected')
    require(bytes(one) == bytes(two), 'coefficient disagreement')
    require(encode(one) == signature[41:], 'canonical round trip failed')
    if expected is not None:
        require(list(one) == expected, 'known coefficient vector')


def decoder_controls(native):
    header = bytes([0x39]) + bytes(40)
    edges = [0, 1, -1, 127, -127, 128, -128, 2047, -2047]
    vectors = [edges + [0] * (512 - len(edges))]
    # An exact-fill vector forces the final coefficient to use the short load.
    vectors.append([128] * 392 + [0] * 120)
    for vector in vectors:
        check_decode(native, header + encode(vector), vector)
    zero = header + encode([0] * 512)
    for bad in (bytes([0]) + zero[1:], zero[:-1] + bytes([1]),
                zero[:41] + bytes([128]) + zero[42:]):
        for mode in (0, 1):
            require(native.decode_one(bad, mode, COEFFS()) == 0, 'negative control accepted')


def payment(key, position):
    return hashlib.sha256(f'Sitoshi/Falcon/decode/v1/{key}/{position}'.encode()).digest()


def enroll(key):
    with oqs.Signature(SUITE) as signer:
        pk = signer.generate_keypair()
        sigs = [signer.sign(payment(key, i % 4)) for i in range(SLOTS)]
    return {'public_key': pk.hex(), 'signatures': [s.hex() for s in sigs]}


def fixtures(native, key, record):
    pk = bytes.fromhex(record['public_key'])
    signatures = [bytes.fromhex(s) for s in record['signatures']]
    require(len(pk) == 897 and len(signatures) == len(set(signatures)) == SLOTS, 'fixture inventory')
    msgs = [payment(key, i % 4) for i in range(SLOTS)]
    with oqs.Signature(SUITE) as verifier:
        for i, sig in enumerate(signatures):
            check_decode(native, sig)
            require(verifier.verify(msgs[i], sig, pk), 'stock rejected payment')
            require(not verifier.verify(msgs[i ^ 1], sig, pk), 'stock accepted changed payment')
    return pk, b''.join(msgs), b''.join(signatures)


def schedules():
    four = bytes(i for start in range(0, SLOTS, 4) for _ in range(REPEATS) for i in range(start, start + 4))
    all_slots = bytes(range(SLOTS)) * REPEATS
    require(sorted(four) == sorted(all_slots), 'unequal fixture frequencies')
    return dict(zip(ORDERS, (four, all_slots)))


def visit_order(r):
    return [CONDITIONS[(i + r) % len(CONDITIONS)] for i in BASE_ORDER]


def measure(native, lib, ctx, buffers):
    pk, msgs, sigs = buffers
    orders = schedules()
    verify = C.cast(lib.OQS_SIG_verify, V)
    def visit(kind, order):
        indices = orders[order]
        if kind == 'stock_full':
            return native.stock_many(verify, ctx, pk, msgs, sigs, indices, len(indices))
        return native.decode_many(sigs, indices, len(indices), int(kind == 'lookahead'))
    for kind, order in CONDITIONS:
        require(visit(kind, order) == 1, 'warmup failed')
    rows = []
    for r in range(len(CONDITIONS)):
        for kind, order in visit_order(r):
            start = time.thread_time_ns()
            ok = visit(kind, order)
            elapsed = time.thread_time_ns() - start
            require(ok == 1 and elapsed > 0, 'timed visit failed')
            rows.append([r, kind, order, elapsed])
    return rows


def summarize(rows):
    expected = [[r, kind, order] for r in range(6) for kind, order in visit_order(r)]
    require([row[:3] for row in rows] == expected, 'incomplete or unbalanced timing schedule')
    require(all(type(row[3]) is int and row[3] > 0 for row in rows), 'invalid CPU duration')
    samples = {(kind, order): [ns for _, k, o, ns in rows if (k, o) == (kind, order)] for kind, order in CONDITIONS}
    def paired(a, b):
        ratios = [x / y for x, y in zip(samples[a], samples[b])]
        return {'rounds': ratios, 'median': statistics.median(ratios)}
    return {
        'median_ns_per_check': {k + '/' + o: statistics.median(xs) / (SLOTS * REPEATS) for (k, o), xs in samples.items()},
        'lookahead_over_scalar': {o: paired(('lookahead', o), ('scalar', o)) for o in ORDERS},
        'all_slots_over_four_at_a_time': {k: paired((k, ORDERS[1]), (k, ORDERS[0])) for k in KINDS},
    }


def validate(native, data):
    require(data['schema'] == SCHEMA and data['suite'] == SUITE, 'dataset schema')
    require(data['build']['native_source_sha256'] == sha(NATIVE.encode()), 'decoder revision mismatch')
    require(data['checks_per_visit'] == SLOTS * REPEATS and len(data['keys']) == KEYS, 'dataset dimensions')
    require(len({k['public_key'] for k in data['keys']}) == KEYS, 'duplicate enrollment')
    for i, record in enumerate(data['keys']):
        fixtures(native, i, record)
        require(summarize(record['visits']) == record['summary'], 'summary replay failed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
    with tempfile.TemporaryDirectory() as tmp:
        native, build_info = build(Path(tmp))
        decoder_controls(native)
        if args.replay:
            data = json.loads(DATA.read_text())
            validate(native, data)
            print(json.dumps({'status': 'PASS', 'replayed': str(DATA), 'dataset_sha256': sha(DATA.read_bytes())}))
            return
        lib, backend = loaded_oqs()
        ctx = lib.OQS_SIG_new(SUITE.encode())
        require(ctx, 'stock verifier unavailable')
        records = []
        try:
            for i in range(KEYS):
                record = enroll(i)
                buffers = fixtures(native, i, record)
                record['visits'] = measure(native, lib, ctx, buffers)
                record['summary'] = summarize(record['visits'])
                records.append(record)
        finally:
            lib.OQS_SIG_free(ctx)
        cpuinfo = Path('/proc/cpuinfo').read_text().splitlines()
        data = {'schema': SCHEMA, 'suite': SUITE, 'keys': records, 'checks_per_visit': SLOTS * REPEATS,
                'cpu': cpu, 'machine': platform.machine(), 'kernel': platform.release(),
                'cpu_model': next((s.split(':', 1)[1].strip() for s in cpuinfo if s.startswith('model name')), None),
                'build': build_info, 'liboqs': backend, 'clock': 'CLOCK_THREAD_CPUTIME_ID via time.thread_time_ns',
                'scope': 'Valid synthetic payment digests after key resolution. Both orders read every signature equally often. The scalar decoder is an independent implementation. Stock full verification uses the installed liboqs backend. Component timings do not establish an end-to-end speedup or a consensus charge.'}
        validate(native, data)
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, delete=False) as out:
            staging = Path(out.name)
            try:
                json.dump(data, out, separators=(',', ':'), allow_nan=False)
                out.flush()
                os.fsync(out.fileno())
            except BaseException:
                staging.unlink(missing_ok=True)
                raise
        try:
            validate(native, json.loads(staging.read_text()))
            os.replace(staging, DATA)
        finally:
            staging.unlink(missing_ok=True)
        print(json.dumps({'status': 'PASS', 'dataset': str(DATA), 'summary': [r['summary'] for r in records]}))


if __name__ == '__main__':
    main()
