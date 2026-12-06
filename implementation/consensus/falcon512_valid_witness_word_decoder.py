"""Compare two decoders for the compressed s2 field in valid padded Falcon witnesses.

Run from the repository root with `measure`, then `replay`. Replay checks the
public signatures, codec results, panel schedule and recorded timing summary.
The timed region excludes key decoding, the Falcon equation and wire padding checks.
"""
import argparse
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import re
import shutil
import statistics
import subprocess
import tempfile
import time

import oqs

ALG = 'Falcon-padded-512'
N = 256
ROUNDS = 32
BODY = 625
DATA = Path('benchmarks/falcon512_valid_witness_word_decoder.json')
SOURCE = Path('/workspace/sitoshi/tools/liboqs-r625-src/src/sig/falcon/pqclean_falcon-padded-512_clean/codec.c')
U8 = ct.c_uint8
I16 = ct.c_int16
FLAGS = ['-std=c11', '-O3', '-fno-lto', '-fPIC', '-shared']


def require(condition, why):
    if not condition:
        raise ValueError(why)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def message(index):
    return hashlib.sha256(b'Sitoshi/valid-Falcon-witness-decoder/v1\x00' + index.to_bytes(4, 'big')).digest()


NATIVE = r'''
#include <stddef.h>
#include <stdint.h>
#include <limits.h>
_Static_assert(UINT_MAX == UINT32_MAX, "requires a 32-bit unsigned int");
/* STOCK_DECODER */

/* The high part of a Falcon magnitude is at most 15. The sign and low
   seven bits, plus the entire unary field, therefore fit in 24 bits. */
size_t word_decode(int16_t *out, unsigned logn, const void *src, size_t len) {
    const uint8_t *buf = src;
    if (logn != 9 || len > 2048) return 0;
    size_t bit = 0;
    for (size_t i = 0; i < 512; ++i) {
        const size_t pos = bit >> 3;
        if (pos >= len) return 0;
        const uint8_t *p = buf + pos;
        uint32_t w = (uint32_t)p[0] << 24;
        if (len - pos >= 4) {
            w |= ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | p[3];
        } else {
            if (len - pos >= 2) w |= (uint32_t)p[1] << 16;
            if (len - pos >= 3) w |= (uint32_t)p[2] << 8;
        }
        w <<= bit & 7u;
        /* The sentinel makes clz defined and yields 16 for a missing stop bit. */
        unsigned high = (unsigned)__builtin_clz((w << 8) | 0x8000u);
        if (high == 16) return 0;
        bit += 9u + high;
        if (bit > 8u * len) return 0;
        int mag = (int)((w >> 24) & 127u) + (int)(high << 7);
        if ((w >> 31) && mag == 0) return 0;
        out[i] = (int16_t)((w >> 31) ? -mag : mag);
    }
    unsigned tail = (unsigned)(bit & 7u);
    if (tail && (buf[bit >> 3] & ((1u << (8u - tail)) - 1))) return 0;
    return (bit + 7u) >> 3;
}

typedef size_t (*decoder)(int16_t *, unsigned, const void *, size_t);
int batch(unsigned variant, const uint8_t *bodies, const uint16_t *order,
          size_t count, uint64_t *receipt) {
    decoder f = variant ? word_decode : stock_decode;
    int16_t x[512];
    uint64_t sum = 0;
    for (size_t i = 0; i < count; ++i) {
        size_t row = order[i];
        if (row >= count) return 0;
        size_t used = f(x, 9, bodies + row * 625u, 625u);
        if (!used) return 0;
        sum = sum * UINT64_C(257) + used + (uint16_t)x[(73u * row) & 511u];
    }
    *receipt = sum;
    return 1;
}
'''


def build(directory):
    # Compile the upstream function itself. This translation unit needs no
    # SHAKE or entropy shims and makes no change to the installed library.
    original = SOURCE.read_bytes()
    source = original.decode()
    match = re.search(r'\bsize_t\s+(?P<name>(?:[A-Za-z_]\w*_comp_decode|Zf\(comp_decode\)))\s*\([^;{}]*\)\s*\{', source)
    require(match is not None, f'Cannot locate upstream comp_decode in {SOURCE}')
    depth = 1
    end = match.end()
    while end < len(source) and depth:
        depth += (source[end] == '{') - (source[end] == '}')
        end += 1
    require(depth == 0, 'unterminated upstream function')
    upstream = source[match.start():end]
    stock = upstream.replace(match.group('name'), 'stock_decode', 1)
    text = NATIVE.replace('/* STOCK_DECODER */', stock)
    cc = shutil.which('gcc') or shutil.which('clang')
    require(cc, 'C11 compiler required')
    unit = directory / 'panel.c'
    unit.write_text(text)
    so = directory / 'panel.so'
    subprocess.run([cc, *FLAGS, str(unit), '-o', str(so)], check=True)
    lib = ct.CDLL(str(so))
    for name in ('stock_decode', 'word_decode'):
        decoder = getattr(lib, name)
        decoder.argtypes = [ct.POINTER(I16), ct.c_uint, ct.POINTER(U8), ct.c_size_t]
        decoder.restype = ct.c_size_t
    lib.batch.argtypes = [ct.c_uint, ct.POINTER(U8), ct.POINTER(ct.c_uint16), ct.c_size_t, ct.POINTER(ct.c_uint64)]
    lib.batch.restype = ct.c_int
    provenance = {'upstream_file': str(SOURCE), 'codec_sha256': sha(original), 'function_sha256': sha(upstream.encode()), 'translation_unit_sha256': sha(text.encode()), 'compiler': subprocess.check_output([cc, '--version'], text=True).splitlines()[0], 'flags': FLAGS}
    return lib, provenance


def encode(values):
    # Independent MSB-first serialization. Each unary suffix ends in one.
    fields = []
    for value in values:
        mag = abs(value)
        require(mag <= 2047, 'coefficient outside Falcon bounds')
        fields.extend(('1' if value < 0 else '0', format(mag & 127, '07b'), '0' * (mag >> 7), '1'))
    bits = ''.join(fields)
    bits += '0' * (-len(bits) % 8)
    return int(bits, 2).to_bytes(len(bits) // 8, 'big')


def crosscheck(lib, body, expected=None):
    buf = (U8 * len(body)).from_buffer_copy(body)
    left, right = (I16 * 512)(), (I16 * 512)()
    a = lib.stock_decode(left, 9, buf, len(body))
    b = lib.word_decode(right, 9, buf, len(body))
    require(0 < a == b <= len(body) and bytes(left) == bytes(right), 'decoder disagreement')
    values = list(left)
    require(encode(values) == body[:a] and not any(body[a:]), 'canonical byte round-trip failed')
    if expected is not None:
        require(values == expected, 'known coefficient vector mismatch')
    return a


def controls(lib):
    # Cover every allowed signed value, including unary widths that seldom
    # occur in real signatures. These codec controls are outside the timer.
    values = list(range(-2047, 2048)) + [0]
    random.Random(763901).shuffle(values)
    for i in range(0, len(values), 512):
        row = values[i:i + 512]
        body = encode(row)
        crosscheck(lib, body, row)
        # The last coefficient of a canonical encoding needs the final byte.
        truncated = (U8 * (len(body) - 1)).from_buffer_copy(body[:-1])
        for f in (lib.stock_decode, lib.word_decode):
            require(f((I16 * 512)(), 9, truncated, len(truncated)) == 0, 'truncated control accepted')


def make_fixtures():
    rows = []
    for i in range(N):
        with oqs.Signature(ALG) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(message(i))
        rows.append({'pk_hex': pk.hex(), 'sig_hex': sig.hex()})
    return rows


def check_fixtures(lib, rows):
    require(len(rows) == N and len({r['pk_hex'] for r in rows}) == N, 'fresh-key count')
    bodies, used = [], []
    with oqs.Signature(ALG) as verifier:
        for i, row in enumerate(rows):
            pk, sig = bytes.fromhex(row['pk_hex']), bytes.fromhex(row['sig_hex'])
            require(len(pk) == 897 and len(sig) == 666 and sig[0] == 0x39, 'padded Falcon framing')
            require(verifier.verify(message(i), sig, pk), f'liboqs signature failure at {i}')
            body = sig[41:]
            used.append(crosscheck(lib, body))
            bodies.append(body)
    return (U8 * (N * BODY)).from_buffer_copy(b''.join(bodies)), used


def schedule(r):
    order = list(range(N))
    random.Random(710321 + r).shuffle(order)
    return (ct.c_uint16 * N)(*order)


def one_batch(lib, variant, bodies, order):
    receipt = ct.c_uint64()
    start = time.thread_time_ns()
    ok = lib.batch(variant, bodies, order, N, ct.byref(receipt))
    elapsed = time.thread_time_ns() - start
    require(ok == 1 and elapsed > 0, 'native batch failed')
    return elapsed, receipt.value


def measure(lib, bodies):
    for v in (0, 1):
        one_batch(lib, v, bodies, schedule(ROUNDS))
    samples = []
    for r in range(ROUNDS):
        order = schedule(r)
        first = r % 2
        pair = {}
        for variant in (first, 1 - first):
            pair[variant] = one_batch(lib, variant, bodies, order)
        require(pair[0][1] == pair[1][1], 'batch output receipts differ')
        samples.append({'round': r, 'first': first, 'stock_ns': pair[0][0], 'word_ns': pair[1][0], 'receipt': pair[0][1]})
    return samples


def summarize(samples):
    require(len(samples) == ROUNDS, 'round count')
    for r, s in enumerate(samples):
        require(s['round'] == r and s['first'] == r % 2, 'pair schedule')
        require(all(type(s[k]) is int and s[k] > 0 for k in ('stock_ns', 'word_ns')), 'invalid CPU sample')
    return {'median_stock_ns_per_signature': statistics.median(s['stock_ns'] / N for s in samples), 'median_word_ns_per_signature': statistics.median(s['word_ns'] / N for s in samples), 'median_paired_word_over_stock': statistics.median(s['word_ns'] / s['stock_ns'] for s in samples), 'rounds_word_faster': sum(s['word_ns'] < s['stock_ns'] for s in samples)}


def save(data):
    DATA.parent.mkdir(parents=True, exist_ok=True)
    tmp = None
    try:
        with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, delete=False) as f:
            tmp = Path(f.name)
            json.dump(data, f, sort_keys=True, indent=2, allow_nan=False)
            f.write('\n')
        os.replace(tmp, DATA)
    finally:
        if tmp is not None:
            tmp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['measure', 'replay'])
    mode = parser.parse_args().mode
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
    with tempfile.TemporaryDirectory() as tmp:
        lib, provenance = build(Path(tmp))
        controls(lib)
        if mode == 'measure':
            fixtures = make_fixtures()
            bodies, used = check_fixtures(lib, fixtures)
            samples = measure(lib, bodies)
            data = {'schema': 1, 'algorithm': ALG, 'scope': 'Decode the padded signature coefficient field only. One thread, one native batch call per sample. No FE-1 operands or full-verifier timings.', 'source': provenance, 'machine': platform.machine(), 'cpu': cpu, 'cpu_model': next((line.partition(':')[2].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), platform.machine()), 'liboqs': oqs.oqs_version(), 'clock': 'CLOCK_THREAD_CPUTIME_ID via Python thread_time_ns', 'fixtures': fixtures, 'consumed_bytes': used, 'samples': samples, 'summary': summarize(samples)}
            save(data)
        else:
            data = json.loads(DATA.read_text())
            require(data['schema'] == 1 and data['algorithm'] == ALG, 'dataset identity')
            for key in ('codec_sha256', 'function_sha256', 'translation_unit_sha256'):
                require(data['source'][key] == provenance[key], 'decoder source changed: ' + key)
            bodies, used = check_fixtures(lib, data['fixtures'])
            require(used == data['consumed_bytes'], 'coefficient length replay')
            require(summarize(data['samples']) == data['summary'], 'timing summary replay')
            for r, sample in enumerate(data['samples']):
                order = schedule(r)
                for v in (0, 1):
                    require(one_batch(lib, v, bodies, order)[1] == sample['receipt'], 'batch receipt replay')
    print(json.dumps({'status': 'PASS', 'mode': mode, 'dataset': str(DATA), 'dataset_sha256': sha(DATA.read_bytes()), 'signatures': N, 'paired_rounds': ROUNDS, **data['summary']}, sort_keys=True))


if __name__ == '__main__':
    main()
