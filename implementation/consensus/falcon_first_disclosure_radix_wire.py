"""Measure a lossless relay representation for Falcon-padded-512 disclosure keys.

The wire experiment uses a two-item disclosure stack as in the independent-owner
baseline. The receiver restores the stock key before verification. Timings cover
native decoding and OQS verification on resident inputs. Socket IO, script
execution, commitment hashing and transaction parsing are outside this interval.
"""
import ctypes as ct
import hashlib
import json
import os
import platform
import random
import statistics
import struct
import subprocess
import tempfile
import time
from pathlib import Path

import oqs

ALG = 'Falcon-padded-512'
Q = 12289
RADIX = 6145
STOCK = 897
PACKED = 872
OWNERS = 64
ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / 'benchmarks' / 'falcon_first_disclosure_radix_wire.json'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def stock_key(coefficients):
    require(len(coefficients) == 512, 'coefficient count')
    word = 0
    for value in coefficients:
        require(0 <= value < Q, 'field element')
        word = (word << 14) | value
    return b'\x09' + word.to_bytes(896, 'big')


def encode(key):
    require(len(key) == STOCK and key[0] == 9, 'stock key framing')
    payload = int.from_bytes(key[1:], 'big')
    values = [(payload >> (14 * j)) & 16383 for j in reversed(range(512))]
    require(all(v < Q for v in values), 'noncanonical stock key')
    wire = bytearray([0xc1])
    for offset in range(0, 510, 10):
        tails = 0
        for half in range(2):
            first = offset + 5 * half
            # Retain the leading digit. Split one low bit from each remaining
            # digit. The resulting mixed-radix integer fits in an unsigned u64.
            word = values[first]
            for j in range(4):
                value = values[first + 1 + j]
                word = word * RADIX + (value >> 1)
                tails |= (value & 1) << (4 * half + j)
            wire.extend(word.to_bytes(8, 'little'))
        wire.append(tails)
    wire.extend(struct.pack('<HH', *values[-2:]))
    require(len(wire) == PACKED, 'encoder length')
    return bytes(wire)


NATIVE = r'''
#include <stddef.h>
#include <stdint.h>

typedef int (*verify_fn)(const void *, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *);

int restore(const uint8_t *src, size_t n, uint8_t *dst) {
    if (n != 872 || src[0] != 0xc1) return 0;
    uint16_t coeff[512];
    size_t count = 0;
    const uint8_t *p = src + 1;
    for (int pair = 0; pair < 51; ++pair, p += 17) {
        for (int half = 0; half < 2; ++half) {
            uint64_t word = 0;
            for (int k = 7; k >= 0; --k) word = (word << 8) | p[8 * half + k];
            for (int k = 4; k >= 1; --k) {
                unsigned low = (p[16] >> (4 * half + k - 1)) & 1u;
                unsigned v = 2u * (unsigned)(word % 6145u) + low;
                if (v >= 12289u) return 0;
                coeff[count + k] = (uint16_t)v;
                word /= 6145u;
            }
            if (word >= 12289u) return 0;
            coeff[count] = (uint16_t)word;
            count += 5;
        }
    }
    for (int k = 0; k < 2; ++k) {
        unsigned v = p[2*k] | ((unsigned)p[2*k+1] << 8);
        if (v >= 12289u) return 0;
        coeff[count++] = (uint16_t)v;
    }
    dst[0] = 9;
    for (size_t i = 0; i < 512; i += 4) {
        uint64_t word = 0;
        for (int j = 0; j < 4; ++j) word = (word << 14) | coeff[i+j];
        for (int j = 6; j >= 0; --j) {
            dst[1 + (i/4)*7 + j] = (uint8_t)word;
            word >>= 8;
        }
    }
    return 1;
}

int verify_panel(const void *scheme, verify_fn verify, const uint8_t *keys,
                 const uint8_t *messages, const uint8_t *signatures,
                 size_t count, int compact) {
    uint8_t rebuilt[897];
    size_t stride = compact ? 872 : 897;
    for (size_t i = 0; i < count; ++i) {
        const uint8_t *key = keys + i * stride;
        if (compact) {
            if (!restore(key, stride, rebuilt)) return 0;
            key = rebuilt;
        }
        if (verify(scheme, messages + i*32, 32, signatures + i*666, 666, key) != 0)
            return 0;
    }
    return 1;
}
'''


def load_native(directory):
    src = directory / 'decode.c'
    so = directory / 'decode.so'
    src.write_text(NATIVE, encoding='ascii')
    subprocess.run(['cc', '-O3', '-std=c11', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC', str(src), '-o', str(so)], check=True)
    native = ct.CDLL(str(so))
    native.restore.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_void_p]
    native.restore.restype = ct.c_int
    native.verify_panel.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_char_p, ct.c_char_p, ct.c_char_p, ct.c_size_t, ct.c_int]
    native.verify_panel.restype = ct.c_int
    # Use the exact shared object loaded by liboqs-python for this process.
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and Path(fields[5]).name.startswith('liboqs.so'):
            paths.add(str(Path(fields[5]).resolve()))
    require(len(paths) == 1, f'expected one mapped liboqs shared object, found {paths}')
    lib = ct.CDLL(paths.pop())
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = ct.c_char_p
    return native, lib


def decode(native, wire):
    out = ct.create_string_buffer(STOCK)
    if native.restore(wire, len(wire), out):
        return out.raw
    return None


def codec_tests(native):
    rng = random.Random(0x534954)
    vectors = [[0] * 512, [Q-1] * 512, [0, 1, Q-2, Q-1] * 128]
    vectors.extend([rng.randrange(Q) for _ in range(512)] for _ in range(32))
    for values in vectors:
        key = stock_key(values)
        require(decode(native, encode(key)) == key, 'codec round trip')
    zero = encode(stock_key([0] * 512))
    bad = {'truncated': zero[:-1], 'trailing': zero + b'\x00', 'tag': b'\x09' + zero[1:]}
    # Both u64 lanes, all four split digits and both u16 tail fields have
    # representable values outside F_q. Construct the first invalid value.
    for half in range(2):
        start = 1 + 8 * half
        row = bytearray(zero)
        row[start:start+8] = (Q * RADIX**4).to_bytes(8, 'little')
        bad[f'leading_{half}'] = bytes(row)
        for j in range(4):
            row = bytearray(zero)
            row[start:start+8] = (6144 * RADIX**(3-j)).to_bytes(8, 'little')
            row[17] = 1 << (4 * half + j)
            bad[f'split_{half}_{j}'] = bytes(row)
    for j in range(2):
        row = bytearray(zero)
        struct.pack_into('<H', row, PACKED - 4 + j*2, Q)
        bad[f'tail_{j}'] = bytes(row)
    for label, wire in bad.items():
        require(decode(native, wire) is None, f'accepted invalid {label}')
    return {'synthetic_roundtrips': len(vectors), 'rejected_encodings': sorted(bad)}


def disclosure(sig, key):
    def item(data):
        require(253 <= len(data) <= 65535, 'fixture CompactSize domain')
        return b'\xfd' + struct.pack('<H', len(data)) + data
    return b'\x02' + item(sig) + item(key)


def measure(native, lib):
    tests = codec_tests(native)
    keys, compact_keys, messages, sigs = [], [], [], []
    stock_bytes = relay_bytes = 0
    witness_digest = hashlib.sha256()
    for i in range(OWNERS):
        payment = b'Sitoshi/Falcon/key-wire/v1\x00' + struct.pack('<IQ', i, 100000 + i)
        msg = hashlib.sha256(payment).digest()
        with oqs.Signature(ALG) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
            require(len(sig) == 666 and signer.verify(msg, sig, pk), 'stock signature')
            require(not signer.verify(hashlib.sha256(payment + b'!').digest(), sig, pk), 'message binding')
        wire = encode(pk)
        rebuilt = decode(native, wire)
        require(rebuilt == pk and encode(rebuilt) == wire, 'key reconstruction')
        witness = disclosure(sig, pk)
        require(disclosure(sig, rebuilt) == witness, 'witness reconstruction')
        stock_bytes += len(witness)
        relay_bytes += len(disclosure(sig, wire))
        witness_digest.update(witness)
        keys.append(pk)
        compact_keys.append(wire)
        messages.append(msg)
        sigs.append(sig)
    require(len(set(keys)) == OWNERS, 'expected independent keys')
    scheme = lib.OQS_SIG_new(ALG.encode())
    require(scheme, 'OQS_SIG_new failed')
    panels = [b''.join(keys), b''.join(compact_keys)]
    msgbuf, sigbuf = b''.join(messages), b''.join(sigs)
    verify = ct.cast(lib.OQS_SIG_verify, ct.c_void_p)
    samples = []
    try:
        for mode in (0, 1):
            require(native.verify_panel(scheme, verify, panels[mode], msgbuf, sigbuf, OWNERS, mode) == 1, 'warmup')
            foreign = (keys, compact_keys)[mode][1]
            require(native.verify_panel(scheme, verify, foreign, messages[0], sigs[0], 1, mode) == 0, 'foreign key accepted')
        for trial in range(16):
            first = trial % 2
            row = {'first': ('stock', 'compact')[first]}
            for mode in (first, 1-first):
                start = time.thread_time_ns()
                ok = native.verify_panel(scheme, verify, panels[mode], msgbuf, sigbuf, OWNERS, mode)
                elapsed = time.thread_time_ns() - start
                require(ok == 1 and elapsed > 0, 'timed verification')
                row[('stock_ns', 'compact_ns')[mode]] = elapsed
            samples.append(row)
    finally:
        lib.OQS_SIG_free(scheme)
    require(stock_bytes - relay_bytes == OWNERS * (STOCK - PACKED), 'wire accounting')
    return {'algorithm': ALG, 'owners': OWNERS, 'stock_key_bytes': len(keys[0]),
            'compact_key_bytes': len(compact_keys[0]), 'stock_disclosure_stack_bytes_total': stock_bytes,
            'compact_transport_stack_bytes_total': relay_bytes, 'saved_transport_bytes': stock_bytes-relay_bytes,
            'reconstructed_witness_sha256': witness_digest.hexdigest(), 'codec_tests': tests,
            'paired_thread_cpu': samples, 'median_compact_over_stock': statistics.median(r['compact_ns']/r['stock_ns'] for r in samples),
            'median_panel_ms': {k: statistics.median(r[k+'_ns'] for r in samples)/1e6 for k in ('stock', 'compact')},
            'scope': 'Two-item first-disclosure fixture, synthetic payment digests, fresh independent keys and resident buffers. The compact bytes are experimental transport bytes. Restored witnesses retain their full stock size. No Bitcoin Core relay, consensus-validation or FE-1 timing qualification is measured.'}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as work:
        native, lib = load_native(Path(work))
        data = measure(native, lib)
        data.update(schema=1, status='PASS', cpu=cpu, platform=platform.platform(), python=platform.python_version(),
                    compiler=subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
                    liboqs=lib.OQS_version().decode(), source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=OUTPUT.parent, delete=False) as tmp:
        staging = Path(tmp.name)
        try:
            json.dump(data, tmp, indent=2, allow_nan=False)
            tmp.write('\n')
        except BaseException:
            staging.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(staging.read_text()) == data, 'dataset readback')
        os.replace(staging, OUTPUT)
    finally:
        staging.unlink(missing_ok=True)
    print(json.dumps(data, sort_keys=True, allow_nan=False))


if __name__ == '__main__':
    main()
