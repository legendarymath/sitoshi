"""Measure a lossless SLH-DSA transport over already signed payment digests.

The caller supplies the payment count, slot digests and authenticated public keys.
Mode 0 carries signatures in slot order. Mode 1 sorts signatures by reversed
bytes, breaking ties by slot. Each record has a little-endian uint16 slot and
uint16 prefix length followed by that many leading signature bytes. The rest
comes from the preceding signature. Sorting is an encoder optimization. The
receiver requires a complete first signature and exactly one record per slot.
Reported sizes include the mode byte. They exclude transaction and key framing.
Use --write-fixture PATH and --read-fixture PATH for exact public-vector replay.
"""
import argparse
import ctypes as ct
import hashlib
import json
import multiprocessing as mp
import os
from pathlib import Path
import platform
import shutil
import statistics
import struct
import subprocess
import tempfile
import time

import oqs

SIG = 7856
PK = 32
COUNT = 1024
CONTROL = 16
MAGIC = b'SLHsuffix-v1\x00'
NATIVE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#define SIG 7856u
#define MAX_SLOTS 1024u

typedef int (*verify_fn)(const void *, const uint8_t *, size_t,
                        const uint8_t *, size_t, const uint8_t *);

/* 1 accepted, 0 invalid frame, -1 invalid signature, -2 fixture mismatch. */
int check(verify_fn verify, const void *alg, const uint8_t *wire, size_t len,
          size_t count, const uint8_t *messages, const uint8_t *keys,
          const uint8_t *originals) {
    uint8_t signature[SIG], seen[MAX_SLOTS / 8] = {0};
    size_t pos = 1;
    if (!count || count > MAX_SLOTS || !len || wire[0] > 1) return 0;
    if (!wire[0] && len != 1 + count * SIG) return 0;
    if (wire[0] && (len < 1 + SIG + 4 * count || len > 1 + count * (4 + SIG))) return 0;
    for (size_t record = 0; record < count; ++record) {
        size_t slot = record;
        const uint8_t *current;
        if (wire[0]) {
            if (len - pos < 4) return 0;
            slot = wire[pos] | ((size_t)wire[pos + 1] << 8);
            size_t prefix = wire[pos + 2] | ((size_t)wire[pos + 3] << 8);
            pos += 4;
            if (slot >= count || prefix > SIG || prefix > len - pos) return 0;
            if (record == 0 && prefix != SIG) return 0;
            uint8_t mask = (uint8_t)(1u << (slot & 7));
            if (seen[slot >> 3] & mask) return 0;
            seen[slot >> 3] |= mask;
            memcpy(signature, wire + pos, prefix);
            pos += prefix;
            current = signature;
        } else {
            current = wire + pos;
            pos += SIG;
        }
        if (originals && memcmp(originals + slot * SIG, current, SIG)) return -2;
        if (verify(alg, messages + 32 * slot, 32, current, SIG, keys + 32 * slot)) return -1;
    }
    return pos == len;
}
'''


def algorithm_name():
    names = oqs.get_enabled_sig_mechanisms()
    for name in names:
        compact = ''.join(c for c in name.lower() if c.isalnum())
        if compact in {'slhdsasha2128s', 'slhdsapuresha2128s', 'slhdsasha2128spure'}:
            return name
    raise RuntimeError('Pure SLH-DSA-SHA2-128s is unavailable')


def message(group, slot):
    return hashlib.sha256(b'Sitoshi/SLH-suffix/v1/' + group + struct.pack('<I', slot)).digest()


def sign_part(args):
    name, secret, start, stop = args
    if secret is None:
        with oqs.Signature(name) as signer:
            pk = signer.generate_keypair()
            return pk, signer.sign(message(b'independent', start))
    with oqs.Signature(name, secret_key=secret) as signer:
        return [signer.sign(message(b'shared', i)) for i in range(start, stop)]


def make_fixture(name):
    with oqs.Signature(name) as signer:
        shared_pk = signer.generate_keypair()
        secret = signer.export_secret_key()
    jobs = [(name, secret, i, i + 16) for i in range(0, COUNT, 16)]
    controls = [(name, None, i, i + 1) for i in range(CONTROL)]
    workers = min(16, len(os.sched_getaffinity(0)))
    with mp.get_context('fork').Pool(workers) as pool:
        shared = [sig for part in pool.map(sign_part, jobs, chunksize=1) for sig in part]
        independent = pool.map(sign_part, controls, chunksize=1)
    keys = [shared_pk] + [pk for pk, _ in independent]
    signatures = shared + [sig for _, sig in independent]
    if len(set(keys)) != len(keys) or any(len(pk) != PK for pk in keys):
        raise ValueError('unexpected key width or repeated control key')
    if any(len(sig) != SIG for sig in signatures):
        raise ValueError('unexpected signature width')
    return MAGIC + b''.join(keys) + b''.join(signatures)


def unpack_fixture(blob):
    key_end = len(MAGIC) + (1 + CONTROL) * PK
    if not blob.startswith(MAGIC) or len(blob) != key_end + (COUNT + CONTROL) * SIG:
        raise ValueError('invalid public fixture')
    keys = [blob[i:i + PK] for i in range(len(MAGIC), key_end, PK)]
    if len(set(keys)) != len(keys):
        raise ValueError('control public keys must be distinct')
    sigs = [blob[i:i + SIG] for i in range(key_end, len(blob), SIG)]
    return keys[0], sigs[:COUNT], keys[1:], sigs[COUNT:]


def suffix_frame(signatures):
    order = sorted(range(len(signatures)), key=lambda slot: signatures[slot][::-1])
    wire = bytearray(b'\x01')
    previous = None
    for slot in order:
        current = signatures[slot]
        prefix = SIG
        while previous is not None and prefix and current[prefix - 1] == previous[prefix - 1]:
            prefix -= 1
        wire.extend(struct.pack('<HH', slot, prefix))
        wire.extend(current[:prefix])
        previous = current
    return bytes(wire)


def load_backends(work):
    cc = shutil.which('cc') or shutil.which('gcc')
    if not cc:
        raise RuntimeError('C99 compiler unavailable')
    src, so = work / 'decoder.c', work / 'decoder.so'
    src.write_text(NATIVE, encoding='ascii')
    subprocess.run([cc, '-std=c99', '-Wall', '-Wextra', '-Werror', '-O3', '-shared', '-fPIC', str(src), '-o', str(so)], check=True)
    decoder = ct.CDLL(str(so))
    decoder.check.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_char_p, ct.c_size_t, ct.c_size_t, ct.c_char_p, ct.c_char_p, ct.c_char_p]
    decoder.check.restype = ct.c_int
    # Bind the very same library mapped by the Python signer, including dev builds.
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and Path(fields[5]).name.split('.so')[0] == 'liboqs':
            paths.add(fields[5])
    if len(paths) != 1:
        raise RuntimeError(f'expected one mapped liboqs shared library, found {sorted(paths)}')
    path = paths.pop()
    lib = ct.CDLL(path)
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = ct.c_char_p
    build = {'compiler': subprocess.check_output([cc, '--version'], text=True).splitlines()[0], 'liboqs': lib.OQS_version().decode(), 'library_path': path}
    return decoder, lib, build


def require(actual, expected, label):
    if actual != expected:
        raise ValueError(f'{label}: expected {expected}, got {actual}')


def benchmark(decoder, lib, alg, keys, signatures, group):
    count = len(signatures)
    raw = b''.join(signatures)
    keys = b''.join(keys)
    messages = b''.join(message(group, i) for i in range(count))
    frames = {'literal': b'\x00' + raw, 'suffix': suffix_frame(signatures)}
    stock = ct.cast(lib.OQS_SIG_verify, ct.c_void_p)

    def check(wire, expected=None, msg=messages):
        return decoder.check(stock, alg, wire, len(wire), count, msg, keys, expected)

    for label, wire in frames.items():
        require(check(wire, raw), 1, label + ' per-slot reconstruction and stock verification')
    if count == CONTROL:
        wrong = bytes([messages[0] ^ 1]) + messages[1:]
        for label, wire in frames.items():
            require(check(wire, msg=wrong), -1, label + ' changed payment')
            require(check(wire[:-1]), 0, label + ' truncated frame')
            require(check(wire + b'\x00'), 0, label + ' trailing byte')
        first = frames['suffix']
        second_header = 1 + 4 + SIG
        require(check(first[:second_header] + first[1:3] + first[second_header + 2:]), 0, 'duplicate slot')
        require(check(first[:1] + struct.pack('<H', count) + first[3:]), 0, 'out-of-range slot')
        require(check(first[:3] + struct.pack('<H', SIG - 1) + first[5:]), 0, 'short initial prefix')
        require(check(first[:3] + struct.pack('<H', SIG + 1) + first[5:]), 0, 'oversized prefix')

    times = {label: [] for label in frames}
    for turn in range(6):
        order = ('literal', 'suffix') if turn % 2 == 0 else ('suffix', 'literal')
        for label in order:
            wire = frames[label]
            start = time.thread_time_ns()
            result = check(wire)
            elapsed = time.thread_time_ns() - start
            require(result, 1, label + ' timed pass')
            times[label].append(elapsed)
    ratios = [s / l for s, l in zip(times['suffix'], times['literal'])]
    selected = min(frames, key=lambda label: len(frames[label]))
    return {'payments': count, 'key_group': group.decode(), 'ordinary_unframed_bytes': len(raw),
            'frame_bytes': {label: len(wire) for label, wire in frames.items()}, 'selected': selected,
            'selected_saving_vs_framed_literal_bytes': len(frames['literal']) - len(frames[selected]),
            'selected_saving_vs_unframed_bytes': len(raw) - len(frames[selected]),
            'selected_frame_sha256': hashlib.sha256(frames[selected]).hexdigest(),
            'thread_cpu_ns': times, 'median_ms': {label: statistics.median(ts) / 1e6 for label, ts in times.items()},
            'paired_suffix_over_literal_median': statistics.median(ratios)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--write-fixture', type=Path)
    group.add_argument('--read-fixture', type=Path)
    args = parser.parse_args()
    name = algorithm_name()
    with tempfile.TemporaryDirectory(prefix='slh-c99-') as temp:
        decoder, lib, build = load_backends(Path(temp))
        blob = args.read_fixture.read_bytes() if args.read_fixture else make_fixture(name)
        pk, shared, independent_keys, independent_sigs = unpack_fixture(blob)
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
        alg = lib.OQS_SIG_new(name.encode())
        if not alg:
            raise RuntimeError('stock verifier initialization failed')
        try:
            rows = [benchmark(decoder, lib, alg, [pk] * n, shared[:n], b'shared') for n in (16, 64, 256, COUNT)]
            rows.append(benchmark(decoder, lib, alg, independent_keys, independent_sigs, b'independent'))
        finally:
            lib.OQS_SIG_free(alg)
        if args.write_fixture:
            with args.write_fixture.open('xb') as output:
                output.write(blob)
        print(json.dumps({'status': 'PASS', 'algorithm': name, 'cpu': cpu, 'architecture': platform.machine(),
                          'build': build, 'public_fixture_sha256': hashlib.sha256(blob).hexdigest(), 'rows': rows,
                          'scope': 'Off-chain signature transport. Timings include decoding and stock verification after key and message lookup. Sender sorting is outside the timer.'}, sort_keys=True))


if __name__ == '__main__':
    main()
