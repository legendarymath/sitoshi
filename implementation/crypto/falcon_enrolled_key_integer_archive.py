"""Experimental inner payload for an authenticated, encrypted Falcon wallet backup.

The input is an enrolled Falcon-padded-512 secret key. Never log the input,
output, or payment signatures. This host prototype uses secret-dependent table
lookups and Python-managed memory. It is not a hardened hardware-wallet codec.
"""

import ctypes
import json
import os
import platform
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs


ALG = 'Falcon-padded-512'
N = 512
NATIVE_TAG = 0x59
ARCHIVE_TAG = 0xC1
NATIVE_BYTES = 1281
NORM_LIMIT = 16822
MAX_CODE_BITS = 16
INTERCEPT = 1920
SLOPE = 11
SCALE = 256
# Summing the length inequality before rounding down bounds all 512 pairs.
MAX_USED_BITS = (N * INTERCEPT + SLOPE * NORM_LIMIT) // SCALE
FIELD_BYTES = (MAX_USED_BITS + 7) // 8
FIELD_BITS = 8 * FIELD_BYTES
ARCHIVE_BYTES = 1 + FIELD_BYTES + N


def make_codebook():
    symbols = []
    for x in range(-31, 32):
        for y in range(-31, 32):
            energy = x*x + y*y
            width = min(MAX_CODE_BITS, (INTERCEPT + SLOPE * energy) // SCALE)
            symbols.append((width, x, y))
    symbols.sort()
    kraft_units = sum(1 << (MAX_CODE_BITS - width) for width, _, _ in symbols)
    assert kraft_units <= 1 << MAX_CODE_BITS
    enc = {}
    dec = [{} for _ in range(MAX_CODE_BITS + 1)]
    word = previous_width = 0
    for width, x, y in symbols:
        word <<= width - previous_width
        assert word < 1 << width
        assert SCALE * width <= INTERCEPT + SLOPE * (x*x + y*y)
        for prefix_width in range(1, width):
            assert word >> (width - prefix_width) not in dec[prefix_width]
        enc[x, y] = (width, word)
        dec[width][word] = (x, y)
        previous_width = width
        word += 1
    assert len(enc) == sum(map(len, dec)) == 3969
    return enc, dec, kraft_units


ENC, DEC, KRAFT = make_codebook()


def native_coefficients(raw):
    if len(raw) != NATIVE_BYTES or raw[0] != NATIVE_TAG or 128 in raw[-N:]:
        raise ValueError('invalid Falcon-512 secret-key encoding')
    field = int.from_bytes(raw[1:-N], 'big')
    out = []
    for shift in range(6 * (2*N - 1), -1, -6):
        c = (field >> shift) & 63
        if c == 32:
            raise ValueError('reserved six-bit coefficient')
        out.append(c if c < 32 else c - 64)
    return out


def native_record(coeffs, big_f):
    field = 0
    for c in coeffs:
        field = (field << 6) | (c & 63)
    return bytes([NATIVE_TAG]) + field.to_bytes(768, 'big') + big_f


def archive(raw):
    coeffs = native_coefficients(raw)
    if sum(c*c for c in coeffs) > NORM_LIMIT:
        return raw
    field = used = 0
    for x, y in zip(coeffs[::2], coeffs[1::2]):
        width, word = ENC[x, y]
        field = (field << width) | word
        used += width
    assert used <= MAX_USED_BITS
    padded = (field << (FIELD_BITS - used)).to_bytes(FIELD_BYTES, 'big')
    return bytes([ARCHIVE_TAG]) + padded + raw[-N:]


def restore(record):
    if record[:1] == bytes([NATIVE_TAG]):
        native_coefficients(record)
        return record
    if len(record) != ARCHIVE_BYTES or record[0] != ARCHIVE_TAG or 128 in record[-N:]:
        raise ValueError('invalid compact archive')
    field = int.from_bytes(record[1:-N], 'big')
    left = FIELD_BITS
    coeffs = []
    energy = 0
    for _ in range(N):
        word = 0
        for width in range(1, MAX_CODE_BITS + 1):
            if left == 0:
                raise ValueError('short coefficient stream')
            left -= 1
            word = (word << 1) | ((field >> left) & 1)
            pair = DEC[width].get(word)
            if pair is not None:
                break
        else:
            raise ValueError('unassigned prefix')
        x, y = pair
        energy += x*x + y*y
        if energy > NORM_LIMIT:
            raise ValueError('compact archive exceeds norm limit')
        coeffs.extend(pair)
    if field & ((1 << left) - 1):
        raise ValueError('nonzero archive padding')
    return native_record(coeffs, record[-N:])


def require_rejection(record):
    try:
        restore(record)
    except ValueError:
        return
    raise AssertionError('malformed archive accepted')


def format_checks():
    assert (MAX_USED_BITS, FIELD_BYTES, ARCHIVE_BYTES) == (4562, 571, 1084)
    assert NATIVE_BYTES - ARCHIVE_BYTES == 197
    # Exercise both sides of the inclusive norm threshold exactly. These are
    # encoding fixtures, not signing keys. 17^2 + 12^2 + 2^2 + 1^2 = 438.
    # Start with 1020 fours (energy 16320), then add 22^2 + 4^2 + 1^2 + 1^2.
    boundary = [4]*1020 + [22, 4, 1, 1]
    assert sum(x*x for x in boundary) == NORM_LIMIT
    raw = native_record(boundary, bytes(N))
    packed = archive(raw)
    assert len(packed) == ARCHIVE_BYTES and restore(packed) == raw
    outside = [4]*1020 + [22, 3, 3, 1]
    assert sum(x*x for x in outside) == NORM_LIMIT + 1
    fallback = native_record(outside, bytes(N))
    assert archive(fallback) == restore(fallback) == fallback
    require_rejection(packed[:-1])
    require_rejection(packed + b'\x00')
    require_rejection(bytes([0]) + packed[1:])
    require_rejection(packed[:-1] + b'\x80')
    changed = bytearray(packed)
    changed[FIELD_BYTES] |= 1
    require_rejection(bytes(changed))
    require_rejection(bytes([NATIVE_TAG, 0x80]) + bytes(NATIVE_BYTES - 2))


FENV_SOURCE = '''
#include <fenv.h>
int current_round(void) { return fegetround(); }
int set_round(int mode) { return fesetround(mode); }
int mode_value(int i) {
    const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
    return modes[i];
}
'''


def load_fenv(directory):
    source = directory / 'rounding.c'
    library = directory / 'rounding.so'
    source.write_text(FENV_SOURCE, encoding='ascii')
    subprocess.run(['cc', '-std=c11', '-shared', '-fPIC', str(source), '-o', str(library), '-lm'], check=True)
    env = ctypes.CDLL(str(library))
    for name, args in [('current_round', []), ('set_round', [ctypes.c_int]), ('mode_value', [ctypes.c_int])]:
        fn = getattr(env, name)
        fn.argtypes = args
        fn.restype = ctypes.c_int
    return env


def measure(env):
    modes = [env.mode_value(i) for i in range(4)]
    assert len(set(modes)) == 4
    original = env.current_round()
    assert original != -1
    names = ['nearest', 'downward', 'upward', 'toward_zero']
    decode_times = {name: [] for name in names}
    encode_times = []
    passed = changed_rejected = wrong_key_rejected = 0
    previous_pk = None
    try:
        assert env.set_round(modes[0]) == 0
        for key_index in range(16):
            with oqs.Signature(ALG) as enrollment:
                pk = enrollment.generate_keypair()
                secret = enrollment.export_secret_key()
            start = time.thread_time_ns()
            packed = archive(secret)
            encode_times.append(time.thread_time_ns() - start)
            assert len(packed) == ARCHIVE_BYTES and len(pk) == 897
            for mode_index, (name, mode) in enumerate(zip(names, modes)):
                assert env.set_round(mode) == 0 and env.current_round() == mode
                start = time.thread_time_ns()
                recovered = restore(packed)
                decode_times[name].append(time.thread_time_ns() - start)
                assert recovered == secret and env.current_round() == mode
                # Scope the four-mode experiment to decoding. Falcon signing
                # and verification always start in round-to-nearest.
                assert env.set_round(modes[0]) == 0
                payment = b'Sitoshi/disposable-enrolled-key/payment/' + bytes([key_index, mode_index])
                with oqs.Signature(ALG, secret_key=recovered) as signer:
                    signature = signer.sign(payment)
                with oqs.Signature(ALG) as verifier:
                    assert len(signature) == 666 and verifier.verify(payment, signature, pk)
                    passed += 1
                    assert not verifier.verify(payment + b'!', signature, pk)
                    changed_rejected += 1
                    if previous_pk is not None:
                        assert not verifier.verify(payment, signature, previous_pk)
                        wrong_key_rejected += 1
            previous_pk = pk
    finally:
        if env.set_round(original) != 0 or env.current_round() != original:
            raise RuntimeError('failed to restore original CPU rounding mode')
    assert (passed, changed_rejected, wrong_key_rejected) == (64, 64, 60)
    return {'keys': 16, 'exact_restores': passed, 'payment_signatures_verified': passed,
            'changed_payments_rejected': changed_rejected, 'wrong_enrollments_rejected': wrong_key_rejected,
            'encode_thread_ns': encode_times, 'decode_thread_ns_by_mode': decode_times,
            'median_decode_thread_ns_by_mode': {k: statistics.median(v) for k, v in decode_times.items()}}


def main():
    if not __debug__:
        raise RuntimeError('run with Python assertions enabled')
    format_checks()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory(prefix='falcon-archive-') as temporary:
        results = measure(load_fenv(Path(temporary)))
    print(json.dumps({'status': 'PASS', 'algorithm': ALG, 'liboqs': oqs.oqs_version(),
                      'machine': platform.machine(), 'cpu_affinity': cpu, 'native_bytes': NATIVE_BYTES,
                      'compact_bytes': ARCHIVE_BYTES, 'saved_payload_bytes': NATIVE_BYTES - ARCHIVE_BYTES,
                      'pair_symbols': len(ENC), 'kraft_units_over_65536': KRAFT,
                      'max_coefficient_stream_bits_bound': MAX_USED_BITS, **results,
                      'scope': 'Per-key secret backup payload. Outer authentication, encryption and wallet metadata are excluded from both sizes. An above-bound key retains its raw encoding. Timings cover host Python; physical leakage, device RAM, seed-only recovery and FN-DSA conformance are open.'}))


if __name__ == '__main__':
    main()
