"""Measure Falcon first-disclosure witness bytes and native decode-plus-verify CPU time.

Run from the repository root with the pod's liboqs Python environment. The two
experimental tags are local to this fixture. A Bitcoin rule would need to select
and specify a format. The enrolled key throughout is the standard Falcon key.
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


Q = 12289
N = 512
LOWER = Q * 1024
KEY_BYTES = 897
SIG_BYTES = 666
COUNT = 128
MECHANISM = 'Falcon-padded-512'
NAMES = ('standard', 'radix_triples', 'radix_stream32')
DEST = Path('benchmarks/falcon_first_disclosure_radix.json')


NATIVE = r'''
#include <stddef.h>
#include <stdint.h>
#include <string.h>

enum { Q = 12289, N = 512, LOWER = Q * 1024, KEY_BYTES = 897, SIG_BYTES = 666 };

static int triples(const uint8_t *p, size_t size, uint16_t digits[N]) {
    if (size != 876 || p[0] != 0xf1) return 0;
    uint64_t bits = 0;
    unsigned available = 0;
    size_t pos = 1;
    for (unsigned i = 0; i < N; i += 3) {
        unsigned count = N - i < 3 ? N - i : 3;
        unsigned width = count == 3 ? 41 : 28;
        while (available < width) {
            if (pos == size) return 0;
            bits |= (uint64_t)p[pos++] << available;
            available += 8;
        }
        uint64_t value = bits & ((UINT64_C(1) << width) - 1);
        bits >>= width;
        available -= width;
        for (unsigned j = 0; j < count; ++j) {
            digits[i + j] = (uint16_t)(value % Q);
            value /= Q;
        }
        if (value != 0) return 0;
    }
    return pos == size && bits == 0;
}

static int stream32(const uint8_t *p, size_t size, uint16_t digits[N]) {
    if (size < 5 || p[0] != 0xf2) return 0;
    uint32_t state = (uint32_t)p[1] | ((uint32_t)p[2] << 8) |
                     ((uint32_t)p[3] << 16) | ((uint32_t)p[4] << 24);
    if (state < LOWER || state >= 256u * LOWER) return 0;
    size_t pos = 5;
    for (unsigned i = 0; i < N; ++i) {
        digits[i] = (uint16_t)(state % Q);
        state /= Q;
        while (state < LOWER) {
            if (pos == size) return 0;
            state = (state << 8) | p[pos++];
        }
    }
    return pos == size && state == LOWER;
}

int decode(unsigned profile, const uint8_t *p, size_t size, uint8_t out[KEY_BYTES]) {
    uint16_t digits[N];
    if (profile == 1) {
        if (!triples(p, size, digits)) return 0;
    } else if (profile == 2) {
        if (!stream32(p, size, digits)) return 0;
    } else return 0;
    out[0] = 9;
    uint32_t bits = 0;
    unsigned available = 0;
    size_t pos = 1;
    for (unsigned i = 0; i < N; ++i) {
        bits = (bits << 14) | digits[i];
        available += 14;
        while (available >= 8) {
            available -= 8;
            out[pos++] = (uint8_t)(bits >> available);
        }
    }
    return pos == KEY_BYTES && available == 0;
}

typedef struct OQS_SIG OQS_SIG;
/* OQS_STATUS uses the platform C enum ABI. */
typedef int (*verify_fn)(const OQS_SIG *, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *);

int verify_batch(const OQS_SIG *ctx, verify_fn verify, unsigned profile,
                 const uint8_t *frames, const uint16_t *sizes, size_t stride,
                 const uint8_t *messages, const uint8_t *signatures, size_t count) {
    uint8_t restored[KEY_BYTES];
    for (size_t i = 0; i < count; ++i) {
        const uint8_t *key = frames + i * stride;
        if (sizes[i] > stride) return 0;
        if (profile != 0) {
            if (!decode(profile, key, sizes[i], restored)) return 0;
            key = restored;
        } else if (sizes[i] != KEY_BYTES || key[0] != 9) return 0;
        if (verify(ctx, messages + 32*i, 32, signatures + SIG_BYTES*i,
                   SIG_BYTES, key) != 0) return 0;
    }
    return 1;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def unpack_key(key):
    require(len(key) == KEY_BYTES and key[0] == 9, 'unexpected public key framing')
    value = int.from_bytes(key[1:], 'big')
    digits = [(value >> (14 * i)) & 16383 for i in reversed(range(N))]
    require(max(digits) < Q, 'noncanonical public coefficient')
    return digits


def pack_key(digits):
    value = 0
    for digit in digits:
        value = (value << 14) | digit
    return b'\x09' + value.to_bytes(896, 'big')


def encode_triples(digits):
    bits = 0
    used = 0
    for start in range(0, N, 3):
        group = digits[start:start + 3]
        value = sum(digit * Q**j for j, digit in enumerate(group))
        bits |= value << used
        used += (Q**len(group) - 1).bit_length()
    return b'\xf1' + bits.to_bytes((used + 7) // 8, 'little')


def encode_stream(digits):
    state = LOWER
    emitted = bytearray()
    for digit in reversed(digits):
        while state >= 256 * (LOWER // Q):
            emitted.append(state & 255)
            state >>= 8
        state = state * Q + digit
        require(LOWER <= state < 256 * LOWER < 2**32, 'encoder normalization')
    return b'\xf2' + state.to_bytes(4, 'little') + emitted[::-1]


def build_native(folder):
    source = Path(folder) / 'disclosure.c'
    so = Path(folder) / 'disclosure.so'
    source.write_text(NATIVE, encoding='utf-8')
    subprocess.run(['cc', '-std=c11', '-O3', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC', str(source), '-o', str(so)], check=True)
    native = ct.CDLL(str(so))
    native.decode.argtypes = [ct.c_uint, ct.c_char_p, ct.c_size_t, ct.c_void_p]
    native.decode.restype = ct.c_int
    native.verify_batch.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_uint, ct.c_char_p, ct.POINTER(ct.c_uint16), ct.c_size_t, ct.c_char_p, ct.c_char_p, ct.c_size_t]
    native.verify_batch.restype = ct.c_int
    return native


def loaded_oqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        parts = line.split(maxsplit=5)
        if len(parts) == 6 and Path(parts[5]).name.startswith('liboqs.so'):
            paths.add(Path(parts[5]).resolve())
    require(len(paths) == 1, 'expected one mapped liboqs shared object')
    lib = ct.CDLL(str(paths.pop()))
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.restype = ct.c_char_p
    return lib


def restored(native, profile, frame):
    out = ct.create_string_buffer(KEY_BYTES)
    if native.decode(profile, frame, len(frame), out):
        return out.raw
    return None


def codec_controls(native):
    rng = random.Random(31027)
    fixtures = [[0] * N, [Q - 1] * N, [0, Q - 1] * (N // 2)]
    fixtures.extend([[rng.randrange(Q) for _ in range(N)] for _ in range(32)])
    for digits in fixtures:
        key = pack_key(digits)
        for profile, encode in ((1, encode_triples), (2, encode_stream)):
            frame = encode(digits)
            require(restored(native, profile, frame) == key, 'boundary round trip')
            require(restored(native, profile, frame + b'\x00') is None, 'trailing bytes')
            require(restored(native, profile, frame[:-1]) is None, 'truncation')
            require(restored(native, profile, bytes([0]) + frame[1:]) is None, 'wrong tag')
    base = encode_triples(fixtures[0])
    invalid_group = b'\xf1' + (Q**3).to_bytes(6, 'little') + base[7:]
    require(restored(native, 1, invalid_group) is None, 'out-of-range triple')
    require(restored(native, 1, base[:-1] + b'\x80') is None, 'nonzero padding')
    frame = encode_stream(fixtures[0])
    for bad in (LOWER - 1, 256 * LOWER):
        require(restored(native, 2, b'\xf2' + bad.to_bytes(4, 'little') + frame[5:]) is None, 'unnormalized initial state')
    # A normalized encoding ending at the wrong sentinel must also be rejected.
    terminal = LOWER + 1
    spill = bytearray()
    for digit in reversed(fixtures[0]):
        while terminal >= 256 * (LOWER // Q):
            spill.append(terminal & 255)
            terminal >>= 8
        terminal = terminal * Q + digit
    require(restored(native, 2, b'\xf2' + terminal.to_bytes(4, 'little') + spill[::-1]) is None, 'incorrect terminal state')
    return len(fixtures)


def make_corpus(native):
    frames = [[], [], []]
    keys = set()
    messages = []
    signatures = []
    with oqs.Signature(MECHANISM) as signer:
        for i in range(COUNT):
            message = hashlib.sha256(b'Sitoshi first disclosure v1' + i.to_bytes(4, 'big')).digest()
            key = signer.generate_keypair()
            signature = signer.sign(message)
            require(len(signature) == SIG_BYTES and signer.verify(message, signature, key), 'liboqs positive control')
            require(key not in keys, 'duplicate first disclosure')
            keys.add(key)
            digits = unpack_key(key)
            changed = digits.copy()
            changed[0] = (changed[0] + 1) % Q
            for profile, encode in ((1, encode_triples), (2, encode_stream)):
                frame = encode(digits)
                require(restored(native, profile, frame) == key, 'signed public key mismatch')
                other = restored(native, profile, encode(changed))
                require(other == pack_key(changed) and not signer.verify(message, signature, other), 'changed public key control')
                frames[profile].append(frame)
            frames[0].append(key)
            messages.append(message)
            signatures.append(signature)
    return frames, b''.join(messages), b''.join(signatures)


def measure(native, lib, frames, messages, signatures):
    stride = max(len(frame) for group in frames for frame in group)
    blobs = [b''.join(frame.ljust(stride, b'\x00') for frame in group) for group in frames]
    lengths = [(ct.c_uint16 * COUNT)(*(len(frame) for frame in group)) for group in frames]
    ctx = lib.OQS_SIG_new(MECHANISM.encode())
    require(ctx, 'native Falcon context')
    verifier = ct.cast(lib.OQS_SIG_verify, ct.c_void_p)
    def run(profile, msgs):
        return native.verify_batch(ctx, verifier, profile, blobs[profile], lengths[profile], stride, msgs, signatures, COUNT)
    try:
        altered = bytes([messages[0] ^ 1]) + messages[1:]
        for profile in range(3):
            require(run(profile, messages) == 1, 'warm verification')
            require(run(profile, altered) == 0, 'native changed-message control')
        orders = list(itertools.permutations(range(3))) * 2
        random.Random(31028).shuffle(orders)
        samples = []
        for order in orders:
            row = {}
            for profile in order:
                start = time.thread_time_ns()
                ok = run(profile, messages)
                elapsed = time.thread_time_ns() - start
                require(ok == 1 and elapsed > 0, 'timed verification')
                row[NAMES[profile]] = elapsed
            samples.append({'order': [NAMES[i] for i in order], 'batch_cpu_ns': row})
        return samples
    finally:
        lib.OQS_SIG_free(ctx)


def witness_item(frame):
    require(253 <= len(frame) <= 65535, 'CompactSize width changed')
    return b'\xfd' + len(frame).to_bytes(2, 'little') + frame


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as folder:
        native = build_native(folder)
        controls = codec_controls(native)
        frames, messages, signatures = make_corpus(native)
        lib = loaded_oqs()
        samples = measure(native, lib, frames, messages, signatures)
    baseline_bytes = sum(len(witness_item(frame)) for frame in frames[0])
    profiles = {}
    for name, group in zip(NAMES, frames):
        widths = [len(witness_item(frame)) for frame in group]
        cpu_ns = [row['batch_cpu_ns'][name] / COUNT for row in samples]
        deltas = [(row['batch_cpu_ns'][name] - row['batch_cpu_ns']['standard']) / COUNT for row in samples]
        profiles[name] = {'witness_item_bytes_histogram': {str(n): widths.count(n) for n in sorted(set(widths))}, 'total_key_item_bytes': sum(widths), 'total_key_item_wu_saved': baseline_bytes - sum(widths), 'median_cpu_ns_per_payment': statistics.median(cpu_ns), 'median_paired_extra_cpu_ns_per_payment': statistics.median(deltas)}
    dataset = {'status': 'PASS', 'mechanism': MECHANISM, 'liboqs': lib.OQS_version().decode(), 'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0], 'machine': platform.machine(), 'logical_cpu': cpu, 'distinct_keys': COUNT, 'signature_bytes': SIG_BYTES, 'codec_control_vectors': controls, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'public_corpus_sha256': hashlib.sha256(b''.join(frames[0]) + messages + signatures).hexdigest(), 'first_public_vector': {name: group[0].hex() for name, group in zip(NAMES, frames)}, 'profiles': profiles, 'samples': samples, 'scope': 'First disclosure per independent key. Each measured witness item includes its CompactSize prefix and format tag. Timing covers native reconstruction and standard liboqs verification over a 32-byte fixture message, with one FFI call per batch. Bitcoin parsing, key-commitment hashing, charged-weight rules and firmware timing are outside this measurement.'}
    payload = (json.dumps(dataset, indent=2, sort_keys=True) + '\n').encode()
    DEST.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DEST.parent, delete=False) as out:
        tmp = Path(out.name)
    try:
        tmp.write_bytes(payload)
        os.replace(tmp, DEST)
    finally:
        tmp.unlink(missing_ok=True)
    require(DEST.read_bytes() == payload, 'dataset readback')
    print(json.dumps({'status': 'PASS', 'dataset': str(DEST), 'dataset_sha256': hashlib.sha256(payload).hexdigest(), 'profiles': profiles}, sort_keys=True))


if __name__ == '__main__':
    main()
