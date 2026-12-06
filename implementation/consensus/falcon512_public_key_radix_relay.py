"""Measure an optional Falcon public-key relay encoding on signed payment digests.

Run from the repository root with the RunPod Python environment and a C compiler.
The frame carries a key dictionary, explicit payment-to-key indices and unmodified
padded signatures. Payment digests are supplied by the receiving application.
"""
import ctypes
import hashlib
import itertools
import json
import os
import platform
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import oqs

Q = 12289
PK = 897
SIG = 666
MAX_KEYS = 1024
SCHEME = 'Falcon-padded-512'
MODES = ('stock', 'implicit_header', 'radix')
HEADER = struct.Struct('>4sBHHI')
ENTRY = struct.Struct('>H666s')
DATASET = Path(__file__).resolve().parents[2] / 'benchmarks/falcon512_public_key_radix_relay.json'

C_SOURCE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>

/* Both ends maintain a normalized state in [LOW, 256*LOW). */
#define Q 12289u
#define LOW (Q * 256u)
#define LIMIT 65536u
#define PK 897u
#define NMAX 1024u

int encode_keys(const unsigned char *src, size_t size, unsigned char *out, size_t cap) {
    if (!size || size % PK || size > NMAX * PK || cap < 4) return -1;
    size_t cursor = cap;
    uint32_t state = LOW;
    for (size_t key = size / PK; key > 0; --key) {
        const unsigned char *pk = src + (key - 1) * PK;
        if (pk[0] != 9) return -1;
        for (int group = 127; group >= 0; --group) {
            uint64_t word = 0;
            for (int b = 0; b < 7; ++b) word = (word << 8) | pk[1 + 7 * group + b];
            for (int j = 0; j < 4; ++j) {
                uint32_t coefficient = (uint32_t)(word & 16383u);
                word >>= 14;
                if (coefficient >= Q) return -1;
                while (state >= LIMIT) {
                    if (cursor == 4) return -1;
                    out[--cursor] = (unsigned char)state;
                    state >>= 8;
                }
                state = state * Q + coefficient;
            }
        }
    }
    size_t bytes = cap - cursor;
    memmove(out + 4, out + cursor, bytes);
    for (int i = 3; i >= 0; --i) { out[i] = (unsigned char)state; state >>= 8; }
    return (int)(4 + bytes);
}

int decode_keys(const unsigned char *src, size_t size, unsigned char *out, size_t out_size) {
    if (size < 4 || !out_size || out_size % PK || out_size > NMAX * PK) return -1;
    uint32_t state = 0;
    for (int i = 0; i < 4; ++i) state = (state << 8) | src[i];
    if (state < LOW || state >= LOW * 256u) return -1;
    size_t cursor = 4;
    for (size_t start = 0; start < out_size; start += PK) {
        out[start] = 9;
        for (int group = 0; group < 128; ++group) {
            uint64_t word = 0;
            for (int j = 0; j < 4; ++j) {
                word = (word << 14) | (state % Q);
                state /= Q;
                while (state < LOW) {
                    if (cursor == size) return -1;
                    state = (state << 8) | src[cursor++];
                }
            }
            for (int b = 6; b >= 0; --b) {
                out[start + 1 + 7 * group + b] = (unsigned char)word;
                word >>= 8;
            }
        }
    }
    return (cursor == size && state == LOW) ? (int)out_size : -1;
}
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


class Codec:
    def __init__(self, folder):
        source = folder / 'radix.c'
        library = folder / 'radix.so'
        source.write_text(C_SOURCE, encoding='ascii')
        subprocess.run(['cc', '-O3', '-std=c11', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC', str(source), '-o', str(library)], check=True)
        self.lib = ctypes.CDLL(str(library))
        for name in ('encode_keys', 'decode_keys'):
            function = getattr(self.lib, name)
            function.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_void_p, ctypes.c_size_t]
            function.restype = ctypes.c_int

    @staticmethod
    def call(function, data, capacity):
        out = ctypes.create_string_buffer(capacity)
        used = function(data, len(data), out, capacity)
        require(0 <= used <= capacity, 'invalid radix stream or key')
        return out[:used]

    def encode(self, raw):
        return self.call(self.lib.encode_keys, raw, 4 + 1024 * (len(raw) // PK))

    def decode(self, stream, count):
        return self.call(self.lib.decode_keys, stream, PK * count)


def reference_encode(raw):
    # Interpret each whole key as one big-endian integer, independently of
    # the native implementation's four-coefficient groups.
    digits = []
    for offset in range(0, len(raw), PK):
        value = int.from_bytes(raw[offset + 1:offset + PK], 'big')
        digits.extend((value >> (14 * i)) & 16383 for i in reversed(range(512)))
    state = Q * 256
    tail = bytearray()
    for digit in reversed(digits):
        require(digit < Q, 'reference coefficient out of range')
        while state >= 65536:
            state, low = divmod(state, 256)
            tail.append(low)
        state = state * Q + digit
    return state.to_bytes(4, 'big') + tail[::-1]


def rejects(operation):
    try:
        operation()
    except ValueError:
        return
    raise AssertionError('negative control was accepted')


def pack_key(digits):
    value = 0
    for digit in digits:
        value = (value << 14) | digit
    return b'\x09' + value.to_bytes(PK - 1, 'big')


def codec_selftest(codec, generated):
    vectors = [pack_key([0] * 512), pack_key([Q - 1] * 512), pack_key([0, Q - 1] * 256), generated[:2 * PK], generated[2 * PK:5 * PK]]
    vectors.append(b''.join(vectors[:3]))
    for raw in vectors:
        encoded = codec.encode(raw)
        count = len(raw) // PK
        require(encoded == reference_encode(raw), 'wire format differs from reference')
        require(codec.decode(encoded, count) == raw, 'key reconstruction failed')
        rejects(lambda: codec.decode(encoded[:-1], count))
        rejects(lambda: codec.decode(encoded + b'\x00', count))
        rejects(lambda: codec.decode(b'\x00' * 4 + encoded[4:], count))
    rejects(lambda: codec.encode(pack_key([0] * 511 + [Q])))
    rejects(lambda: codec.encode(b'\x00' + generated[1:PK]))


def make_frame(mode, raw, records, codec):
    count = len(raw) // PK
    if mode == 'stock':
        section = raw
    elif mode == 'implicit_header':
        section = b''.join(raw[i + 1:i + PK] for i in range(0, len(raw), PK))
    else:
        section = codec.encode(raw)
    return HEADER.pack(b'FKR1', MODES.index(mode), count, len(records) // ENTRY.size, len(section)) + section + records


def parse_keys(frame, codec):
    require(len(frame) >= HEADER.size, 'short frame')
    magic, mode, count, payments, size = HEADER.unpack_from(frame)
    require(magic == b'FKR1' and mode < len(MODES), 'unknown frame')
    require(1 <= count <= payments <= MAX_KEYS, 'invalid counts')
    end = HEADER.size + size
    require(end + payments * ENTRY.size == len(frame), 'frame size mismatch')
    section = frame[HEADER.size:end]
    if mode == 0:
        require(size == count * PK, 'stock dictionary length')
        raw = section
    elif mode == 1:
        require(size == count * (PK - 1), 'headerless dictionary length')
        raw = b''.join(b'\x09' + section[i:i + PK - 1] for i in range(0, size, PK - 1))
    else:
        require(size <= 4 + 1024 * count, 'oversize radix dictionary')
        raw = codec.decode(section, count)
    keys = [raw[i:i + PK] for i in range(0, len(raw), PK)]
    require(all(key[0] == 9 for key in keys), 'unexpected key type')
    return keys, end, payments


def receive(frame, messages, verifier, codec):
    keys, offset, payments = parse_keys(frame, codec)
    require(payments == len(messages), 'wrong payment count')
    for message in messages:
        index, signature = ENTRY.unpack_from(frame, offset)
        offset += ENTRY.size
        require(index < len(keys), 'unknown key index')
        require(verifier.verify(message, signature, keys[index]), 'stock verification rejected payment')


def fixtures():
    keys, first, repeated = [], [], [[] for _ in range(4)]
    for index in range(MAX_KEYS):
        with oqs.Signature(SCHEME) as signer:
            key = signer.generate_keypair()
            require(len(key) == PK and key[0] == 9, 'unexpected liboqs key format')
            keys.append(key)
            for use in range(4 if index < 256 else 1):
                message = hashlib.sha256(b'Sitoshi/Falcon/key-relay/v1\x00' + struct.pack('>HH', index, use)).digest()
                sig = signer.sign(message)
                require(len(sig) == SIG, 'signature length differs from fixed frame')
                item = (message, ENTRY.pack(index, sig))
                if use == 0:
                    first.append(item)
                if index < 256:
                    repeated[use].append(item)
    require(len(set(keys)) == MAX_KEYS, 'duplicate generated keys')
    return keys, first, [item for wave in repeated for item in wave]


def timed(operation, *args):
    start = time.thread_time_ns()
    result = operation(*args)
    return result, time.thread_time_ns() - start


def panel(keys, items, verifier, codec):
    raw = b''.join(keys)
    messages = [row[0] for row in items]
    records = b''.join(row[1] for row in items)
    frames = {mode: make_frame(mode, raw, records, codec) for mode in MODES}
    for frame in frames.values():
        decoded, offset, _ = parse_keys(frame, codec)
        require(decoded == keys and frame[offset:] == records, 'frame differs from signed fixture')
        receive(frame, messages, verifier, codec)
    if len(items) == 16:
        frame = frames['radix']
        _, offset, _ = parse_keys(frame, codec)
        rejects(lambda: receive(frame[:offset] + b'\x00\x01' + frame[offset + 2:], messages, verifier, codec))
        rejects(lambda: receive(frame, [bytes(32)] + messages[1:], verifier, codec))
        rejects(lambda: receive(frame + b'\x00', messages, verifier, codec))
    samples = {mode: [] for mode in MODES}
    orders = list(itertools.permutations(MODES))
    for order in orders:
        for mode in order:
            frame, sender = timed(make_frame, mode, raw, records, codec)
            require(frame == frames[mode], 'unstable encoding')
            _, decode = timed(parse_keys, frame, codec)
            _, receiver = timed(receive, frame, messages, verifier, codec)
            samples[mode].append({'sender_ns': sender, 'decode_ns': decode, 'receiver_ns': receiver})
    result = {}
    for mode in MODES:
        frame = frames[mode]
        size = HEADER.unpack_from(frame)[-1]
        base = samples['stock']
        rows = samples[mode]
        result[mode] = {'frame_B': len(frame), 'dictionary_B': size, 'saved_vs_stock_B': len(frames['stock']) - len(frame), 'saved_vs_implicit_header_B': len(frames['implicit_header']) - len(frame), 'frame_sha256': hashlib.sha256(frame).hexdigest(), 'median_ms': {key[:-3]: statistics.median(row[key] for row in rows) / 1e6 for key in rows[0]}, 'median_paired_receiver_over_stock': statistics.median(row['receiver_ns'] / control['receiver_ns'] for row, control in zip(rows, base)), 'samples': rows}
    return {'payments': len(items), 'distinct_keys': len(keys), 'formats': result}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as temp:
        codec = Codec(Path(temp))
        keys, first, repeated = fixtures()
        codec_selftest(codec, b''.join(keys[:5]))
        with oqs.Signature(SCHEME) as verifier:
            panels = [panel(keys[:n], first[:n], verifier, codec) for n in (16, 64, 256, 1024)]
            panels.append(panel(keys[:256], repeated, verifier, codec))
    result = {'status': 'PASS', 'scheme': SCHEME, 'platform': platform.platform(), 'cpu': cpu, 'python': sys.version.split()[0], 'liboqs': oqs.oqs_version(), 'cc': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0], 'codec_sha256': hashlib.sha256(C_SOURCE.encode('ascii')).hexdigest(), 'timing_clock': 'thread_time_ns', 'round_orders': list(itertools.permutations(MODES)), 'scope': 'Experimental relay operand frames. Sender timing starts with stock keys and serialized signature records. Receiver timing includes frame parsing, key reconstruction and every stock liboqs signature check. Digests are precomputed. Bitcoin transaction envelopes, network latency and consensus weight are outside the measurement.', 'panels': panels}
    data = (json.dumps(result, indent=2, allow_nan=False) + '\n').encode()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as out:
        staging = Path(out.name)
        try:
            out.write(data)
            out.flush()
            os.fsync(out.fileno())
        except BaseException:
            staging.unlink(missing_ok=True)
            raise
    try:
        os.replace(staging, DATASET)
    finally:
        staging.unlink(missing_ok=True)
    brief = [{'payments': p['payments'], 'distinct_keys': p['distinct_keys'], 'radix_saved_vs_stock_B': p['formats']['radix']['saved_vs_stock_B'], 'radix_saved_vs_implicit_header_B': p['formats']['radix']['saved_vs_implicit_header_B'], 'radix_receiver_over_stock': p['formats']['radix']['median_paired_receiver_over_stock']} for p in panels]
    print(json.dumps({'status': 'PASS', 'dataset': 'benchmarks/' + DATASET.name, 'sha256': hashlib.sha256(data).hexdigest(), 'panels': brief}))


if __name__ == '__main__':
    main()
