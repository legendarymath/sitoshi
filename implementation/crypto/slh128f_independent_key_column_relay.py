"""Measure lossless relay of stock SLH-DSA-SHA2-128f signatures.

Keys and ordered payment digests are external to all four matched frames. Each
frame carries a four-byte codec identifier and a two-byte payment count. The
field dictionary resets every column and every frame. It authenticates nothing.
"""
import hashlib
import json
import os
import platform
import statistics
import struct
import time
import zlib

import oqs


HEADER = struct.Struct('>4sH')
MAX_COUNT = 1024
N = 16
FORS_END = N + 33 * (6 + 1) * N
# Each fast hypertree layer has a WOTS signature and three sibling nodes.
WIDTHS = (FORS_END,) + (35 * N, N, N, N) * 22
SIG_BYTES = sum(WIDTHS)


def split_columns(rows):
    if not 1 <= len(rows) <= MAX_COUNT or any(len(row) != SIG_BYTES for row in rows):
        raise ValueError('invalid panel dimensions')
    start = 0
    for width in WIDTHS:
        yield [row[start:start + width] for row in rows]
        start += width


def encode_field(values):
    count = len(values)
    rank_bytes = 1 if count <= 256 else 2
    bitmap = bytearray((count + 7) // 8)
    ranks = {}
    tokens = bytearray()
    for pos, value in enumerate(values):
        if value in ranks:
            bitmap[pos // 8] |= 1 << (pos % 8)
            tokens.extend(ranks[value].to_bytes(rank_bytes, 'big'))
        else:
            ranks[value] = len(ranks)
            tokens.extend(value)
    if len(bitmap) + len(tokens) < count * len(values[0]):
        return b'\x01' + bitmap + tokens
    return b'\x00' + b''.join(values)


def make_frames(rows):
    count = len(rows)
    raw = b''.join(rows)
    transposed = bytearray()
    packed = bytearray()
    for index, values in enumerate(split_columns(rows)):
        column = b''.join(values)
        transposed.extend(column)
        if index == 0:
            packed.extend(column)
        else:
            packed.extend(encode_field(values))
    frames = {
        'raw': HEADER.pack(b'RAW1', count) + raw,
        'zlib_rows': HEADER.pack(b'ZRW1', count) + zlib.compress(raw, 6),
        'zlib_columns': HEADER.pack(b'ZCL1', count) + zlib.compress(transposed, 6),
        'field_dictionary': HEADER.pack(b'DIC1', count) + packed,
    }
    return frames


class Reader:
    def __init__(self, data):
        self.data = memoryview(data)
        self.pos = 0

    def take(self, size):
        end = self.pos + size
        if end > len(self.data):
            raise ValueError('short frame')
        part = self.data[self.pos:end]
        self.pos = end
        return part

    def finish(self):
        if self.pos != len(self.data):
            raise ValueError('trailing data')


def read_dictionary_field(reader, rows, width):
    count = len(rows)
    mode = reader.take(1)[0]
    if mode == 0:
        for row in rows:
            row.extend(reader.take(width))
        return
    if mode != 1:
        raise ValueError('unknown field mode')
    flags = reader.take((count + 7) // 8)
    if count % 8 and flags[-1] >> (count % 8):
        raise ValueError('nonzero bitmap padding')
    literals = []
    rank_bytes = 1 if count <= 256 else 2
    for pos, row in enumerate(rows):
        if flags[pos // 8] & (1 << (pos % 8)):
            rank = int.from_bytes(reader.take(rank_bytes), 'big')
            if rank >= len(literals):
                raise ValueError('unknown literal')
            value = literals[rank]
        else:
            value = reader.take(width)
            literals.append(value)
        row.extend(value)


def inflate_exact(data, size):
    decoder = zlib.decompressobj()
    output = decoder.decompress(data, size + 1)
    if len(output) != size or not decoder.eof or decoder.unused_data or decoder.unconsumed_tail:
        raise ValueError('invalid compressed payload')
    return output


def decode(frame, expected_count):
    reader = Reader(frame)
    magic, count = HEADER.unpack(reader.take(HEADER.size))
    if count != expected_count or not 1 <= count <= MAX_COUNT:
        raise ValueError('payment count')
    if magic in (b'ZRW1', b'ZCL1'):
        reader = Reader(inflate_exact(reader.take(len(frame) - HEADER.size), count * SIG_BYTES))
    if magic in (b'RAW1', b'ZRW1'):
        result = [bytes(reader.take(SIG_BYTES)) for _ in range(count)]
    elif magic in (b'ZCL1', b'DIC1'):
        rows = [bytearray() for _ in range(count)]
        for index, width in enumerate(WIDTHS):
            if magic == b'DIC1' and index:
                read_dictionary_field(reader, rows, width)
            else:
                for row in rows:
                    row.extend(reader.take(width))
        result = [bytes(row) for row in rows]
    else:
        raise ValueError('unknown codec')
    reader.finish()
    return result


def self_test():
    # Exercise the two-byte rank immediately beyond the one-byte panel size.
    values = [i.to_bytes(16, 'big') for i in range(257)] * 2
    encoded = encode_field(values)
    assert encoded[0] == 1
    reader = Reader(encoded)
    rows = [bytearray() for _ in values]
    read_dictionary_field(reader, rows, 16)
    reader.finish()
    assert rows == values
    for bad in (b'\x01\x01\x00', b'\x01\x80', b'\x02'):
        try:
            read_dictionary_field(Reader(bad), [bytearray()], 16)
        except ValueError:
            continue
        raise AssertionError('invalid field accepted')


def verify_panel(verifier, frame, messages, keys):
    signatures = decode(frame, len(messages))
    for message, signature, key in zip(messages, signatures, keys, strict=True):
        if not verifier.verify(message, signature, key):
            raise AssertionError('stock verification failed')


def measure(verifier, label, messages, keys, signatures):
    count = len(messages)
    frames = make_frames(signatures)
    for frame in frames.values():
        if decode(frame, count) != signatures:
            raise AssertionError('signature reconstruction mismatch')
    dictionary = frames['field_dictionary']
    for bad in (dictionary[:-1], dictionary + b'\x00'):
        try:
            decode(bad, count)
        except ValueError:
            continue
        raise AssertionError('invalid frame length accepted')
    if verifier.verify(messages[1], signatures[0], keys[0]):
        raise AssertionError('changed payment accepted')
    if len(set(keys)) > 1 and verifier.verify(messages[0], signatures[0], keys[1]):
        raise AssertionError('changed enrollment accepted')
    # Warm each path once, then alternate which one runs first in paired trials.
    names = ('raw', 'field_dictionary')
    samples = {name: [] for name in names}
    for name in names:
        verify_panel(verifier, frames[name], messages, keys)
    for trial in range(4):
        for name in (names if trial % 2 == 0 else names[::-1]):
            start = time.process_time_ns()
            verify_panel(verifier, frames[name], messages, keys)
            samples[name].append(time.process_time_ns() - start)
    sizes = {name: len(frame) for name, frame in frames.items()}
    result = {
        'panel': label, 'payments': count, 'distinct_keys': len(set(keys)),
        'frame_B': sizes, 'dictionary_saved_vs_raw_B': sizes['raw'] - sizes['field_dictionary'],
        'dictionary_saved_vs_best_zlib_B': min(sizes['zlib_rows'], sizes['zlib_columns']) - sizes['field_dictionary'],
        'literal_randomizer_and_FORS_B': count * FORS_END,
        'decode_and_stock_verify_cpu_ns': samples,
        'median_cpu_ms': {name: statistics.median(times) / 1e6 for name, times in samples.items()},
        'raw_frame_sha256': hashlib.sha256(frames['raw']).hexdigest(),
    }
    print(json.dumps(result, sort_keys=True), flush=True)
    return result


def main():
    self_test()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    schemes = {name.upper().replace('-', '_'): name for name in oqs.get_enabled_sig_mechanisms()}
    algorithm = schemes['SLH_DSA_PURE_SHA2_128F']
    messages = [hashlib.sha256(b'Sitoshi SLH relay comparison v1\x00' + i.to_bytes(4, 'big')).digest()
                for i in range(MAX_COUNT)]
    with oqs.Signature(algorithm) as signer, oqs.Signature(algorithm) as verifier:
        if signer.details['length_signature'] != SIG_BYTES:
            raise RuntimeError('unexpected stock signature size')
        key = signer.generate_keypair()
        shared = [signer.sign(message) for message in messages]
        print(json.dumps({'algorithm': algorithm, 'cpu': cpu, 'architecture': platform.machine(),
                          'python': platform.python_version(), 'zlib_runtime': zlib.ZLIB_RUNTIME_VERSION,
                          'liboqs': oqs.oqs_version() if hasattr(oqs, 'oqs_version') else 'unreported',
                          'signature_B': SIG_BYTES}), flush=True)
        for count in (16, 64, 256, 1024):
            result = measure(verifier, 'shared', messages[:count], [key] * count, shared[:count])
            if count == 64:
                same_key_control = result
        # Reuse the first signed record, then vary only the signer assignment for
        # the remaining messages. Every panel uses the same ordered digest prefix.
        keys, signatures = [key], [shared[0]]
        for message in messages[1:64]:
            with oqs.Signature(algorithm) as other:
                keys.append(other.generate_keypair())
                signatures.append(other.sign(message))
        assert len(set(keys)) == 64
        independent = measure(verifier, 'independent', messages[:64], keys, signatures)
        print(json.dumps({'status': 'verified', 'paired_64_raw_B': independent['frame_B']['raw'],
                          'independent_minus_shared_dictionary_B': independent['frame_B']['field_dictionary'] - same_key_control['frame_B']['field_dictionary'],
                          'scope': 'Synthetic signatures. Fresh random keys per run. Frames exclude keys, digests and Bitcoin framing. CPU covers Python decoding and stock verification, with locally supplied frames. No block charge measured.'}), flush=True)


if __name__ == '__main__':
    main()
