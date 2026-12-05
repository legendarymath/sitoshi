"""Research wire encoding for ML-DSA-44. Run with python3 and liboqs-python.

The prefix contains the original challenge and response. In the FIPS 204 hint
field, each row lists increasing byte indices and ends at a cumulative count.
Flatten (row, index) to 256*row + index. Encode the hint count as one byte,
then encode each gap from the previous position (starting at -1) with Rice
parameter 3: q zero bits, a one bit, then three remainder bits, MSB first.
Only the unused low bits of the final byte are padded, all with zeros.
This is an experimental outer encoding. R6.20 accepts its existing format.
"""
import hashlib
import json
import os
import platform
import random
import statistics
import sys
import time

import oqs


ROWS = 4
COLS = 256
OMEGA = 80
PREFIX = 2336
STANDARD = PREFIX + OMEGA + ROWS


def bit_bound(count):
    # Total gaps <= ROWS*COLS - count. Sum of floors <= floor of sum.
    return 4 * count + (ROWS * COLS - count) // 8 if count else 0


MAX_HINT_BYTES = 1 + (max(map(bit_bound, range(OMEGA + 1))) + 7) // 8


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_standard_hint(hint):
    require(len(hint) == OMEGA + ROWS, 'standard hint length')
    positions = []
    start = 0
    for row, stop in enumerate(hint[OMEGA:]):
        require(start <= stop <= OMEGA, 'row endpoint')
        indices = hint[start:stop]
        require(all(a < b for a, b in zip(indices, indices[1:])), 'row order')
        positions.extend(row * COLS + i for i in indices)
        start = stop
    require(not any(hint[start:OMEGA]), 'nonzero unused index')
    return positions


def standard_hint(positions):
    indices = bytearray()
    counts = [0] * ROWS
    previous = -1
    require(len(positions) <= OMEGA, 'too many hints')
    for pos in positions:
        require(previous < pos < ROWS * COLS, 'hint position')
        row, index = divmod(pos, COLS)
        indices.append(index)
        counts[row] += 1
        previous = pos
    endpoints = bytearray()
    total = 0
    for count in counts:
        total += count
        endpoints.append(total)
    return bytes(indices + bytes(OMEGA - total) + endpoints)


def pack(signature):
    require(len(signature) == STANDARD, 'standard signature length')
    positions = read_standard_hint(signature[PREFIX:])
    parts = []
    previous = -1
    for pos in positions:
        quotient, remainder = divmod(pos - previous - 1, 8)
        parts.append('0' * quotient + '1' + format(remainder, '03b'))
        previous = pos
    bits = ''.join(parts)
    bits += '0' * (-len(bits) % 8)
    body = bytes(int(bits[i:i + 8], 2) for i in range(0, len(bits), 8))
    return signature[:PREFIX] + bytes([len(positions)]) + body


def unpack(wire):
    require(PREFIX + 1 <= len(wire) <= PREFIX + MAX_HINT_BYTES, 'wire length')
    count = wire[PREFIX]
    require(count <= OMEGA, 'hint count')
    body = wire[PREFIX + 1:]
    require(len(body) <= (bit_bound(count) + 7) // 8, 'count-specific length')
    bits = ''.join(format(b, '08b') for b in body)
    cursor = 0
    previous = -1
    positions = []
    for _ in range(count):
        stop = bits.find('1', cursor)
        require(stop >= 0 and stop + 4 <= len(bits), 'unfinished gap')
        gap = 8 * (stop - cursor) + int(bits[stop + 1:stop + 4], 2)
        previous += gap + 1
        require(previous < ROWS * COLS, 'position out of range')
        positions.append(previous)
        cursor = stop + 4
    require(len(bits) - cursor < 8 and '1' not in bits[cursor:], 'noncanonical padding')
    return wire[:PREFIX] + standard_hint(positions)


def codec_tests():
    prefix = bytes(PREFIX)
    rng = random.Random(1044)
    maximum = 0
    for count in range(OMEGA + 1):
        for positions in (list(range(count)), list(range(ROWS * COLS - count, ROWS * COLS)), sorted(rng.sample(range(ROWS * COLS), count))):
            raw = prefix + standard_hint(positions)
            wire = pack(raw)
            require(unpack(wire) == raw and pack(unpack(wire)) == wire, 'codec round trip')
            maximum = max(maximum, len(wire) - PREFIX)
    require(maximum == MAX_HINT_BYTES, 'wire bound must be attained')
    one = pack(prefix + standard_hint([0]))
    for bad in (prefix, prefix + bytes([OMEGA + 1]), one[:-1], one + b'\x00', one[:-1] + bytes([one[-1] | 1])):
        try:
            unpack(bad)
        except ValueError:
            continue
        raise ValueError('accepted malformed wire encoding')


def framed_item_size(size):
    require(253 <= size <= 65535, 'fixture outside two-byte CompactSize payload range')
    return 3 + size


def spread(samples):
    return {'min': min(samples), 'median': statistics.median(samples), 'max': max(samples)}


def main():
    codec_tests()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
    fixtures = []
    sizes = {k: [] for k in ('standard', 'trimmed', 'rice')}
    savings = []
    for key_id in range(8):
        with oqs.Signature('ML-DSA-44') as signer:
            public = signer.generate_keypair()
            for item in range(4):
                message = hashlib.sha256(b'Sitoshi/MLDSA44/hint-wire/v1' + bytes([key_id, item])).digest()
                raw = signer.sign(message)
                wire = pack(raw)
                require(unpack(wire) == raw, 'signed bytes changed')
                hint = raw[PREFIX:]
                weight = hint[-1]
                # Simple comparison format: first three endpoints plus occupied
                # index bytes. The enclosing item length determines endpoint four.
                trimmed = raw[:PREFIX] + hint[OMEGA:OMEGA + ROWS - 1] + hint[:weight]
                occupied = trimmed[PREFIX + ROWS - 1:]
                restored = trimmed[:PREFIX] + occupied + bytes(OMEGA - len(occupied)) + trimmed[PREFIX:PREFIX + ROWS - 1] + bytes([len(occupied)])
                require(restored == raw, 'trimmed control round trip')
                for label, value in (('standard', raw), ('trimmed', trimmed), ('rice', wire)):
                    sizes[label].append(framed_item_size(len(value)))
                savings.append(len(raw) - len(wire))
                fixtures.append((public, message, raw, wire))
    times = {'standard': [], 'rice': []}
    paired_delta = []
    with oqs.Signature('ML-DSA-44') as verifier:
        for public, message, raw, wire in fixtures:
            require(verifier.verify(message, raw, public), 'standard verification')
            require(verifier.verify(message, unpack(wire), public), 'decoded verification')
            require(not verifier.verify(message + b'!', unpack(wire), public), 'message binding control')
        for trial in range(8):
            for index, (public, message, raw, wire) in enumerate(fixtures):
                order = ('standard', 'rice') if (trial + index) % 2 == 0 else ('rice', 'standard')
                for label in order:
                    start = time.perf_counter_ns()
                    signature = raw if label == 'standard' else unpack(wire)
                    ok = verifier.verify(message, signature, public)
                    elapsed = time.perf_counter_ns() - start
                    require(ok, 'timed verification')
                    times[label].append(elapsed)
                paired_delta.append(times['rice'][-1] - times['standard'][-1])
    print(json.dumps({'algorithm': 'ML-DSA-44', 'cpu_affinity': cpu, 'machine': platform.machine(), 'python': sys.version.split()[0], 'liboqs': getattr(oqs, 'oqs_version', lambda: 'unknown')(), 'signed_fixtures': len(fixtures), 'pairs_timed': len(paired_delta), 'framed_signature_item_bytes': {k: spread(v) for k, v in sizes.items()}, 'rice_saving_bytes_per_fixture': spread(savings), 'maximum_rice_signature_bytes_all_hint_patterns': PREFIX + MAX_HINT_BYTES, 'maximum_standard_signature_bytes': STANDARD, 'host_python_plus_liboqs_median_ns': {k: statistics.median(v) for k, v in times.items()}, 'paired_rice_minus_standard_median_ns': statistics.median(paired_delta)}, sort_keys=True))


if __name__ == '__main__':
    main()
