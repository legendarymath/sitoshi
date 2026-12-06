"""Compare lossless relay encodings of ML-DSA-44 signatures carried by SIT-BIP-0002.

All modes use the same experimental three-byte batch header: a mode byte and
an unsigned little-endian 16-bit count. Digest and public key are available
at both ends. This measures a signature field, not a transaction or a BIP152
message. No mode changes the signature submitted to the consensus verifier.
"""

import bisect
import hashlib
import itertools
import json
import math
import os
import platform
import statistics
import sys
import tempfile
import time
from collections import Counter
from contextlib import ExitStack
from pathlib import Path

import oqs


ALG = 'ML-DSA-44'
ROWS, DEGREE, MAX_HINTS = 4, 256, 80
POSITIONS = ROWS * DEGREE
SIG_BYTES = 2420
PREFIX = SIG_BYTES - MAX_HINTS - ROWS
SIZES = (16, 64, 256, 1024)
MODES = ('stock', 'trim', 'rank')
CLOCK = time.thread_time_ns


def require(condition, message):
    if not condition:
        raise ValueError(message)


def make_table():
    # Column j contains C(x,j). It increases strictly for x >= j-1.
    return [tuple(math.comb(x, j) for x in range(POSITIONS + 1))
            for j in range(MAX_HINTS + 1)]


def width(choices):
    return ((choices - 1).bit_length() + 7) // 8


def hint_positions(tail):
    require(len(tail) == MAX_HINTS + ROWS, 'stock hint length')
    result = []
    start = 0
    for row, end in enumerate(tail[MAX_HINTS:]):
        require(start <= end <= MAX_HINTS, 'stock cumulative hint count')
        indices = tail[start:end]
        require(all(a < b for a, b in zip(indices, indices[1:])), 'stock hint order')
        result.extend(row * DEGREE + i for i in indices)
        start = end
    require(not any(tail[start:MAX_HINTS]), 'stock hint padding')
    return result


def stock_tail(positions):
    indices = bytes(p % DEGREE for p in positions)
    ends = bytes(bisect.bisect_left(positions, DEGREE * row) for row in range(1, ROWS + 1))
    return indices.ljust(MAX_HINTS, b'\x00') + ends


def rank_bytes(positions, table):
    count = len(positions)
    value = sum(table[j][p] for j, p in enumerate(positions, 1))
    return bytes([count]) + value.to_bytes(width(table[count][POSITIONS]), 'little')


def unrank(count, value, table):
    require(0 <= count <= MAX_HINTS, 'rank count')
    require(0 <= value < table[count][POSITIONS], 'unused rank')
    positions = [0] * count
    upper = POSITIONS
    for j in range(count, 0, -1):
        column = table[j]
        p = bisect.bisect_right(column, value, j - 1, upper) - 1
        positions[j - 1] = p
        value -= column[p]
        upper = p
    require(value == 0, 'rank remainder')
    return positions


def encode(signatures, mode, table):
    require(1 <= len(signatures) <= max(SIZES), 'batch size')
    out = bytearray([MODES.index(mode)])
    out.extend(len(signatures).to_bytes(2, 'little'))
    for sig in signatures:
        require(len(sig) == SIG_BYTES, 'stock signature length')
        if mode == 'stock':
            out.extend(sig)
            continue
        tail = sig[PREFIX:]
        positions = hint_positions(tail)
        out.extend(sig[:PREFIX])
        if mode == 'trim':
            out.extend(tail[MAX_HINTS:])
            out.extend(tail[:len(positions)])
        else:
            out.extend(rank_bytes(positions, table))
    return bytes(out)


def decode(frame, expected_count, table):
    require(len(frame) >= 3, 'short header')
    mode = frame[0]
    count = int.from_bytes(frame[1:3], 'little')
    require(mode < len(MODES) and 1 <= count == expected_count <= max(SIZES), 'header')
    offset = 3

    def take(n):
        nonlocal offset
        end = offset + n
        require(end <= len(frame), 'truncated field')
        data = frame[offset:end]
        offset = end
        return data

    result = []
    for _ in range(count):
        if mode == 0:
            result.append(take(SIG_BYTES))
            continue
        prefix = take(PREFIX)
        if mode == 1:
            ends = take(ROWS)
            require(ends[-1] <= MAX_HINTS, 'trim count')
            tail = take(ends[-1]).ljust(MAX_HINTS, b'\x00') + ends
            hint_positions(tail)
        else:
            hints = take(1)[0]
            require(hints <= MAX_HINTS, 'rank count')
            raw = take(width(table[hints][POSITIONS]))
            tail = stock_tail(unrank(hints, int.from_bytes(raw, 'little'), table))
        result.append(prefix + tail)
    require(offset == len(frame), 'trailing bytes')
    return result


def expect_rejection(action):
    try:
        action()
    except ValueError:
        return
    raise RuntimeError('invalid encoding accepted')


def self_test(table):
    prefix = bytes(PREFIX)
    # Exercise both ends of every allowed rank interval, including empty sets,
    # row boundaries, each possible count, and maximum byte widths.
    for count in range(MAX_HINTS + 1):
        limit = math.comb(POSITIONS, count)
        for value in {0, limit // 2, limit - 1}:
            positions = unrank(count, value, table)
            require(len(positions) == count and positions == sorted(set(positions)), 'rank shape')
            encoded = rank_bytes(positions, table)
            require(encoded == bytes([count]) + value.to_bytes(width(limit), 'little'), 'rank inverse')
            require(hint_positions(stock_tail(positions)) == positions, 'stock inverse')
    for positions in ([], [0, 255, 256, 511, 512, 767, 768, 1023], list(range(944, 1024))):
        sig = prefix + stock_tail(positions)
        for mode in MODES:
            frame = encode([sig], mode, table)
            require(decode(frame, 1, table) == [sig], 'edge round trip')
            expect_rejection(lambda: decode(frame[:-1], 1, table))
            expect_rejection(lambda: decode(frame + b'\x00', 1, table))
            expect_rejection(lambda: decode(frame, 2, table))
    rank_header = bytes([2, 1, 0]) + prefix
    expect_rejection(lambda: decode(rank_header + bytes([81]), 1, table))
    expect_rejection(lambda: decode(rank_header + bytes([1, 0, 4]), 1, table))
    trim_header = bytes([1, 1, 0]) + prefix
    expect_rejection(lambda: decode(trim_header + bytes([2, 2, 2, 2, 7, 7]), 1, table))
    expect_rejection(lambda: decode(trim_header + bytes([2, 1, 1, 1, 7]), 1, table))


def panel(signatures, messages, keys, verifier, table):
    n = len(signatures)
    frames = {mode: encode(signatures, mode, table) for mode in MODES}

    def verify_all(restored):
        for i, sig in enumerate(restored):
            require(verifier.verify(messages[i], sig, keys[i % len(keys)]), 'liboqs rejected signature')

    for frame in frames.values():
        restored = decode(frame, n, table)
        require(restored == signatures, 'warmup signature mismatch')
        verify_all(restored)
    trials = []
    for order in itertools.permutations(MODES):
        samples = {}
        for mode in order:
            start = CLOCK()
            restored = decode(frames[mode], n, table)
            decoded = CLOCK()
            verify_all(restored)
            end = CLOCK()
            require(restored == signatures, 'timed signature mismatch')
            samples[mode] = {'decode_ns': decoded - start, 'verify_ns': end - decoded,
                             'decode_and_verify_ns': end - start}
            del restored
        trials.append({'order': list(order), 'samples': samples})
    summary = {}
    for mode, frame in frames.items():
        paired = [t['samples'][mode]['decode_and_verify_ns'] /
                  t['samples']['stock']['decode_and_verify_ns'] for t in trials]
        summary[mode] = {'payload_bytes': len(frame), 'saved_vs_stock_bytes': len(frames['stock']) - len(frame),
                         'median_paired_total_cpu_ratio_vs_stock': statistics.median(paired),
                         'frame_sha256': hashlib.sha256(frame).hexdigest()}
    return {'signatures': n, 'summary': summary, 'trials': trials}


def publish(path, dataset):
    data = (json.dumps(dataset, indent=2, allow_nan=False) + '\n').encode()
    require(json.loads(data)['status'] == 'PASS', 'dataset serialization')
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as stream:
        tmp = Path(stream.name)
    try:
        tmp.write_bytes(data)
        os.replace(tmp, path)
    finally:
        tmp.unlink(missing_ok=True)
    return hashlib.sha256(data).hexdigest()


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
    start = CLOCK()
    table = make_table()
    setup = CLOCK() - start
    self_test(table)
    messages = [hashlib.sha256(b'Sitoshi ML-DSA hint relay fixture v1\x00' + i.to_bytes(4, 'little')).digest()
                for i in range(max(SIZES))]
    with ExitStack() as stack:
        signers = [stack.enter_context(oqs.Signature(ALG)) for _ in range(8)]
        keys = [signer.generate_keypair() for signer in signers]
        require(len(set(keys)) == len(keys) and all(len(key) == 1312 for key in keys), 'key fixture')
        verifier = stack.enter_context(oqs.Signature(ALG))
        signatures = [signers[i % len(keys)].sign(msg) for i, msg in enumerate(messages)]
        require(all(len(sig) == SIG_BYTES for sig in signatures), 'algorithm signature layout')
        require(not verifier.verify(messages[1], signatures[0], keys[0]), 'message binding control')
        require(not verifier.verify(messages[0], signatures[0], keys[1]), 'key binding control')
        rows = [panel(signatures[:n], messages[:n], keys, verifier, table) for n in SIZES]
    source = Path(__file__).resolve()
    target = source.parents[2] / 'benchmarks' / 'mldsa44_relay_hint_encoding.json'
    dataset = {'status': 'PASS', 'algorithm': ALG, 'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
               'liboqs_version': oqs.oqs_version(), 'python': sys.version, 'platform': platform.platform(),
               'logical_cpu': cpu, 'clock': 'thread_time_ns', 'table_setup_cpu_ns': setup,
               'frame_header_bytes': 3, 'keys': len(keys), 'distinct_fixture_digests': len(set(messages)),
               'hint_count_histogram': dict(sorted(Counter(len(hint_positions(s[PREFIX:])) for s in signatures).items())),
               'panels': rows, 'scope': 'Nested batches of freshly signed synthetic digests. Sender encoding and one-time table setup are outside receiver trials. Decode includes stock framing or compact reconstruction. Total includes stock liboqs verification. Results describe this Python relay decoder and host. No Bitcoin script execution, P2P negotiation, on-chain weight change or consensus pricing inference.'}
    digest = publish(target, dataset)
    print(json.dumps({'status': 'PASS', 'dataset': 'benchmarks/' + target.name, 'sha256': digest,
                      'panels': [{'signatures': row['signatures'], 'summary': row['summary']} for row in rows]}))


if __name__ == '__main__':
    main()
