"""Lossless relay experiment for independently keyed ML-DSA-44 payments.

Run with no arguments to measure and save a public replay fixture. Use --replay
for a verification-only run. All three frames contain the same public keys in
full. The receiver knows the frame format and ordered messages out of band.
The stock signature is the consensus object throughout this experiment.
"""
import argparse
from bisect import bisect_right
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import sys
import tempfile
import time

import oqs


ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / 'benchmarks' / 'mldsa44_ranked_hint_relay.json'
ALGORITHM = 'ML-DSA-44'
MODES = ('stock', 'trimmed', 'ranked')
WIDTHS = (1, 4, 16, 64)
TRIALS = 12
KEY_BYTES = 1312
SIG_BYTES = 2420
ROWS = 4
DEGREE = 256
SLOTS = ROWS * DEGREE
OMEGA = 80
PREFIX = SIG_BYTES - OMEGA - ROWS


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def pascal_columns():
    # Column k holds C(x,k), including x=k-1 where the greedy digit is zero.
    columns = [[1] * (SLOTS + 1)]
    for k in range(1, OMEGA + 1):
        previous = columns[-1]
        column = [0] * (SLOTS + 1)
        for x in range(k, SLOTS + 1):
            column[x] = column[x - 1] + previous[x - 1]
        columns.append(column)
    return columns


def rank_bytes(cardinality):
    return ((cardinality - 1).bit_length() + 7) // 8


def positions(indices, ends):
    check(len(ends) == ROWS, 'incomplete row boundaries')
    check(len(indices) == ends[-1] <= OMEGA, 'wrong hint weight')
    points = []
    start = 0
    for row, end in enumerate(ends):
        check(start <= end <= len(indices), 'invalid row boundary')
        part = indices[start:end]
        check(all(a < b for a, b in zip(part, part[1:])), 'unordered row')
        points.extend(row * DEGREE + value for value in part)
        start = end
    return points


def stock_tail(points):
    counts = [0] * ROWS
    indices = bytearray()
    for point in points:
        row, offset = divmod(point, DEGREE)
        counts[row] += 1
        indices.append(offset)
    ends = bytearray()
    total = 0
    for count in counts:
        total += count
        ends.append(total)
    return bytes(indices) + bytes(OMEGA - total) + bytes(ends)


def encode_signature(sig, mode, columns):
    check(len(sig) == SIG_BYTES, 'wrong stock signature length')
    if mode == 'stock':
        return sig
    prefix, area, ends = sig[:PREFIX], sig[PREFIX:-ROWS], sig[-ROWS:]
    weight = ends[-1]
    points = positions(area[:weight], ends)
    check(not any(area[weight:]), 'nonzero unused hint bytes')
    if mode == 'trimmed':
        return prefix + ends + area[:weight]
    check(mode == 'ranked', 'unknown format')
    rank = sum(columns[k][x] for k, x in enumerate(points, 1))
    size = rank_bytes(columns[weight][SLOTS])
    return prefix + bytes([weight]) + rank.to_bytes(size, 'little')


def decode_signature(encoded, mode, columns):
    if mode == 'stock':
        check(len(encoded) == SIG_BYTES, 'wrong stock signature length')
        return encoded
    prefix, tail = encoded[:PREFIX], encoded[PREFIX:]
    if mode == 'trimmed':
        ends, indices = tail[:ROWS], tail[ROWS:]
        positions(indices, ends)
        return prefix + indices + bytes(OMEGA - len(indices)) + ends
    check(mode == 'ranked' and len(tail) >= 1, 'missing ranked hint')
    weight = tail[0]
    check(weight <= OMEGA, 'ranked weight exceeds limit')
    cardinality = columns[weight][SLOTS]
    check(len(tail) == 1 + rank_bytes(cardinality), 'noncanonical rank length')
    rank = int.from_bytes(tail[1:], 'little')
    check(rank < cardinality, 'unused rank value')
    upper = SLOTS
    points = [0] * weight
    for k in range(weight, 0, -1):
        column = columns[k]
        x = bisect_right(column, rank, k - 1, upper) - 1
        points[k - 1] = x
        rank -= column[x]
        upper = x
    check(rank == 0, 'rank did not terminate')
    return prefix + stock_tail(points)


def compact(n):
    check(0 <= n <= 65535, 'fixture CompactSize out of range')
    return bytes([n]) if n < 253 else b'\xfd' + n.to_bytes(2, 'little')


def read_compact(data, at):
    check(at < len(data), 'missing CompactSize')
    tag = data[at]
    if tag < 253:
        return tag, at + 1
    check(tag == 253 and at + 3 <= len(data), 'unsupported or short CompactSize')
    n = int.from_bytes(data[at + 1:at + 3], 'little')
    check(n >= 253, 'nonminimal CompactSize')
    return n, at + 3


def frame(rows, mode, columns):
    data = bytearray(compact(len(rows)))
    for key, sig in rows:
        encoded = encode_signature(sig, mode, columns)
        data.extend(compact(len(key)) + key)
        data.extend(compact(len(encoded)) + encoded)
    return bytes(data)


def unpack(data, mode, columns, expected_count):
    count, at = read_compact(data, 0)
    check(count == expected_count and count in WIDTHS, 'unexpected payment count')
    rows = []
    for _ in range(count):
        size, at = read_compact(data, at)
        check(size == KEY_BYTES and at + size <= len(data), 'invalid public key field')
        key = data[at:at + size]
        at += size
        size, at = read_compact(data, at)
        check(size <= SIG_BYTES and at + size <= len(data), 'invalid signature field')
        sig = decode_signature(data[at:at + size], mode, columns)
        rows.append((key, sig))
        at += size
    check(at == len(data), 'trailing frame data')
    return rows


def receive(data, mode, columns, messages, verifier):
    rows = unpack(data, mode, columns, len(messages))
    for message, (key, sig) in zip(messages, rows, strict=True):
        check(verifier.verify(message, sig, key), 'stock verification failed')
    return rows


def expect_invalid(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError('invalid fixture was accepted')


def codec_tests(columns):
    rng = random.Random(2789)
    prefix = bytes(PREFIX)
    for weight in range(OMEGA + 1):
        count = math.comb(SLOTS, weight)
        check(columns[weight][SLOTS] == count, 'binomial table mismatch')
        for points in (range(weight), range(SLOTS - weight, SLOTS),
                       sorted(rng.sample(range(SLOTS), weight))):
            sig = prefix + stock_tail(points)
            expected_rank = sum(math.comb(x, k) for k, x in enumerate(points, 1))
            ranked = encode_signature(sig, 'ranked', columns)
            check(ranked[PREFIX + 1:] == expected_rank.to_bytes(rank_bytes(count), 'little'),
                  'rank disagrees with independent binomial oracle')
            for mode in MODES:
                encoded = encode_signature(sig, mode, columns)
                check(decode_signature(encoded, mode, columns) == sig, 'boundary round trip')
    for tail in (b'', bytes([81]), bytes([0, 0]), bytes([1, 0]), bytes([1, 0, 4])):
        expect_invalid(decode_signature, prefix + tail, 'ranked', columns)
    for tail in (bytes([2, 1, 2, 2, 1, 2]), bytes([2, 2, 2, 2, 5, 5])):
        expect_invalid(decode_signature, prefix + tail, 'trimmed', columns)


def fresh_payments():
    rows, messages = [], []
    for index in range(max(WIDTHS)):
        with oqs.Signature(ALGORITHM) as signer:
            key = signer.generate_keypair()
            # Distinct synthetic payment digests, outside the measured receiver path.
            message = hashlib.sha256(b'Sitoshi/MLDSA44/hint-relay/v1' +
                                     index.to_bytes(4, 'little') + key).digest()
            sig = signer.sign(message)
        check(len(key) == KEY_BYTES and len(sig) == SIG_BYTES, 'unexpected liboqs profile')
        rows.append((key, sig))
        messages.append(message)
    check(len(set(key for key, _ in rows)) == len(rows), 'duplicate wallet key')
    return rows, messages


def measure(rows, messages, columns, verifier):
    results = []
    for width in WIDTHS:
        subset, payments = rows[:width], messages[:width]
        frames = {mode: frame(subset, mode, columns) for mode in MODES}
        for mode in MODES:
            check(receive(frames[mode], mode, columns, payments, verifier) == subset,
                  'warmup did not restore stock signatures')
        order_rng = random.Random(2789 + width)
        trials = []
        for _ in range(TRIALS):
            order = list(MODES)
            order_rng.shuffle(order)
            elapsed = {}
            for mode in order:
                start = time.thread_time_ns()
                restored = receive(frames[mode], mode, columns, payments, verifier)
                elapsed[mode] = time.thread_time_ns() - start
                check(restored == subset and elapsed[mode] > 0, 'bad measured replay')
                del restored
            trials.append({'order': order, 'receiver_ns': elapsed})
        sizes = {mode: len(data) for mode, data in frames.items()}
        median_extra = {mode: statistics.median(t['receiver_ns'][mode] -
                        t['receiver_ns']['stock'] for t in trials) for mode in MODES}
        results.append({'wallets': width, 'frame_B': sizes,
                        'saved_vs_stock_B': {m: sizes['stock'] - sizes[m] for m in MODES},
                        'median_paired_extra_receiver_ns': median_extra, 'trials': trials,
                        'frame_sha256': {m: digest(data) for m, data in frames.items()}})
    check(results[-1]['frame_B']['stock'] == 239233, 'T2789 frame baseline mismatch')
    return results


def replay(path, columns):
    receipt = json.loads(path.read_text(encoding='utf-8'))
    messages = list(map(bytes.fromhex, receipt['message_digest_hex']))
    check(len(messages) == max(WIDTHS) and all(len(m) == 32 for m in messages), 'messages')
    ranked = bytes.fromhex(receipt['ranked_frame_hex'])
    with oqs.Signature(ALGORITHM) as verifier:
        rows = receive(ranked, 'ranked', columns, messages, verifier)
        check([r['wallets'] for r in receipt['panels']] == list(WIDTHS), 'missing panel')
        for panel in receipt['panels']:
            n = panel['wallets']
            for mode in MODES:
                data = frame(rows[:n], mode, columns)
                check(len(data) == panel['frame_B'][mode] and
                      digest(data) == panel['frame_sha256'][mode], 'frame receipt mismatch')
                check(receive(data, mode, columns, messages[:n], verifier) == rows[:n],
                      'replay mismatch')
        key, sig = rows[0]
        check(not verifier.verify(messages[1], sig, key), 'accepted another payment')
    for broken in (ranked[:-1], ranked + b'\x00', b'\xfd\x40\x00' + ranked[1:]):
        expect_invalid(unpack, broken, 'ranked', columns, len(messages))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', nargs='?', const=OUTPUT, type=Path)
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    start = time.thread_time_ns()
    columns = pascal_columns()
    table_ns = time.thread_time_ns() - start
    codec_tests(columns)
    if args.replay is not None:
        replay(args.replay, columns)
        print(json.dumps({'public_replay': 'passed', 'wallets': max(WIDTHS)}))
        return
    rows, messages = fresh_payments()
    with oqs.Signature(ALGORITHM) as verifier:
        results = measure(rows, messages, columns, verifier)
        claimed_version = verifier.details.get('version', 'unreported')
    receipt = {'schema': 1, 'algorithm': ALGORITHM, 'algorithm_version': claimed_version,
               'liboqs_version': oqs.oqs_version(), 'python': platform.python_version(),
               'platform': platform.platform(), 'cpu_affinity': [cpu],
               'rank_table_initialization_cpu_ns': table_ns, 'panels': results,
               'scope': 'Warm Python receiver, full public keys and stock liboqs checks. Format negotiated out of band. Transaction validation, network I/O and one-time rank-table initialization are outside the receiver timer.',
               'message_digest_hex': [m.hex() for m in messages],
               'ranked_frame_hex': frame(rows, 'ranked', columns).hex()}
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=OUTPUT.parent,
                                     suffix='.json', delete=False) as stream:
        temporary = Path(stream.name)
        try:
            json.dump(receipt, stream, separators=(',', ':'), allow_nan=False)
            stream.write('\n')
        except BaseException:
            stream.close()
            temporary.unlink(missing_ok=True)
            raise
    try:
        subprocess.run([sys.executable, str(Path(__file__).resolve()), '--replay', str(temporary)],
                       check=True)
        file_hash = digest(temporary.read_bytes())
        os.replace(temporary, OUTPUT)
    finally:
        temporary.unlink(missing_ok=True)
    print(json.dumps({'dataset': str(OUTPUT.relative_to(ROOT)), 'sha256': file_hash,
                      'panels': [{k: p[k] for k in ('wallets', 'frame_B', 'median_paired_extra_receiver_ns')}
                                 for p in results]}))


if __name__ == '__main__':
    main()
