"""Lossless ML-DSA-44 hint transport. Run with the Sitoshi Python/liboqs environment."""

import hashlib
import itertools
import json
import os
import statistics
import time
from bisect import bisect_right
from math import comb

import oqs


ALGORITHM = 'ML-DSA-44'
ROWS = 4
DEGREE = 256
POSITIONS = ROWS * DEGREE
OMEGA = 80
STOCK = 2420
PREFIX = STOCK - OMEGA - ROWS


def require(condition, message):
    if not condition:
        raise ValueError(message)


def offsets_for(n, cap):
    offsets = [0]
    for weight in range(cap + 1):
        offsets.append(offsets[-1] + comb(n, weight))
    return offsets


OFFSETS = offsets_for(POSITIONS, OMEGA)


def unsigned(value):
    return value.to_bytes((value.bit_length() + 7) // 8, 'little')


MAX_TAIL = len(unsigned(OFFSETS[-1] - 1))


def rank_positions(positions, offsets):
    # Within each weight class use colexicographic order. The preceding
    # weight classes occupy exactly offsets[weight] consecutive integers.
    return offsets[len(positions)] + sum(comb(x, i) for i, x in enumerate(positions, 1))


def unrank(value, n, offsets):
    require(0 <= value < offsets[-1], 'rank outside hint alphabet')
    weight = bisect_right(offsets, value) - 1
    residual = value - offsets[weight]
    positions = [0] * weight
    upper = n - 1
    for i in range(weight, 0, -1):
        low, high = i - 1, upper
        while low < high:
            mid = (low + high + 1) // 2
            if comb(mid, i) <= residual:
                low = mid
            else:
                high = mid - 1
        positions[i - 1] = low
        residual -= comb(low, i)
        upper = low - 1
    require(residual == 0, 'unconsumed rank')
    return positions


def read_hints(signature):
    require(len(signature) == STOCK, 'wrong stock length')
    slots = signature[PREFIX:PREFIX + OMEGA]
    positions = []
    start = 0
    for row, end in enumerate(signature[-ROWS:]):
        require(start <= end <= OMEGA, 'invalid row boundary')
        indices = slots[start:end]
        require(all(x < y for x, y in zip(indices, indices[1:])), 'unordered row')
        positions.extend(row * DEGREE + x for x in indices)
        start = end
    require(not any(slots[start:]), 'nonzero stock padding')
    return positions


def stock_tail(positions):
    slots = bytearray(OMEGA)
    counts = [0] * ROWS
    for i, x in enumerate(positions):
        row, slots[i] = divmod(x, DEGREE)
        counts[row] += 1
    return bytes(slots) + bytes(itertools.accumulate(counts))


def pack(signature):
    return signature[:PREFIX] + unsigned(rank_positions(read_hints(signature), OFFSETS))


def unpack(payload):
    require(PREFIX <= len(payload) <= PREFIX + MAX_TAIL, 'rank payload length')
    tail = payload[PREFIX:]
    require(not tail or tail[-1] != 0, 'redundant high zero byte')
    positions = unrank(int.from_bytes(tail, 'little'), POSITIONS, OFFSETS)
    return payload[:PREFIX] + stock_tail(positions)


def frame(payload):
    # Every tested payload lies in the same three-byte CompactSize range.
    require(253 <= len(payload) <= 65535, 'payload outside framing range')
    return b'\xfd' + len(payload).to_bytes(2, 'little') + payload


def unframe(wire):
    require(len(wire) >= 3 and wire[0] == 253, 'unexpected CompactSize tag')
    length = int.from_bytes(wire[1:3], 'little')
    require(253 <= length == len(wire) - 3, 'CompactSize length mismatch')
    return wire[3:]


def must_reject(function, value):
    try:
        function(value)
    except ValueError:
        return
    raise AssertionError('accepted an invalid encoding')


def check_codec():
    # Independent oracle: numeric bitmask order equals colex order at fixed weight.
    n, cap = 10, 5
    small = offsets_for(n, cap)
    masks = sorted((m for m in range(1 << n) if m.bit_count() <= cap),
                   key=lambda m: (m.bit_count(), m))
    require(len(masks) == small[-1], 'small alphabet size')
    for expected, mask in enumerate(masks):
        positions = [i for i in range(n) if mask & (1 << i)]
        require(rank_positions(positions, small) == expected, 'rank oracle mismatch')
        require(unrank(expected, n, small) == positions, 'unrank oracle mismatch')

    prefix = bytes(PREFIX)
    boundary_cases = 0
    for weight in range(OMEGA + 1):
        for expected, positions in ((OFFSETS[weight], list(range(weight))),
                                    (OFFSETS[weight + 1] - 1, list(range(POSITIONS - weight, POSITIONS)))):
            sig = prefix + stock_tail(positions)
            require(pack(sig) == prefix + unsigned(expected), 'weight boundary encoding')
            require(unpack(pack(sig)) == sig, 'weight boundary decoding')
            boundary_cases += 1
    for size in range(1, MAX_TAIL + 1):
        for value in (256 ** size - 1, 256 ** size):
            if value < OFFSETS[-1]:
                payload = prefix + unsigned(value)
                require(pack(unpack(payload)) == payload, 'integer width boundary')
    for bad in (prefix[:-1], prefix + b'\0', prefix + unsigned(OFFSETS[-1]),
                prefix + bytes(MAX_TAIL + 1)):
        must_reject(unpack, bad)
    for bad in (prefix + bytes(OMEGA) + bytes([2, 1, 2, 2]),
                prefix + bytes(OMEGA) + bytes([81] * ROWS),
                prefix + bytes(OMEGA) + bytes([2] * ROWS),
                prefix + bytes([1]) + bytes(OMEGA - 1) + bytes(ROWS)):
        must_reject(pack, bad)
    good = frame(prefix)
    for bad in (good[:-1], good + b'\0', b'\xfe' + good[1:]):
        must_reject(unframe, bad)
    return {'exhaustive_small_alphabet': len(masks), 'weight_endpoint_checks': boundary_cases}


def collect(verifier):
    records = []
    with __import__('contextlib').ExitStack() as stack:
        signers = [stack.enter_context(oqs.Signature(ALGORITHM)) for _ in range(16)]
        keys = [signer.generate_keypair() for signer in signers]
        require(len(set(keys)) == len(keys), 'duplicate enrolled key')
        for index in range(1024):
            owner = index % len(keys)
            digest = hashlib.sha256(b'Sitoshi/MLDSA44/hint-rank/v1' + index.to_bytes(4, 'big')).digest()
            signature = signers[owner].sign(digest)
            positions = read_hints(signature)
            ranked = frame(pack(signature))
            recovered = unpack(unframe(ranked))
            require(recovered == signature, 'stock signature changed')
            require(verifier.verify(digest, recovered, keys[owner]), 'restored signature failed')
            if index < len(keys):
                changed = bytes([digest[0] ^ 1]) + digest[1:]
                require(not verifier.verify(changed, recovered, keys[owner]), 'changed payment accepted')
            trimmed = signature[:PREFIX + len(positions)] + signature[-ROWS:]
            records.append((keys[owner], digest, frame(signature), ranked, len(frame(trimmed))))
    return records


def time_panel(records, verifier, ranked):
    start = time.thread_time_ns()
    for public_key, digest, stock_wire, ranked_wire, _ in records:
        signature = unpack(unframe(ranked_wire)) if ranked else unframe(stock_wire)
        require(verifier.verify(digest, signature, public_key), 'timed verification failed')
    return (time.thread_time_ns() - start) / 1e6


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    checks = check_codec()
    with oqs.Signature(ALGORITHM) as verifier:
        records = collect(verifier)
        panels = []
        for count in (16, 64, 256, 1024):
            batch = records[:count]
            stock_bytes = sum(len(r[2]) for r in batch)
            ranked_bytes = sum(len(r[3]) for r in batch)
            panels.append({'payments': count, 'stock_B': stock_bytes,
                           'trimmed_B': sum(r[4] for r in batch), 'ranked_B': ranked_bytes,
                           'saved_vs_stock_B': stock_bytes - ranked_bytes})
        times = []
        for i in range(6):
            order = (False, True) if i % 2 == 0 else (True, False)
            pair = {mode: time_panel(records, verifier, mode) for mode in order}
            times.append({'stock_ms': pair[False], 'ranked_ms': pair[True]})
    print(json.dumps({'schema': 'sitoshi-mldsa44-hint-rank-relay/1', 'status': 'passed',
                      'cpu': cpu, 'liboqs': oqs.oqs_version(), 'codec_checks': checks,
                      'max_rank_tail_B': MAX_TAIL, 'exact_stock_recoveries': len(records),
                      'changed_payment_rejections': 16, 'framed_bytes': panels,
                      'cpu_ms_per_1024_payments': times,
                      'median_paired_cpu_ratio': statistics.median(p['ranked_ms'] / p['stock_ms'] for p in times),
                      'scope': 'Negotiated signature transport with a known codec. Bytes include each CompactSize length. CPU includes Python framing, optional table-free rank decoding, and stock liboqs verification on one host. T2627 used separate keys and a native decoder. Physical wallet RAM and consensus pricing remain open.'}))


if __name__ == '__main__':
    main()
