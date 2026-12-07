"""Rank the complete FIPS 204 ML-DSA-44 hint set in a length-framed relay body.

The existing record boundary supplies the length. The integer is little-endian
and minimal. Zero occupies zero bytes. Decoding restores the FIPS signature
before stock verification. Use --save-public and --replay for identical bytes.
"""
import argparse
from bisect import bisect_right
from hashlib import sha256
from itertools import permutations
import json
from math import comb
import os
from pathlib import Path
import platform
import random
from statistics import median
from time import thread_time_ns

import oqs


ALG = 'ML-DSA-44'
N = 1024
LIMIT = 80
ROWS = 4
NATIVE = 2420
PREFIX = NATIVE - LIMIT - ROWS
OFFSETS = [0]
for count in range(LIMIT + 1):
    OFFSETS.append(OFFSETS[-1] + comb(N, count))


def width(value):
    return (value.bit_length() + 7) // 8


def pack_positions(points):
    if len(points) > LIMIT or any(p < 0 or p >= N for p in points):
        raise ValueError('hint outside ML-DSA-44 domain')
    if any(left >= right for left, right in zip(points, points[1:])):
        raise ValueError('unordered hints')
    rank = OFFSETS[len(points)] + sum(comb(p, j) for j, p in enumerate(points, 1))
    return rank.to_bytes(width(rank), 'little')


def unpack_positions(field):
    if len(field) > width(OFFSETS[-1] - 1) or field[-1:] == b'\x00':
        raise ValueError('noncanonical rank length')
    rank = int.from_bytes(field, 'little')
    if rank >= OFFSETS[-1]:
        raise ValueError('rank outside legal domain')
    count = bisect_right(OFFSETS, rank) - 1
    rank -= OFFSETS[count]
    points = [0] * count
    ceiling = N
    for j in range(count, 0, -1):
        low, high = j - 1, ceiling - 1
        while low < high:
            mid = (low + high + 1) // 2
            if comb(mid, j) <= rank:
                low = mid
            else:
                high = mid - 1
        points[j - 1] = low
        rank -= comb(low, j)
        ceiling = low
    assert rank == 0
    return points


def native_positions(signature):
    if len(signature) != NATIVE:
        raise ValueError('wrong native signature length')
    slots = signature[PREFIX:PREFIX + LIMIT]
    start = 0
    points = []
    for row, end in enumerate(signature[-ROWS:]):
        if not start <= end <= LIMIT:
            raise ValueError('invalid row end')
        part = slots[start:end]
        if any(a >= b for a, b in zip(part, part[1:])):
            raise ValueError('noncanonical native row')
        points.extend(row * 256 + p for p in part)
        start = end
    if any(slots[start:]):
        raise ValueError('nonzero native padding')
    return points


def native_tail(points):
    slots = bytes(p % 256 for p in points).ljust(LIMIT, b'\x00')
    ends = bytes(bisect_right(points, 256 * row + 255) for row in range(ROWS))
    return slots + ends


def encode(signature):
    return signature[:PREFIX] + pack_positions(native_positions(signature))


def decode(body):
    if not PREFIX <= len(body) <= PREFIX + width(OFFSETS[-1] - 1):
        raise ValueError('wrong ranked body length')
    return body[:PREFIX] + native_tail(unpack_positions(body[PREFIX:]))


def require_rejection(function, value):
    try:
        function(value)
    except ValueError:
        return
    raise AssertionError('accepted malformed encoding')


def structural_checks():
    rng = random.Random(2435)
    for k in range(LIMIT + 1):
        for points in (list(range(k)), list(range(N - k, N)), sorted(rng.sample(range(N), k))):
            field = pack_positions(points)
            assert unpack_positions(field) == points
            assert native_positions(bytes(PREFIX) + native_tail(points)) == points
        for rank in (OFFSETS[k], OFFSETS[k + 1] - 1):
            field = rank.to_bytes(width(rank), 'little')
            assert pack_positions(unpack_positions(field)) == field
    for w in range(width(OFFSETS[-1] - 1)):
        for rank in (256 ** w - 1, 256 ** w):
            field = rank.to_bytes(width(rank), 'little')
            assert pack_positions(unpack_positions(field)) == field
    require_rejection(unpack_positions, b'\x00')
    require_rejection(unpack_positions, b'\x01\x00')
    require_rejection(unpack_positions, OFFSETS[-1].to_bytes(width(OFFSETS[-1]), 'little'))
    require_rejection(decode, bytes(PREFIX - 1))
    require_rejection(decode, bytes(PREFIX + width(OFFSETS[-1] - 1) + 1))
    require_rejection(encode, bytes(PREFIX) + b'\x01' + bytes(LIMIT - 1 + ROWS))
    require_rejection(encode, bytes(PREFIX + LIMIT) + bytes([2, 2, 2, 2]))
    require_rejection(encode, bytes(PREFIX + LIMIT) + bytes([1, 0, 1, 1]))
    require_rejection(encode, bytes(PREFIX + LIMIT) + bytes([81] * ROWS))


def archive_bound():
    # T2426's trimmed representation kept each occupied position as one byte.
    # Subtract only the common prefix. Treat every other byte as a possible
    # position, including row framing. This weakens the bound conservatively.
    records, native, trimmed, ef = 96, 232320, 230707, 228960
    assert records * NATIVE == native
    max_sum_counts = trimmed - records * PREFIX
    worst_width = [width(OFFSETS[k + 1] - 1) for k in range(LIMIT + 1)]
    # Find a short, independently checkable affine majorant. For every legal
    # k, 32 * bytes(k) <= slope * k + intercept. Sum before rounding down.
    candidates = []
    for slope in range(65):
        intercept = max(32 * size - slope * k for k, size in enumerate(worst_width))
        tail_cap = (slope * max_sum_counts + records * intercept) // 32
        candidates.append((tail_cap, slope, intercept))
    tail_cap, slope, intercept = min(candidates)
    assert all(32 * size <= slope * k + intercept for k, size in enumerate(worst_width))
    body_cap = records * PREFIX + tail_cap
    assert ef > body_cap
    return dict(records=records, native_bytes=native, trimmed_bytes=trimmed,
                ef_bytes=ef, max_total_positions=max_sum_counts,
                certificate=dict(denominator=32, slope=slope, intercept=intercept),
                ranked_body_bytes_upper_bound=body_cap,
                saved_vs_archived_ef_lower_bound=ef - body_cap)


def corpus_digest(records):
    h = sha256()
    for record in records:
        for value in record:
            h.update(len(value).to_bytes(4, 'big'))
            h.update(value)
    return h.hexdigest()


def fresh_records():
    records = []
    for i in range(96):
        msg = sha256(b'Sitoshi ML-DSA-44 ranked relay payment\x00' + i.to_bytes(4, 'big')).digest()
        with oqs.Signature(ALG) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
        records.append((pk, msg, sig))
    return records


def read_records(path):
    data = json.loads(path.read_text())
    if data['algorithm'] != ALG:
        raise ValueError('wrong corpus algorithm')
    records = [tuple(bytes.fromhex(row[key]) for key in ('pk', 'msg', 'sig')) for row in data['records']]
    if corpus_digest(records) != data['public_sha256']:
        raise ValueError('public corpus digest mismatch')
    return records


def timed_panels(verifier, records, bodies):
    def panel(mode):
        successes = 0
        for (pk, msg, sig), body in zip(records, bodies, strict=True):
            if mode == 'decode_and_compare':
                successes += decode(body) == sig
            elif mode == 'stock':
                successes += bool(verifier.verify(msg, sig, pk))
            else:
                successes += bool(verifier.verify(msg, decode(body), pk))
        assert successes == len(records)

    modes = ('decode_and_compare', 'stock', 'decode_and_stock')
    samples = {mode: [] for mode in modes}
    for mode in modes:
        panel(mode)
    for order in permutations(modes):
        for mode in order:
            start = thread_time_ns()
            panel(mode)
            samples[mode].append((thread_time_ns() - start) / len(records))
    return dict(raw_thread_ns_per_record=samples,
                median_thread_ns_per_record={k: median(v) for k, v in samples.items()},
                paired_median_added_ns=median(a - b for a, b in zip(samples['decode_and_stock'], samples['stock'])))


def main():
    parser = argparse.ArgumentParser()
    files = parser.add_mutually_exclusive_group()
    files.add_argument('--save-public', type=Path)
    files.add_argument('--replay', type=Path)
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    structural_checks()
    archive = archive_bound()
    records = read_records(args.replay) if args.replay else fresh_records()
    assert len(records) == len({pk for pk, _, _ in records}) == 96
    assert len({msg for _, msg, _ in records}) == len(records)
    assert all(len(pk) == 1312 and len(msg) == 32 for pk, msg, _ in records)
    bodies = [encode(sig) for _, _, sig in records]
    with oqs.Signature(ALG) as verifier:
        for i, ((pk, msg, sig), body) in enumerate(zip(records, bodies, strict=True)):
            restored = decode(body)
            assert restored == sig and verifier.verify(msg, restored, pk)
            assert not verifier.verify(records[(i + 1) % len(records)][1], restored, pk)
            alt = (int.from_bytes(body[PREFIX:], 'little') + 1) % OFFSETS[-1]
            changed = decode(body[:PREFIX] + alt.to_bytes(width(alt), 'little'))
            assert changed != restored and not verifier.verify(msg, changed, pk)
        timing = timed_panels(verifier, records, bodies)
    counts = [len(native_positions(sig)) for _, _, sig in records]
    ranked = sum(map(len, bodies))
    trimmed = sum(PREFIX + ROWS + k for k in counts)
    digest = corpus_digest(records)
    if args.save_public:
        public = [dict(pk=pk.hex(), msg=msg.hex(), sig=sig.hex()) for pk, msg, sig in records]
        with args.save_public.open('x') as out:
            json.dump(dict(algorithm=ALG, public_sha256=digest, records=public), out)
        assert read_records(args.save_public) == records
    print(json.dumps(dict(status='PASS', algorithm=ALG, archive_bound=archive,
                          public_sha256=digest, corpus='replay' if args.replay else 'fresh',
                          records=len(records), ranked_lengths=list(map(len, bodies)), hint_counts=counts,
                          native_bytes=NATIVE * len(records), trimmed_bytes=trimmed, ranked_bytes=ranked,
                          saved_vs_trimmed=trimmed - ranked, valid_reconstructions=len(records),
                          negative_verifications=2 * len(records), max_legal_body_bytes=PREFIX + width(OFFSETS[-1] - 1),
                          cpu=cpu, machine=platform.machine(), python=platform.python_version(),
                          liboqs=oqs.oqs_version(), timing=timing,
                          scope='Fresh or replayed software signatures over synthetic payment digests. Record bodies only. Warm CPython rank decoder with stock liboqs on one pinned Linux core. Archive result is a bound.'), sort_keys=True))


if __name__ == '__main__':
    main()
