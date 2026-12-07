"""Lossless relay comparison for independently keyed ML-DSA-44 payments."""
import hashlib
import itertools
import json
import math
import os
import random
import statistics
import time
from bisect import bisect_right

import oqs


ALG = 'ML-DSA-44'
PK = 1312
SIG = 2420
OMEGA = 80
POLYS = 4
U = 1024
PREFIX = SIG - OMEGA - POLYS
MODES = ('stock', 'colex', 'elias_fano')


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def byte_width(bits):
    return (bits + 7) // 8


def ef_bits(h, k):
    if h == 0:
        return 0
    return (U - 1) // (1 << k) + h + k * h


# Both peers derive the split from the count, including the tie break.
SPLIT = tuple(min(range(11), key=lambda k: ef_bits(h, k)) for h in range(OMEGA + 1))
RANK_WIDTH = tuple(byte_width((math.comb(U, h) - 1).bit_length()) for h in range(OMEGA + 1))
# Give the colex decoder warm lookup tables for its binary searches.
CHOOSE = tuple(tuple(math.comb(x, j) for x in range(U)) for j in range(OMEGA + 1))


def positions(tail):
    require(len(tail) == OMEGA + POLYS, 'stock tail length')
    out = []
    start = 0
    for poly, end in enumerate(tail[OMEGA:]):
        require(start <= end <= OMEGA, 'stock polynomial endpoint')
        row = tail[start:end]
        require(all(a < b for a, b in zip(row, row[1:])), 'stock position order')
        out.extend(256 * poly + x for x in row)
        start = end
    require(not any(tail[start:OMEGA]), 'stock padding')
    return out


def stock_tail(pos):
    require(len(pos) <= OMEGA, 'hint count')
    data = bytearray(OMEGA + POLYS)
    counts = [0] * POLYS
    prev = -1
    for i, x in enumerate(pos):
        require(prev < x < U, 'position range or order')
        data[i] = x & 255
        counts[x >> 8] += 1
        prev = x
    data[OMEGA:] = bytes(itertools.accumulate(counts))
    return bytes(data)


def encode_hint(mode, pos):
    h = len(pos)
    if mode == 'colex':
        rank = sum(CHOOSE[j][x] for j, x in enumerate(pos, 1))
        return bytes([h]) + rank.to_bytes(RANK_WIDTH[h], 'little')
    require(mode == 'elias_fano', 'encoder mode')
    if not h:
        return b'\x00'
    k = SPLIT[h]
    high_width = ((U - 1) >> k) + h
    mask = (1 << k) - 1
    word = 0
    for i, x in enumerate(pos):
        word |= 1 << ((x >> k) + i)
        word |= (x & mask) << (high_width + k * i)
    return bytes([h]) + word.to_bytes(byte_width(ef_bits(h, k)), 'little')


def decode_hint(mode, src):
    require(src and src[0] <= OMEGA, 'encoded count')
    h = src[0]
    word = int.from_bytes(src[1:], 'little')
    if mode == 'colex':
        require(len(src) == 1 + RANK_WIDTH[h] and word < math.comb(U, h), 'rank extent')
        pos = [0] * h
        end = U
        for j in range(h, 0, -1):
            col = CHOOSE[j]
            x = bisect_right(col, word, j - 1, end) - 1
            pos[j - 1] = x
            word -= col[x]
            end = x
        require(word == 0, 'rank residue')
        return stock_tail(pos)
    require(mode == 'elias_fano', 'decoder mode')
    k = SPLIT[h]
    bits = ef_bits(h, k)
    require(len(src) == 1 + byte_width(bits) and word.bit_length() <= bits, 'EF extent')
    if not h:
        return stock_tail([])
    high_width = ((U - 1) >> k) + h
    high = word & ((1 << high_width) - 1)
    low = word >> high_width
    require(high.bit_count() == h, 'EF high count')
    mask = (1 << k) - 1
    pos = []
    for i in range(h):
        bit = high & -high
        quotient = bit.bit_length() - 1 - i
        pos.append((quotient << k) | (low & mask))
        low >>= k
        high ^= bit
    return stock_tail(pos)


def field(blob):
    require(253 <= len(blob) <= 65535, 'fixture CompactSize range')
    return b'\xfd' + len(blob).to_bytes(2, 'little') + blob


def take(frame, off):
    require(off + 3 <= len(frame) and frame[off] == 253, 'field prefix')
    n = int.from_bytes(frame[off + 1:off + 3], 'little')
    start = off + 3
    require(253 <= n and start + n <= len(frame), 'field extent')
    return frame[start:start + n], start + n


def make_frame(mode, rows):
    out = bytearray([MODES.index(mode)])
    for _, pk, sig in rows:
        body = sig
        if mode != 'stock':
            body = sig[:PREFIX] + encode_hint(mode, positions(sig[PREFIX:]))
        out.extend(field(pk))
        out.extend(field(body))
    return bytes(out)


def receive(verifier, frame, messages):
    require(frame and frame[0] < len(MODES), 'frame mode')
    mode = MODES[frame[0]]
    off = 1
    recovered = []
    for msg in messages:
        pk, off = take(frame, off)
        body, off = take(frame, off)
        require(len(pk) == PK and len(body) > PREFIX, 'authorization dimensions')
        sig = body if mode == 'stock' else body[:PREFIX] + decode_hint(mode, body[PREFIX:])
        require(len(sig) == SIG and verifier.verify(msg, sig, pk), 'stock signature verification')
        recovered.append((pk, sig))
    require(off == len(frame), 'trailing frame data')
    return recovered


def self_test():
    rng = random.Random(2792)
    for h in range(OMEGA + 1):
        # At fixed weight the encoded length is independent of the positions.
        ef_bytes = 1 + byte_width(ef_bits(h, SPLIT[h]))
        require(ef_bytes <= OMEGA + POLYS, 'EF can expand a legal stock tail')
        for pos in (list(range(h)), list(range(U - h, U)), sorted(rng.sample(range(U), h))):
            tail = stock_tail(pos)
            require(positions(tail) == pos, 'stock round trip')
            for mode in MODES[1:]:
                encoded = encode_hint(mode, pos)
                require(decode_hint(mode, encoded) == tail, 'compressed round trip')
    return max(1 + byte_width(ef_bits(h, SPLIT[h])) for h in range(OMEGA + 1))


def fresh_rows():
    rows = []
    for i in range(64):
        msg = hashlib.sha256(b'Sitoshi/MLDSA44/hint-receiver/' + i.to_bytes(4, 'big')).digest()
        with oqs.Signature(ALG) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
        require((len(pk), len(sig)) == (PK, SIG), 'liboqs profile')
        rows.append((msg, pk, sig))
    require(len({pk for _, pk, _ in rows}) == len(rows), 'independent key fixture')
    return rows


def panel(rows, verifier):
    frames = {mode: make_frame(mode, rows) for mode in MODES}
    messages = [msg for msg, _, _ in rows]
    expected = [(pk, sig) for _, pk, sig in rows]
    for frame in frames.values():
        require(receive(verifier, frame, messages) == expected, 'warm exact replay')
    timings = {mode: [] for mode in MODES}
    for order in list(itertools.permutations(MODES)) * 2:
        for mode in order:
            start = time.thread_time_ns()
            result = receive(verifier, frames[mode], messages)
            elapsed = time.thread_time_ns() - start
            require(result == expected, 'timed exact replay')
            timings[mode].append(elapsed)
    def differences(a, b):
        return [x - y for x, y in zip(timings[a], timings[b])]
    return {'wallets': len(rows), 'stock_frame_sha256': hashlib.sha256(frames['stock']).hexdigest(),
            'frame_B': {mode: len(frame) for mode, frame in frames.items()},
            'receiver_cpu_ns': timings,
            'median_extra_cpu_vs_stock_ns': {m: statistics.median(differences(m, 'stock')) for m in MODES[1:]},
            'median_EF_minus_colex_ns': statistics.median(differences('elias_fano', 'colex')),
            'EF_minus_colex_B': len(frames['elias_fano']) - len(frames['colex'])}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    max_tail = self_test()
    rows = fresh_rows()
    with oqs.Signature(ALG) as verifier:
        panels = [panel(rows[:n], verifier) for n in (1, 4, 16, 64)]
    print(json.dumps({'algorithm': ALG, 'cpu': cpu, 'maximum_EF_tail_B_over_all_legal_counts': max_tail,
                      'panels': panels, 'scope': 'Fresh independent keys, synthetic 32-byte payment digests, nested widths. Timings include frame parsing, signature recovery and stock verification with warm tables. Colex is this file\'s reference implementation. Ordered messages and wallet count are supplied to the receiver. These are relay bytes and host thread CPU.'}))


if __name__ == '__main__':
    main()
