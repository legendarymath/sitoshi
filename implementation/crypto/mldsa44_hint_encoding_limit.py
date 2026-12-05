"""Measure the byte limit of lossless ML-DSA-44 hint-only wire encodings.

The 2,336-byte prefix stays verbatim. The Bitcoin item boundary supplies the
length for free. The bound covers every syntactically valid hint tail. It is
not an entropy estimate for signatures produced by any particular signer.
"""

import bisect
import hashlib
import json
import math
import os
import platform
import random
import statistics
import time

import oqs


ALG = 'ML-DSA-44'
ROWS = 4
DEGREE = 256
SLOTS = ROWS * DEGREE
OMEGA = 80
PREFIX = 2336
TAIL = OMEGA + ROWS
NATIVE = PREFIX + TAIL
WEIGHT_START = [0]
for weight in range(OMEGA + 1):
    WEIGHT_START.append(WEIGHT_START[-1] + math.comb(SLOTS, weight))
PATTERNS = WEIGHT_START[-1]

# LENGTH_START[b] counts all byte strings strictly shorter than b bytes.
LENGTH_START = [0]
width = 0
while LENGTH_START[-1] < PATTERNS:
    LENGTH_START.append(LENGTH_START[-1] + 256 ** width)
    width += 1
MAX_TAIL = len(LENGTH_START) - 2


def native_positions(tail):
    if len(tail) != TAIL:
        raise ValueError('wrong native tail length')
    positions = []
    start = 0
    for row, end in enumerate(tail[OMEGA:]):
        if not start <= end <= OMEGA:
            raise ValueError('invalid cumulative hint count')
        indices = tail[start:end]
        if any(a >= b for a, b in zip(indices, indices[1:])):
            raise ValueError('unordered hint positions')
        positions.extend(row * DEGREE + j for j in indices)
        start = end
    if any(tail[start:OMEGA]):
        raise ValueError('nonzero native padding')
    return positions


def native_tail(positions):
    indices = bytes(x % DEGREE for x in positions)
    ends = bytes(bisect.bisect_left(positions, row * DEGREE) for row in range(1, ROWS + 1))
    return indices.ljust(OMEGA, b'\x00') + ends


def rank_wire(rank):
    if not 0 <= rank < PATTERNS:
        raise ValueError('rank outside hint domain')
    n = bisect.bisect_right(LENGTH_START, rank) - 1
    return (rank - LENGTH_START[n]).to_bytes(n, 'little')


def pack_tail(tail):
    pos = native_positions(tail)
    # Combinatorial number system, in colexicographic order within a weight.
    rank = WEIGHT_START[len(pos)] + sum(math.comb(x, i) for i, x in enumerate(pos, 1))
    return rank_wire(rank)


def unpack_tail(wire):
    n = len(wire)
    if n > MAX_TAIL:
        raise ValueError('oversize ranked tail')
    rank = LENGTH_START[n] + int.from_bytes(wire, 'little')
    if rank >= PATTERNS:
        raise ValueError('unused rank')
    k = bisect.bisect_right(WEIGHT_START, rank) - 1
    rank -= WEIGHT_START[k]
    pos = [0] * k
    top = SLOTS - 1
    for i in range(k, 0, -1):
        lo, hi = i - 1, top
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if math.comb(mid, i) <= rank:
                lo = mid
            else:
                hi = mid - 1
        pos[i - 1] = lo
        rank -= math.comb(lo, i)
        top = lo - 1
    assert rank == 0
    return native_tail(pos)


def restore(wire):
    if not PREFIX <= len(wire) <= PREFIX + MAX_TAIL:
        raise ValueError('ranked signature length')
    return wire[:PREFIX] + unpack_tail(wire[PREFIX:])


def must_reject(fn, value):
    try:
        fn(value)
    except ValueError:
        return
    raise AssertionError('accepted an invalid encoding')


def codec_checks():
    # Fewer than PATTERNS strings fit below MAX_TAIL. The implemented
    # injection attains MAX_TAIL, including the zero-length empty tail.
    assert LENGTH_START[MAX_TAIL] < PATTERNS <= LENGTH_START[MAX_TAIL + 1]
    for k in range(OMEGA + 1):
        for positions, rank in ((list(range(k)), WEIGHT_START[k]),
                                (list(range(SLOTS - k, SLOTS)), WEIGHT_START[k + 1] - 1)):
            tail = native_tail(positions)
            assert native_positions(tail) == positions
            assert pack_tail(tail) == rank_wire(rank)
            assert unpack_tail(rank_wire(rank)) == tail
    rng = random.Random(940)
    ranks = {0, PATTERNS - 1}
    for boundary in LENGTH_START + WEIGHT_START:
        ranks.update(r for r in (boundary - 1, boundary, boundary + 1) if 0 <= r < PATTERNS)
    ranks.update(rng.randrange(PATTERNS) for _ in range(256))
    for rank in ranks:
        wire = rank_wire(rank)
        assert pack_tail(unpack_tail(wire)) == wire
    must_reject(unpack_tail, bytes(MAX_TAIL + 1))
    if PATTERNS < LENGTH_START[MAX_TAIL + 1]:
        must_reject(unpack_tail, (PATTERNS - LENGTH_START[MAX_TAIL]).to_bytes(MAX_TAIL, 'little'))
    must_reject(pack_tail, bytes([1]) + bytes(TAIL - 1))
    must_reject(pack_tail, bytes(OMEGA) + bytes([2, 2, 2, 2]))
    must_reject(pack_tail, bytes(OMEGA) + bytes([1, 0, 0, 0]))
    return len(ranks)


def framed_size(payload):
    # All tested signatures use the three-byte Bitcoin CompactSize prefix.
    assert 253 <= len(payload) <= 65535
    return 3 + len(payload)


def summary(values):
    return {'min': min(values), 'median': statistics.median(values), 'max': max(values)}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    checked = codec_checks()
    fixtures = []
    with oqs.Signature(ALG) as verifier:
        for key_no in range(8):
            with oqs.Signature(ALG) as signer:
                pk = signer.generate_keypair()
                for msg_no in range(4):
                    msg = hashlib.sha256(b'Sitoshi/hint-limit/v1' + bytes([key_no, msg_no])).digest()
                    sig = signer.sign(msg)
                    assert len(sig) == NATIVE
                    wire = sig[:PREFIX] + pack_tail(sig[PREFIX:])
                    restored = restore(wire)
                    assert restored == sig and verifier.verify(msg, restored, pk)
                    assert not verifier.verify(msg + b'!', restored, pk)
                    fixtures.append((msg, pk, sig, wire))
        native_ns, ranked_ns, paired_ns = [], [], []
        rng = random.Random(941)
        for run in range(8):
            order = list(range(len(fixtures)))
            rng.shuffle(order)
            for idx in order:
                msg, pk, sig, wire = fixtures[idx]
                elapsed = {}
                for ranked in ((False, True) if (run + idx) % 2 == 0 else (True, False)):
                    start = time.thread_time_ns()
                    candidate = restore(wire) if ranked else sig
                    ok = verifier.verify(msg, candidate, pk)
                    elapsed[ranked] = time.thread_time_ns() - start
                    assert ok
                native_ns.append(elapsed[False])
                ranked_ns.append(elapsed[True])
                paired_ns.append(elapsed[True] - elapsed[False])
    print(json.dumps({
        'algorithm': ALG, 'machine': platform.machine(), 'cpu': cpu,
        'python': platform.python_version(), 'liboqs': oqs.oqs_version(),
        'syntactically_valid_hint_patterns': str(PATTERNS),
        'max_ranked_tail_bytes': MAX_TAIL,
        'minimum_worst_case_unframed_signature_bytes_fixed_prefix': PREFIX + MAX_TAIL,
        'turn_940_rice_unframed_cap_minus_optimum_bytes': 2392 - (PREFIX + MAX_TAIL),
        'synthetic_ranks_roundtripped': checked, 'real_signatures_roundtripped': len(fixtures),
        'native_item_bytes': summary([framed_size(f[2]) for f in fixtures]),
        'ranked_item_bytes': summary([framed_size(f[3]) for f in fixtures]),
        'paired_item_bytes_saved': summary([framed_size(f[2]) - framed_size(f[3]) for f in fixtures]),
        'pairs_timed': len(paired_ns), 'native_verify_thread_ns': summary(native_ns),
        'rank_decode_plus_verify_thread_ns': summary(ranked_ns),
        'paired_ranked_minus_native_thread_ns': summary(paired_ns)
    }, sort_keys=True))


if __name__ == '__main__':
    main()
