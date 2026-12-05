"""Benchmark exact recovery of the Hourglass R22 candidate's omission statistics.

Each observation is one bit: 1 for an omission and 0 for a qualifying canary.
The last short window ends at the active tip. The other short windows end at
its 2,015 predecessors. The caller supplies observations in active-chain order.
"""

import hashlib
import json
import os
import platform
import random
import statistics
import sys
import tempfile
import time
from collections import deque
from itertools import accumulate, product
from pathlib import Path


LONG = 2016
SHORT = 144
PREFIX = SHORT - 1
HISTORY = LONG + PREFIX
SEED = 402022
ROOT = Path(__file__).resolve().parents[2]


def pack(bits):
    """Pack chronologically, earliest observation in the most significant bit."""
    payload = bytearray((len(bits) + 7) // 8)
    for i, bit in enumerate(bits):
        if bit not in (0, 1):
            raise ValueError('invalid observation')
        payload[i // 8] |= bit << (7 - i % 8)
    return bytes(payload)


def unpack(payload, count):
    if len(payload) != (count + 7) // 8:
        raise ValueError('incorrect payload length')
    padding = (-count) % 8
    if padding and payload[-1] & ((1 << padding) - 1):
        raise ValueError('nonzero padding')
    return bytes((payload[i // 8] >> (7 - i % 8)) & 1 for i in range(count))


def rescan(history):
    """Independent oracle. Count each window by subtracting two prefix sums."""
    if len(history) != HISTORY:
        raise ValueError('incomplete history')
    totals = list(accumulate(history, initial=0))
    peak = max(totals[end] - totals[end - SHORT] for end in range(SHORT, HISTORY + 1))
    return totals[-1] - totals[PREFIX], peak


class RollingCounts:
    def __init__(self, history):
        if len(history) != HISTORY:
            raise ValueError('incomplete history')
        self.recent = deque(history[-LONG:])
        self.long_count = sum(self.recent)
        self.short_count = sum(history[:SHORT])
        self.index = 0
        self.peaks = deque()
        self.record_peak()
        for end in range(SHORT, HISTORY):
            self.index += 1
            self.short_count += history[end] - history[end - SHORT]
            self.record_peak()

    def record_peak(self):
        while self.peaks and self.peaks[0][0] <= self.index - LONG:
            self.peaks.popleft()
        while self.peaks and self.peaks[-1][1] <= self.short_count:
            self.peaks.pop()
        self.peaks.append((self.index, self.short_count))

    def append(self, bit):
        self.short_count += bit - self.recent[-SHORT]
        self.long_count += bit - self.recent.popleft()
        self.recent.append(bit)
        self.index += 1
        self.record_peak()
        return self.long_count, self.peaks[0][1]


def run_trace(method, history, incoming):
    if method == 'rolling':
        counter = RollingCounts(history)
        return [counter.append(bit) for bit in incoming]
    rows = []
    for bit in incoming:
        history = history[1:] + bytes((bit,))
        rows.append(rescan(history))
    return rows


def restore_controls():
    suffix = bytes(LONG)
    # Move the same 80 historical omissions to opposite ends of the prefix.
    early = bytes([1]) * 80 + bytes(PREFIX - 80) + suffix
    late = bytes(PREFIX - 80) + bytes([1]) * 80 + suffix
    assert early[-LONG:] == late[-LONG:]
    assert rescan(early) == rescan(late) == (0, 80)
    incoming = bytes(PREFIX)
    trajectories = []
    for history in (early, late):
        restored = unpack(pack(history), HISTORY)
        assert restored == history
        rows = run_trace('rolling', restored, incoming)
        assert rows == run_trace('rescan', history, incoming)
        trajectories.append([rescan(history)] + rows)
    a, b = trajectories
    first = next(i for i, (x, y) in enumerate(zip(a, b)) if x != y)
    assert first == 1 and (a[first], b[first]) == ((0, 79), (0, 80))
    assert (a[80], b[80]) == ((0, 0), (0, 63))
    assert a[PREFIX] == b[PREFIX] == (0, 0)

    # The very oldest bit can affect today's peak and expires on the next block.
    oldest = bytes([1]) + bytes(HISTORY - 1)
    assert rescan(oldest) == (0, 1) and RollingCounts(oldest).append(0) == (0, 0)
    # If the entire older prefix is unavailable, both endpoints are attainable.
    possible = [rescan(bytes([bit]) * PREFIX + suffix)[1] for bit in (0, 1)]
    assert possible == [0, PREFIX]
    # Conversely, a saturated observed window fixes the peak for every prefix.
    saturated = bytes([1]) * SHORT + bytes(LONG - SHORT)
    assert all(rescan(bytes([bit]) * PREFIX + saturated)[1] == SHORT for bit in (0, 1))
    # Enumerate completions of eight missing observations at the join.
    observed = bytes(PREFIX - 8)
    peaks = {rescan(observed + bytes(combo) + suffix)[1] for combo in product((0, 1), repeat=8)}
    assert peaks == set(range(9))
    payload = pack(late)
    for invalid in (payload[:-1], payload + bytes(1), payload[:-1] + bytes([payload[-1] | 1])):
        try:
            unpack(invalid, HISTORY)
        except ValueError:
            continue
        raise AssertionError('accepted invalid checkpoint')
    return {
        'fields_in_each_pair': ['current_long_count', 'maximum_short_count'],
        'at_restart': [a[0], b[0]],
        'first_different_update': first,
        'at_first_difference': [a[first], b[first]],
        'after_80_clean_blocks': [a[80], b[80]],
        'after_prefix_expires': [a[PREFIX], b[PREFIX]],
        'possible_peak_with_clean_suffix_and_missing_prefix': possible,
        'r20_observation_bytes': len(pack(suffix)),
        'r22_observation_bytes': len(payload),
        'extra_packed_bytes': len(payload) - len(pack(suffix)),
    }


def time_replay():
    rng = random.Random(SEED)
    history = bytes(rng.randrange(10) == 0 for _ in range(HISTORY))
    incoming = bytes(rng.randrange(10) == 0 for _ in range(2304))
    # This trace outlasts every short window present at startup.
    assert len(incoming) > HISTORY
    expected = run_trace('rescan', history, incoming)
    assert run_trace('rolling', history, incoming) == expected
    durations = {'rescan': [], 'rolling': []}
    for repetition in range(6):
        methods = ('rescan', 'rolling') if repetition % 2 == 0 else ('rolling', 'rescan')
        for method in methods:
            start = time.perf_counter_ns()
            actual = run_trace(method, history, incoming)
            elapsed = time.perf_counter_ns() - start
            assert actual == expected
            durations[method].append(elapsed)
    return {
        'seed': SEED,
        'updates': len(incoming),
        'trace_sha256': hashlib.sha256(history + incoming).hexdigest(),
        'replay_ns': durations,
        'median_ns_per_update_including_initialization': {
            name: statistics.median(samples) / len(incoming) for name, samples in durations.items()
        },
    }


def main():
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    result = {
        'schema': 1,
        'proposal': 'sit-bip-0401-exposed-key-rate-limit',
        'rule': 'R22 candidate, current tip included in the peak window',
        'long_window_blocks': LONG,
        'short_window_blocks': SHORT,
        'history_blocks': HISTORY,
        'restore': restore_controls(),
        'timing': time_replay(),
        'python': sys.version,
        'platform': platform.platform(),
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'scope': 'Synthetic active-chain omission bits. Payload sizes cover observations only and exclude block anchors and authentication. Both replay timings include initialization and result collection in Python. The comparison measures counts and peak expiry. It does not estimate loss, qualify a depth table or establish that the packed format is minimal.',
    }
    target = ROOT / 'benchmarks/hourglass_r22_wallet_checkpoint.json'
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=target.parent, delete=False) as out:
        json.dump(result, out, indent=2, allow_nan=False)
        out.write('\n')
        temporary = Path(out.name)
    try:
        assert json.loads(temporary.read_text(encoding='utf-8'))['timing'] == result['timing']
        os.replace(temporary, target)
    finally:
        temporary.unlink(missing_ok=True)
    print(json.dumps(result, sort_keys=True))
    print('PASS', target.relative_to(ROOT))


if __name__ == '__main__':
    main()
