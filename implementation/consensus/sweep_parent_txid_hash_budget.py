"""Measure the funding-txid component of SIT-BIP-0103 enrollment on one CPU.

All layouts have the same stripped byte total and requested output count.
Inputs reference synthetic outpoints. No chain, wallet, or R9 admission result
is inferred. Timing includes Python iteration, hashlib, and digest comparison.
"""

import hashlib
import json
import os
from pathlib import Path
import platform
import random
import ssl
import statistics
import struct
import sys
import tempfile
import time


TOTAL_BYTES = 131072
REQUESTS = 1024
TRIALS = 15
SEED = 103622
ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sweep_parent_txid_hash_budget.json'
VERIFY = 'python3 implementation/consensus/sweep_parent_txid_hash_budget.py'
KEY = bytes.fromhex('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
P2TR = b'\x51\x20' + KEY
PAYMENT = struct.pack('<Q', 1000) + bytes([len(P2TR)]) + P2TR


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compact_count(value):
    if value < 253:
        return bytes([value])
    return b'\xfd' + struct.pack('<H', value)


def make_parent(size, ordinal, selected):
    prev_hash = hashlib.sha256(b'Sitoshi funding fixture/' + struct.pack('<I', ordinal)).digest()
    prefix = struct.pack('<iB', 2, 1) + prev_hash + struct.pack('<IBI', 0, 0, 0xffffffff)
    locktime = bytes(4)
    for payments in range(size // len(PAYMENT), selected - 1, -1):
        count = compact_count(payments + 1)
        # Last output has zero value and a short OP_RETURN data push.
        payload = size - len(prefix) - len(locktime) - len(count) - payments * len(PAYMENT) - 11
        if 0 <= payload <= 75:
            script = bytes([0x6a, payload]) + bytes(payload)
            tail = bytes(8) + bytes([len(script)]) + script
            return prefix + count + PAYMENT * payments + tail + locktime
    raise ValueError(('cannot construct parent', size, selected))


def inspect_parent(wire, selected):
    # Walk the serialized fixture independently of the size constructor.
    require(wire[:5] == bytes.fromhex('0200000001'), 'version or input count')
    require(wire[37:46] == bytes.fromhex('0000000000ffffffff'), 'fixture input')
    count = wire[46]
    pos = 47
    if count == 253:
        count = struct.unpack_from('<H', wire, pos)[0]
        pos += 2
        require(count >= 253, 'noncanonical output count')
    else:
        require(count < 253, 'unexpected output count width')
    require(count > selected, 'missing selected output or padding output')
    for index in range(count):
        value, length = struct.unpack_from('<QB', wire, pos)
        pos += 9
        script = wire[pos:pos + length]
        pos += length
        if index < count - 1:
            require(value == 1000 and script == P2TR, 'payment mismatch')
        else:
            require(value == 0 and len(script) >= 2 and script[0] == 0x6a, 'padding output')
            require(script[1] == len(script) - 2 and script[2:] == bytes(script[1]), 'padding push')
    require(wire[pos:] == bytes(4), 'trailing data or locktime')


def layout(parents, offset):
    nominal = TOTAL_BYTES // parents
    selected = REQUESTS // parents
    rows = []
    for i in range(parents):
        delta = offset if i % 2 else -offset
        size = nominal + delta
        wire = make_parent(size, i, selected)
        require(len(wire) == size, 'wire length')
        inspect_parent(wire, selected)
        first = hashlib.sha256(wire).digest()
        rows.append((wire, hashlib.sha256(first).digest()))
    require(sum(len(wire) for wire, _ in rows) == TOTAL_BYTES, 'byte budget')
    require(len({digest for _, digest in rows}) == parents, 'duplicate parent')
    require(selected * len(rows) == REQUESTS, 'requested output count')
    return rows


class DigestMismatch(ValueError):
    pass


def verify(rows, passes, sha=hashlib.sha256):
    for wire, expected in rows:
        for _ in range(passes):
            inner = sha(wire).digest()
            if sha(inner).digest() != expected:
                raise DigestMismatch('funding txid mismatch')


class HashMeter:
    def __init__(self):
        self.calls = 0
        self.input_bytes = [0, 0]
        self.padded_blocks = [0, 0]

    def __call__(self, data):
        stage = self.calls % 2
        if stage == 1:
            require(len(data) == 32, 'outer SHA-256 input width')
        self.calls += 1
        self.input_bytes[stage] += len(data)
        # Derived from observed input lengths, including SHA-256 padding.
        self.padded_blocks[stage] += (len(data) + 9 + 63) // 64
        return hashlib.sha256(data)


def controls(rows, passes):
    meter = HashMeter()
    verify(rows, passes, meter)
    require(meter.calls == 2 * passes * len(rows), 'hash invocation count')
    require(meter.input_bytes == [passes * TOTAL_BYTES, 32 * passes * len(rows)], 'hash byte accounting')
    damaged = list(rows)
    wire, expected = damaged[-1]
    damaged[-1] = (wire[:5] + bytes([wire[5] ^ 1]) + wire[6:], expected)
    try:
        verify(damaged, passes)
    except DigestMismatch:
        return {'sha256_calls': meter.calls, 'funding_body_bytes_hashed': meter.input_bytes[0],
                'intermediate_digest_bytes_hashed': meter.input_bytes[1],
                'sha256_blocks_from_observed_lengths': sum(meter.padded_blocks),
                'changed_last_parent_refused': True}
    raise ValueError('changed final outpoint accepted')


def save(result):
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent,
                                     prefix=DATASET.stem + '.', delete=False) as tmp:
        path = Path(tmp.name)
        try:
            json.dump(result, tmp, indent=2, allow_nan=False)
            tmp.write('\n')
            tmp.flush()
            os.fsync(tmp.fileno())
        except BaseException:
            path.unlink(missing_ok=True)
            raise
    try:
        os.replace(path, DATASET)
    finally:
        path.unlink(missing_ok=True)


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
    rng = random.Random(SEED)
    workloads = {}
    results = {}
    for parents in (1, 16, 256, 1024):
        # At equal total bytes, offsets 8 and 9 put the shorter parents
        # immediately on opposite sides of SHA-256's padding boundary.
        for offset in ((0,) if parents == 1 else (0, 8, 9)):
            key = f'{parents}_parents_offset_{offset}'
            rows = layout(parents, offset)
            workloads[key] = rows
            results[key] = {'parent_count': parents, 'requested_outputs_per_parent': REQUESTS // parents,
                            'body_lengths': sorted({len(wire) for wire, _ in rows}),
                            'fixture_id': hashlib.sha256(b''.join(txid for _, txid in rows)).hexdigest(),
                            'passes': {}}
            for passes in (1, 2):
                entry = controls(rows, passes)
                entry['thread_cpu_ns'] = []
                results[key]['passes'][passes] = entry
                verify(rows, passes)
        if parents > 1:
            near = results[f'{parents}_parents_offset_8']['passes'][1]
            across = results[f'{parents}_parents_offset_9']['passes'][1]
            require(near['sha256_blocks_from_observed_lengths'] - across['sha256_blocks_from_observed_lengths']
                    == parents // 2, 'padding boundary control')

    for trial in range(TRIALS):
        order = list(workloads)
        rng.shuffle(order)
        for position, key in enumerate(order):
            rows = workloads[key]
            for passes in ((1, 2) if (trial + position) % 2 == 0 else (2, 1)):
                start = time.thread_time_ns()
                verify(rows, passes)
                elapsed = time.thread_time_ns() - start
                require(elapsed > 0, 'timer resolution')
                results[key]['passes'][passes]['thread_cpu_ns'].append(elapsed)

    for row in results.values():
        for entry in row['passes'].values():
            require(len(entry['thread_cpu_ns']) == TRIALS, 'incomplete trial series')
            entry['median_thread_cpu_ns'] = statistics.median(entry['thread_cpu_ns'])

    record = {'result': 'PASS', 'verify_cmd': VERIFY, 'proposal': 'SIT-BIP-0103',
              'scope': 'Stripped synthetic funding transactions. Measures txid checks and Python loop cost. Excludes parsing, chain admission and R8/R9 equivalence.',
              'body_bytes_per_layout': TOTAL_BYTES, 'requested_outputs_per_layout': REQUESTS,
              'pinned_logical_cpu': cpu, 'machine': platform.machine(), 'python': sys.version,
              'openssl': ssl.OPENSSL_VERSION, 'hash_provider_module': hashlib.sha256.__module__,
              'trial_seed': SEED, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'workloads': results}
    save(record)
    print(json.dumps({'result': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)),
                      'aligned_median_thread_cpu_ns': {n: {p: results[f'{n}_parents_offset_0']['passes'][p]['median_thread_cpu_ns']
                                                          for p in (1, 2)} for n in (1, 16, 256, 1024)}}))


if __name__ == '__main__':
    main()
