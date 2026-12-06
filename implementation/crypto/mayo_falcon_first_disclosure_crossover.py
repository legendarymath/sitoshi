"""Measure public-key disclosure and signature transport on matched liboqs fixtures.

Each frame carries a CompactSize key count, length-prefixed public keys, a
CompactSize payment count, then a key index and a length-prefixed signature
per payment. The receiver has the ordered payment digests and the mechanism.
This is an experimental transport accounting format, not a Bitcoin spend rule.
"""

import hashlib
import io
import json
import os
import platform
import statistics
import time
from contextlib import ExitStack

import oqs


SCHEMES = ('Falcon-padded-512', 'ML-DSA-44', 'MAYO-1', 'MAYO-2')
BASE = SCHEMES[0]
PAYMENTS = 32
KEY_COUNTS = (1, 2, 4, 8, 16, 32)
MESSAGES = tuple(hashlib.sha256(b'Sitoshi/public-disclosure-panel/v1\x00' + i.to_bytes(4, 'little')).digest() for i in range(PAYMENTS))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compact(n):
    if n < 0:
        raise ValueError('negative CompactSize')
    if n < 253:
        return bytes([n])
    for lead, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([lead]) + n.to_bytes(width, 'little')
    raise ValueError('CompactSize overflow')


def take(stream, size):
    value = stream.read(size)
    require(len(value) == size, 'truncated frame')
    return value


def read_count(stream):
    lead = take(stream, 1)[0]
    if lead < 253:
        return lead
    width = {253: 2, 254: 4, 255: 8}[lead]
    raw = take(stream, width)
    value = int.from_bytes(raw, 'little')
    require(compact(value) == bytes([lead]) + raw, 'noncanonical CompactSize')
    return value


def field(data):
    return compact(len(data)) + data


def make_frame(keys, records):
    out = bytearray(compact(len(keys)))
    for key in keys:
        out.extend(field(key))
    out.extend(compact(len(records)))
    for index, signature in records:
        out.extend(compact(index))
        out.extend(field(signature))
    return bytes(out)


def parse_frame(frame, n, pk_len, sig_max):
    stream = io.BytesIO(frame)
    key_count = read_count(stream)
    require(1 <= key_count <= n <= PAYMENTS, 'invalid key or payment count')
    keys = []
    for _ in range(key_count):
        require(read_count(stream) == pk_len, 'public-key length')
        keys.append(take(stream, pk_len))
    require(read_count(stream) == n, 'unexpected payment count')
    records = []
    for _ in range(n):
        index, size = read_count(stream), read_count(stream)
        require(index < key_count and 0 < size <= sig_max, 'signature field')
        records.append((index, take(stream, size)))
    require(stream.read(1) == b'', 'trailing bytes')
    return keys, records


def receive(verifier, frame, n, pk_len, sig_max):
    keys, records = parse_frame(frame, n, pk_len, sig_max)
    for msg, (index, sig) in zip(MESSAGES[:n], records, strict=True):
        require(verifier.verify(msg, sig, keys[index]), 'stock verification failed')


def fixtures(name):
    frames, prefixes = {}, []
    with ExitStack() as stack:
        signers = [stack.enter_context(oqs.Signature(name)) for _ in range(PAYMENTS)]
        keys = [s.generate_keypair() for s in signers]
        details = signers[0].details
        pk_len, sig_max = details['length_public_key'], details['length_signature']
        require(len(set(keys)) == PAYMENTS and all(len(k) == pk_len for k in keys), 'key generation')
        signatures = {}
        for k in KEY_COUNTS:
            records = []
            for i, msg in enumerate(MESSAGES):
                j = i % k
                if (j, i) not in signatures:
                    signatures[j, i] = signers[j].sign(msg)
                records.append((j, signatures[j, i]))
            frame = make_frame(keys[:k], records)
            decoded_keys, decoded_records = parse_frame(frame, PAYMENTS, pk_len, sig_max)
            require(decoded_keys == keys[:k] and decoded_records == records, 'round trip')
            frames[k] = frame
            if k == 1:
                prefixes = [make_frame(keys[:1], records[:n]) for n in range(1, PAYMENTS + 1)]
        sizes = [len(sig) for sig in signatures.values()]
    return frames, prefixes, (pk_len, sig_max), [min(sizes), max(sizes)]


def run():
    allowed = sorted(os.sched_getaffinity(0))
    cpu = allowed[-1]
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
    enabled = set(oqs.get_enabled_sig_mechanisms())
    require(set(SCHEMES) <= enabled, 'missing liboqs mechanisms: ' + str(sorted(set(SCHEMES) - enabled)))
    for n in (0, 1, 252, 253, 65535, 65536, 2**32, 2**64 - 1):
        require(read_count(io.BytesIO(compact(n))) == n, 'CompactSize boundary')

    data = {name: fixtures(name) for name in SCHEMES}
    with ExitStack() as stack:
        verifiers = {name: stack.enter_context(oqs.Signature(name)) for name in SCHEMES}
        for name in SCHEMES:
            frames, prefixes, bounds, _ = data[name]
            for n, frame in enumerate(prefixes, 1):
                receive(verifiers[name], frame, n, *bounds)
            for frame in frames.values():
                receive(verifiers[name], frame, PAYMENTS, *bounds)
            keys, records = parse_frame(frames[PAYMENTS], PAYMENTS, *bounds)
            require(not verifiers[name].verify(MESSAGES[1], records[0][1], keys[0]), 'changed digest accepted')
            require(not verifiers[name].verify(MESSAGES[0], records[0][1], keys[1]), 'changed key accepted')

        panel = {}
        for k in KEY_COUNTS:
            times = {name: [] for name in SCHEMES}
            rotations = [SCHEMES[i:] + SCHEMES[:i] for i in range(len(SCHEMES))]
            orders = rotations + [tuple(reversed(order)) for order in reversed(rotations)]
            for order in orders:
                for name in order:
                    frames, _, bounds, _ = data[name]
                    start = time.thread_time_ns()
                    receive(verifiers[name], frames[k], PAYMENTS, *bounds)
                    times[name].append(time.thread_time_ns() - start)
            panel[k] = {}
            for name in SCHEMES:
                frame = data[name][0][k]
                paired = [a / b for a, b in zip(times[name], times[BASE], strict=True)]
                panel[k][name] = {'frame_B': len(frame), 'delta_B_vs_falcon': len(frame) - len(data[BASE][0][k]), 'receiver_cpu_ms_median': statistics.median(times[name]) / 1e6, 'paired_cpu_ratio_vs_falcon': statistics.median(paired), 'thread_ns': times[name], 'frame_sha256': hashlib.sha256(frame).hexdigest()}

    comparison = {}
    for name in SCHEMES:
        frames, prefixes, bounds, actual_sizes = data[name]
        deltas = [len(frame) - len(base) for frame, base in zip(prefixes, data[BASE][1], strict=True)]
        smaller = [i for i, d in enumerate(deltas, 1) if d < 0]
        comparison[name] = {'public_key_B': bounds[0], 'observed_signature_B_min_max': actual_sizes, 'first_payment_frame_B': len(prefixes[0]), 'first_strictly_smaller_shared_key_prefix_vs_falcon': min(smaller, default=None), 'shared_key_prefix_deltas_B_in_order': deltas, 'all_fresh_frame_B': len(frames[PAYMENTS]), 'all_fresh_delta_B_vs_falcon': panel[PAYMENTS][name]['delta_B_vs_falcon']}
    print(json.dumps({'cpu': cpu, 'machine': platform.machine(), 'liboqs': oqs.oqs_version(), 'message_set_sha256': hashlib.sha256(b''.join(MESSAGES)).hexdigest(), 'panel_by_distinct_keys': panel}, sort_keys=True))
    print(json.dumps({'status': 'PASS', 'comparison': comparison, 'scope': 'Fresh signed fixtures. Counts include the key dictionary, indices, lengths and signatures. Timings include Python parsing, liboqs-python calls and stock verification. Transaction envelopes, sighash construction, device signing, consensus charges and network latency are outside the panel.'}, sort_keys=True))


if __name__ == '__main__':
    run()
