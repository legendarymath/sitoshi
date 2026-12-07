"""Measure homogeneous PQ witness replies on a cold receiver with no key inventory."""

import hashlib
import io
import json
import os
import platform
import random
import statistics
import struct
import tempfile
import time
from pathlib import Path

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'qruov_shared_key_relay_frontier.json'
BASELINES = ('MAYO-2', 'Falcon-padded-512')
WIDTH = 64
ROUNDS = 7


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compact(value):
    if 0 <= value < 253:
        return bytes([value])
    for tag, size in ((253, 2), (254, 4), (255, 8)):
        if 0 <= value < 1 << (8 * size):
            return bytes([tag]) + value.to_bytes(size, 'little')
    raise ValueError('length outside CompactSize range')


def take(stream, size):
    value = stream.read(size)
    require(len(value) == size, 'truncated reply')
    return value


def read_size(stream):
    prefix = take(stream, 1)[0]
    if prefix < 253:
        return prefix
    size = {253: 2, 254: 4, 255: 8}[prefix]
    value = int.from_bytes(take(stream, size), 'little')
    require(value >= {253: 253, 254: 65536, 255: 2**32}[prefix], 'noncanonical length')
    return value


def item(value):
    return compact(len(value)) + value


def witness(key, signature):
    return b'\x02' + item(key) + item(signature)


def expand_shared(frame, expected_count, key_size, sig_max):
    stream = io.BytesIO(frame)
    count = read_size(stream)
    require(1 <= count == expected_count <= WIDTH, 'wrong payment count')
    require(read_size(stream) == key_size, 'wrong public key size')
    key = take(stream, key_size)
    witnesses = []
    signatures = []
    for _ in range(count):
        length = read_size(stream)
        require(0 < length <= sig_max, 'signature length outside algorithm bounds')
        sig = take(stream, length)
        signatures.append(sig)
        witnesses.append(witness(key, sig))
    require(stream.read(1) == b'', 'trailing reply data')
    return compact(count) + b''.join(witnesses), key, signatures


def check_codec():
    for size in (0, 1, 252, 253, 65535, 65536, 2**32 - 1, 2**32):
        require(read_size(io.BytesIO(compact(size))) == size, 'CompactSize boundary')
    frame = b'\x01\x01k\x01s'
    require(expand_shared(frame, 1, 1, 1)[0] == b'\x01\x02\x01k\x01s', 'wire fixture')
    for bad in (frame[:-1], frame + b'x', b'\xfd\x01\x00' + frame[1:]):
        try:
            expand_shared(bad, 1, 1, 1)
        except ValueError:
            continue
        raise ValueError('codec accepted invalid fixture')


def select_algorithms():
    enabled = set(oqs.get_enabled_sig_mechanisms())
    require(set(BASELINES) <= enabled, 'missing MAYO-2 or padded Falcon baseline')
    candidates = []
    for name in sorted(enabled):
        normalized = ''.join(c for c in name.lower() if c.isalnum())
        if 'qruov' not in normalized:
            continue
        with oqs.Signature(name) as algorithm:
            details = algorithm.details
            if details['claimed_nist_level'] == 1:
                candidates.append({'name': name, 'public_key_B': details['length_public_key'],
                                   'max_signature_B': details['length_signature']})
    require(candidates, 'no enabled QR-UOV with claimed_nist_level 1')
    by_key = min(candidates, key=lambda r: (r['public_key_B'], r['max_signature_B'], r['name']))
    by_sig = min(candidates, key=lambda r: (r['max_signature_B'], r['public_key_B'], r['name']))
    selected = list(dict.fromkeys([*BASELINES, by_key['name'], by_sig['name']]))
    return selected, candidates


def payment_messages():
    # Synthetic payment identifiers. Every scheme signs the same ordered messages.
    return [hashlib.sha256(b'Sitoshi/relay/qruov/v1\x00' + struct.pack('<I', i)).digest()
            for i in range(WIDTH)]


def measure_frames(name, messages):
    with oqs.Signature(name) as signer:
        key = signer.generate_keypair()
        signatures = [signer.sign(message) for message in messages]
        key_size = signer.details['length_public_key']
        sig_max = signer.details['length_signature']
    require(len(key) == key_size, 'generated key length disagrees with liboqs')
    raw_items = [witness(key, signature) for signature in signatures]
    signature_items = [item(signature) for signature in signatures]
    rows = []
    for count in range(1, WIDTH + 1):
        full = compact(count) + b''.join(raw_items[:count])
        shared = compact(count) + item(key) + b''.join(signature_items[:count])
        expanded, decoded_key, decoded_sigs = expand_shared(shared, count, key_size, sig_max)
        require(expanded == full, f'{name} reconstruction at width {count}')
        rows.append({'payments': count, 'full_reply_B': len(full), 'shared_reply_B': len(shared)})
    require(decoded_key == key and decoded_sigs == signatures, 'final receiver corpus differs')
    result = {'public_key_B': len(key), 'signature_B': list(map(len, signatures)), 'widths': rows,
              'full_64_sha256': hashlib.sha256(full).hexdigest(),
              'shared_64_sha256': hashlib.sha256(shared).hexdigest(), 'verify_64_thread_ns': []}
    return result, (decoded_key, decoded_sigs)


def verify_all(verifier, messages, corpus):
    key, signatures = corpus
    for message, signature in zip(messages, signatures, strict=True):
        require(verifier.verify(message, signature, key), 'stock verification failed')


def crossings(rows, baseline, field):
    differences = [a[field] - b[field] for a, b in zip(rows, baseline, strict=True)]
    wins = [i for i, delta in enumerate(differences, 1) if delta < 0]
    return {'first_strictly_smaller_width': wins[0] if wins else None,
            'all_strictly_smaller_widths': wins, 'candidate_minus_baseline_at_64_B': differences[-1]}


def publish(report):
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=DATA.parent, delete=False) as temp:
        path = Path(temp.name)
    try:
        path.write_text(json.dumps(report, indent=2, allow_nan=False) + '\n', encoding='utf-8')
        require(json.loads(path.read_text(encoding='utf-8')) == report, 'dataset round trip')
        os.replace(path, DATA)
    finally:
        path.unlink(missing_ok=True)


def main():
    check_codec()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'affinity not set')
    names, catalogue = select_algorithms()
    messages = payment_messages()
    rows = {}
    corpora = {}
    for name in names:
        rows[name], corpora[name] = measure_frames(name, messages)
    from contextlib import ExitStack
    orders = []
    rng = random.Random(2683)
    with ExitStack() as stack:
        verifiers = {name: stack.enter_context(oqs.Signature(name)) for name in names}
        for name in names:
            verify_all(verifiers[name], messages, corpora[name])
            key, sigs = corpora[name]
            require(not verifiers[name].verify(messages[1], sigs[0], key), 'changed payment accepted')
        for _ in range(ROUNDS):
            order = list(names)
            rng.shuffle(order)
            orders.append(order)
            for name in order:
                start = time.thread_time_ns()
                verify_all(verifiers[name], messages, corpora[name])
                elapsed = time.thread_time_ns() - start
                require(elapsed > 0, 'empty timing interval')
                rows[name]['verify_64_thread_ns'].append(elapsed)
    for row in rows.values():
        row['median_verify_64_thread_ns'] = statistics.median(row['verify_64_thread_ns'])
    comparisons = {}
    for name in names:
        if name in BASELINES:
            continue
        comparisons[name] = {base: {field: crossings(rows[name]['widths'], rows[base]['widths'], field)
                                    for field in ('full_reply_B', 'shared_reply_B')}
                             for base in BASELINES}
    report = {'status': 'passed', 'liboqs': oqs.oqs_version(), 'architecture': platform.machine(),
              'logical_cpu': cpu, 'selection_catalogue': catalogue, 'round_orders': orders,
              'payment_digest_stream_sha256': hashlib.sha256(b''.join(messages)).hexdigest(),
              'algorithms': rows, 'comparisons': comparisons,
              'scope': 'Detached witness items for ordered payments sharing one key. Full reply encodes count and two-item stacks. Shared reply encodes count, one length-prefixed key and length-prefixed signatures in payment order. Both endpoints know the algorithm and requested order. Transport headers, transaction bodies and script/control items are excluded. CPU covers warm stock liboqs verification through Python, after frame expansion. One fresh random key per algorithm. No Bitcoin consensus acceptance, security estimate or T-005 timing ratio is inferred.'}
    publish(report)
    summary = {name: {base: {field: {k: v for k, v in result.items() if k != 'all_strictly_smaller_widths'}
                                 for field, result in fields.items()} for base, fields in baselines.items()}
               for name, baselines in comparisons.items()}
    print(json.dumps({'status': 'passed', 'dataset': str(DATA.relative_to(ROOT)), 'comparisons': summary,
                      'median_verify_64_thread_ns': {n: rows[n]['median_verify_64_thread_ns'] for n in names}}))


if __name__ == '__main__':
    main()
