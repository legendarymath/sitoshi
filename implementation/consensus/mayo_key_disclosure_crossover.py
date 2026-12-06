"""Measure public-key disclosure amortization on honest, signed operand streams.

Each frame starts with CompactSize(input count). Each input has two witness-style
items: a key operand and a stock signature. A literal key operand is 00 || pk.
A reference is 01 || uint8(first disclosure input index). The first four inputs
belong to four distinct signers in both layouts. Later inputs cycle over them.
This is an experimental field comparison inspired by SIT-BIP-0002 section 6.
It does not implement the proposed tapscript interpreter or a Bitcoin sighash.
"""

import hashlib
import io
import json
import os
import platform
import random
import statistics
import struct
import sys
import tempfile
import time
from contextlib import ExitStack
from pathlib import Path

import oqs


ALGORITHMS = ('MAYO-1', 'MAYO-2', 'ML-DSA-44', 'Falcon-padded-512')
LAYOUTS = ('disclose', 'reference')
KEYS = 4
MAX_USES = 64
TIMED_USES = (1, 4, 16, 64)
DATA = Path(__file__).resolve().parents[2] / 'benchmarks' / 'mayo_key_disclosure_crossover.json'


def compact(value):
    if 0 <= value < 253:
        return bytes([value])
    if 253 <= value <= 65535:
        return b'\xfd' + struct.pack('<H', value)
    raise ValueError('outside fixture CompactSize domain')


def take(stream, size):
    data = stream.read(size)
    if len(data) != size:
        raise ValueError('truncated frame')
    return data


def read_size(stream):
    first = take(stream, 1)[0]
    if first < 253:
        return first
    if first == 253:
        value = int.from_bytes(take(stream, 2), 'little')
        if value >= 253:
            return value
    raise ValueError('invalid size in fixture')


def item(data):
    return compact(len(data)) + data


def operand_pair(key_operand, signature):
    return b'\x02' + item(key_operand) + item(signature)


def digest(index):
    return hashlib.sha256(b'Sitoshi/MAYO-disclosure/payment-fixture/v1\x00' + struct.pack('<I', index)).digest()


def frame(records, uses):
    count = uses * KEYS
    return compact(count) + b''.join(records[:count])


def receive(wire, messages, verifier, pk_bytes, signature_bytes):
    stream = io.BytesIO(wire)
    if read_size(stream) != len(messages):
        raise ValueError('wrong input count')
    disclosed = {}
    for index, message in enumerate(messages):
        if take(stream, 1) != b'\x02':
            raise ValueError('wrong operand count')
        key_operand = take(stream, read_size(stream))
        if key_operand[:1] == b'\x00' and len(key_operand) == pk_bytes + 1:
            public_key = key_operand[1:]
            disclosed[index] = public_key
        elif key_operand[:1] == b'\x01' and len(key_operand) == 2 and key_operand[1] in disclosed:
            public_key = disclosed[key_operand[1]]
        else:
            raise ValueError('invalid literal or unresolved key reference')
        signature = take(stream, read_size(stream))
        if len(signature) != signature_bytes or not verifier.verify(message, signature, public_key):
            raise ValueError('invalid payment signature')
    if stream.read(1):
        raise ValueError('trailing frame bytes')


def expect_rejection(wire, messages, *args):
    try:
        receive(wire, messages, *args)
    except ValueError:
        return
    raise RuntimeError('receiver accepted a negative control')


def corpus(name, messages, verifier):
    with ExitStack() as stack:
        signers = [stack.enter_context(oqs.Signature(name)) for _ in range(KEYS)]
        keys = [signer.generate_keypair() for signer in signers]
        if len(set(keys)) != KEYS:
            raise RuntimeError('duplicate fixture key')
        sigs = [signers[i % KEYS].sign(msg) for i, msg in enumerate(messages)]
    pk_sizes = {len(key) for key in keys}
    sig_sizes = {len(sig) for sig in sigs}
    if len(pk_sizes) != 1 or len(sig_sizes) != 1:
        raise RuntimeError(f'{name} did not produce fixed-width records')
    pk_bytes, sig_bytes = pk_sizes.pop(), sig_sizes.pop()
    full, refs = [], []
    for index, signature in enumerate(sigs):
        slot = index % KEYS
        literal = operand_pair(b'\x00' + keys[slot], signature)
        full.append(literal)
        refs.append(literal if index < KEYS else operand_pair(bytes([1, slot]), signature))
    args = verifier, pk_bytes, sig_bytes
    # Full-size replay checks every generated signature under both lookup paths.
    for records in (full, refs):
        receive(frame(records, MAX_USES), messages, *args)
    control = frame(refs, 2)
    wrong_messages = [digest(len(messages)), *messages[1:2 * KEYS]]
    expect_rejection(control, wrong_messages, *args)
    wrong_refs = refs[:2 * KEYS]
    wrong_refs[KEYS] = operand_pair(bytes([1, 1]), sigs[KEYS])
    expect_rejection(frame(wrong_refs, 2), messages[:2 * KEYS], *args)
    expect_rejection(control[:-1], messages[:2 * KEYS], *args)
    expect_rejection(control + b'\x00', messages[:2 * KEYS], *args)
    return {'disclose': full, 'reference': refs}, args


def crossover(rows, layout, candidate, baseline):
    groups = {'smaller': [], 'equal': [], 'larger': []}
    for row in rows:
        sizes = row['operand_frame_bytes'][layout]
        delta = sizes[candidate] - sizes[baseline]
        outcome = 'smaller' if delta < 0 else 'larger' if delta > 0 else 'equal'
        groups[outcome].append(row['uses_per_key'])
    return groups


def cpu_model():
    for line in Path('/proc/cpuinfo').read_text().splitlines():
        label, _, value = line.partition(':')
        if label.strip() == 'model name':
            return value.strip()
    return platform.machine()


def measure():
    missing = set(ALGORITHMS) - set(oqs.get_enabled_sig_mechanisms())
    if missing:
        raise RuntimeError(f'missing liboqs algorithms: {sorted(missing)}')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    if os.sched_getaffinity(0) != {cpu}:
        raise RuntimeError('CPU pin failed')
    messages = [digest(i) for i in range(KEYS * MAX_USES)]
    cells = [(name, layout) for name in ALGORITHMS for layout in LAYOUTS]
    rows, timings, dimensions, corpus_hashes = [], [], {}, {}
    with ExitStack() as stack:
        records, args = {}, {}
        for name in ALGORITHMS:
            verifier = stack.enter_context(oqs.Signature(name))
            records[name], args[name] = corpus(name, messages, verifier)
            _, pk_bytes, sig_bytes = args[name]
            dimensions[name] = {'public_key_bytes': pk_bytes, 'signature_bytes': sig_bytes}
            corpus_hashes[name] = hashlib.sha256(frame(records[name]['disclose'], MAX_USES)).hexdigest()
        for uses in range(1, MAX_USES + 1):
            wires = {(name, layout): frame(records[name][layout], uses) for name, layout in cells}
            sizes = {layout: {name: len(wires[name, layout]) for name in ALGORITHMS} for layout in LAYOUTS}
            for name in ALGORITHMS:
                pk_len = dimensions[name]['public_key_bytes'] + 1
                item_delta = len(compact(pk_len)) + pk_len - 3
                if sizes['disclose'][name] - sizes['reference'][name] != KEYS * (uses - 1) * item_delta:
                    raise RuntimeError('serialized key substitution disagrees with field accounting')
            rows.append({'uses_per_key': uses, 'inputs': uses * KEYS, 'operand_frame_bytes': sizes})
            if uses not in TIMED_USES:
                continue
            subset = messages[:uses * KEYS]
            samples = {cell: [] for cell in cells}
            # Warm all eight paths, then give each path each order position once.
            order = cells.copy()
            random.Random(20261206 + uses).shuffle(order)
            for cell in order:
                receive(wires[cell], subset, *args[cell[0]])
            for shift in range(len(order)):
                for cell in order[shift:] + order[:shift]:
                    start = time.thread_time_ns()
                    receive(wires[cell], subset, *args[cell[0]])
                    samples[cell].append(time.thread_time_ns() - start)
            for (name, layout), values in samples.items():
                timings.append({'uses_per_key': uses, 'inputs': len(subset), 'algorithm': name,
                                'layout': layout, 'receiver_thread_ns': values,
                                'median_receiver_ms': statistics.median(values) / 1e6})
    comparisons = {layout: {name: crossover(rows, layout, 'MAYO-2', name)
                            for name in ALGORITHMS if name != 'MAYO-2'} for layout in LAYOUTS}
    return {'status': 'PASS', 'host_cpu': cpu_model(), 'logical_cpu': cpu,
            'python': sys.version.split()[0], 'liboqs': str(oqs.oqs_version()),
            'independent_keys_per_algorithm': KEYS, 'dimensions': dimensions,
            'full_disclosure_corpus_sha256': corpus_hashes, 'byte_panels': rows,
            'mayo2_vs_baseline_by_uses_per_key': comparisons, 'cpu_panels': timings,
            'scope': 'Fresh liboqs keys. Nested prefixes of signed fixture digests. Bytes cover the frame count and operand pairs. CPU covers Python parsing, key resolution and stock liboqs verification on one pinned thread. Bitcoin transaction framing, sighash, script execution, charged weight and network transport are outside the measurement.'}


def main():
    result = measure()
    payload = (json.dumps(result, indent=2, allow_nan=False) + '\n').encode()
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATA.parent, delete=False) as out:
        temporary = Path(out.name)
    try:
        temporary.write_bytes(payload)
        os.replace(temporary, DATA)
    finally:
        temporary.unlink(missing_ok=True)
    if DATA.read_bytes() != payload:
        raise RuntimeError('dataset readback mismatch')
    comparison = result['mayo2_vs_baseline_by_uses_per_key']
    print(json.dumps({'status': 'PASS', 'dataset': 'benchmarks/' + DATA.name,
                      'sha256': hashlib.sha256(payload).hexdigest(), 'dimensions': result['dimensions'],
                      'first_strict_mayo2_win_vs_mayo1': {
                          layout: min(comparison[layout]['MAYO-1']['smaller'], default=None) for layout in LAYOUTS},
                      'receiver_ms_at_64_uses': {layout: {p['algorithm']: p['median_receiver_ms'] for p in result['cpu_panels']
                          if p['uses_per_key'] == MAX_USES and p['layout'] == layout} for layout in LAYOUTS}}))


if __name__ == '__main__':
    main()
