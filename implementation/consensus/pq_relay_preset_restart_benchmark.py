"""Measure DEFLATE preset lifetime on signed PQ witness payloads.

Run without arguments to make a receipt. Use --replay to verify its fixtures,
wire sizes and wire hashes. CPU samples are observations from the first run.
"""
import argparse
import hashlib
import io
import json
import os
import platform
import random
import statistics
import tempfile
import time
import zlib
from pathlib import Path

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'pq_relay_preset_restart.json'
ALGORITHMS = ('Falcon-padded-512', 'MAYO-2')
GROUPS = (1, 4, 16)
MODES = ('raw', 'references', 'plain', 'preset')
CONFIGS = [('raw', 16), ('references', 16)] + [
    (mode, group) for mode in ('plain', 'preset') for group in GROUPS
]
ROUNDS = 9


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def payment_message(algorithm, role, index):
    label = f'Sitoshi/preset-restart/v1/{algorithm}/{role}/{index}'
    return hashlib.sha256(label.encode('ascii')).digest()


def make_fixture(algorithm):
    fixture = []
    for index in range(16):
        with oqs.Signature(algorithm) as signer:
            pk = signer.generate_keypair()
            payment = signer.sign(payment_message(algorithm, 'payment', index))
            row = {'key': pk.hex(), 'payment': payment.hex()}
            if index < 8:
                prior = signer.sign(payment_message(algorithm, 'retained', index))
                row['retained'] = prior.hex()
            fixture.append(row)
    return fixture


def open_fixture(algorithm, fixture):
    check(len(fixture) == 16, 'wrong payment count')
    bank, records = [], []
    with oqs.Signature(algorithm) as verifier:
        for index, row in enumerate(fixture):
            pk = bytes.fromhex(row['key'])
            sig = bytes.fromhex(row['payment'])
            check(len(pk) == verifier.details['length_public_key'], 'public key size')
            check(verifier.verify(payment_message(algorithm, 'payment', index), sig, pk), 'payment signature')
            records.append((sig, pk))
            check(('retained' in row) == (index < 8), 'retained inventory mismatch')
            if index < 8:
                prior = bytes.fromhex(row['retained'])
                check(verifier.verify(payment_message(algorithm, 'retained', index), prior, pk), 'retained signature')
                bank.append(pk)
    check(len({pk for _, pk in records}) == 16, 'fixture needs distinct payment keys')
    return tuple(bank), records


def compact(n):
    if 0 <= n < 253:
        return bytes([n])
    if n <= 65535 and n >= 253:
        return b'\xfd' + n.to_bytes(2, 'little')
    check(65536 <= n <= 0xffffffff, 'length outside benchmark format')
    return b'\xfe' + n.to_bytes(4, 'little')


def read_exact(stream, n):
    value = stream.read(n)
    check(len(value) == n, 'truncated field')
    return value


def read_size(stream):
    first = read_exact(stream, 1)[0]
    if first < 253:
        return first
    check(first in (253, 254), 'length outside benchmark format')
    n = int.from_bytes(read_exact(stream, 2 if first == 253 else 4), 'little')
    check(n >= (253 if first == 253 else 65536), 'noncanonical size')
    return n


def item(value):
    return compact(len(value)) + value


def witness(record, slots=None):
    sig, pk = record
    if slots is not None and pk in slots:
        key_field = bytes((0, slots[pk]))
    else:
        key_field = item(pk)
    return b'\x02' + item(sig) + key_field


def read_witness(stream, bank=None):
    check(read_exact(stream, 1) == b'\x02', 'item count')
    sig = read_exact(stream, read_size(stream))
    length = read_size(stream)
    if length:
        pk = read_exact(stream, length)
    else:
        check(bank is not None, 'unexpected key reference')
        slot = read_exact(stream, 1)[0]
        check(slot < len(bank), 'unknown key slot')
        pk = bank[slot]
    return sig, pk


def encode(records, mode, group, slots, preset):
    packet = bytearray([MODES.index(mode)])
    if mode in ('raw', 'references'):
        for record in records:
            packet.extend(witness(record, slots if mode == 'references' else None))
    else:
        packet.append(group)
        for start in range(0, len(records), group):
            raw = b''.join(witness(r) for r in records[start:start + group])
            options = {'zdict': preset} if mode == 'preset' else {}
            codec = zlib.compressobj(level=1, wbits=-15, **options)
            packet.extend(item(codec.compress(raw) + codec.flush()))
    return bytes(packet)


def decode(packet, count, bank, preset):
    stream = io.BytesIO(packet)
    code = read_exact(stream, 1)[0]
    check(code < len(MODES), 'unknown mode')
    mode = MODES[code]
    if mode in ('raw', 'references'):
        records = [read_witness(stream, bank if mode == 'references' else None) for _ in range(count)]
    else:
        group = read_exact(stream, 1)[0]
        check(group in GROUPS, 'unknown restart interval')
        records = []
        while len(records) < count:
            width = min(group, count - len(records))
            options = {'zdict': preset} if mode == 'preset' else {}
            codec = zlib.decompressobj(wbits=-15, **options)
            compressed = read_exact(stream, read_size(stream))
            raw = codec.decompress(compressed, width * 8192 + 1)
            check(len(raw) <= width * 8192 and codec.eof, 'incomplete or oversized group')
            check(not codec.unused_data and not codec.unconsumed_tail, 'extra compressed data')
            chunk = io.BytesIO(raw)
            records.extend(read_witness(chunk) for _ in range(width))
            check(not chunk.read(1), 'extra group bytes')
    check(not stream.read(1), 'extra reply bytes')
    return records


def inspect_panel(records, bank, measure):
    slots = {pk: index for index, pk in enumerate(bank)}
    preset = b''.join(bank)
    check(len(preset) <= 32768, 'preset exceeds DEFLATE window')
    original = b''.join(map(witness, records))
    wires, rows = {}, {}
    for mode, group in CONFIGS:
        name = mode if mode in ('raw', 'references') else f'{mode}_{group}'
        wire = encode(records, mode, group, slots, preset)
        recovered = decode(wire, len(records), bank, preset)
        check(recovered == records and b''.join(map(witness, recovered)) == original, 'witness mismatch')
        wires[name] = wire
        rows[name] = {'wire_B': len(wire), 'wire_sha256': digest(wire)}
    expected = sum(len(item(pk)) - 2 for _, pk in records if pk in slots)
    check(len(wires['raw']) - len(wires['references']) == expected, 'reference framing accounting')
    timings = {}
    if measure:
        rng = random.Random(2678)
        for _ in range(ROUNDS):
            schedule = CONFIGS.copy()
            rng.shuffle(schedule)
            for mode, group in schedule:
                name = mode if mode in ('raw', 'references') else f'{mode}_{group}'
                start = time.thread_time_ns()
                encoded = encode(records, mode, group, slots, preset)
                middle = time.thread_time_ns()
                decoded = decode(encoded, len(records), bank, preset)
                end = time.thread_time_ns()
                check(encoded == wires[name] and decoded == records, 'timed round trip')
                samples = timings.setdefault(name, {'encode_ns': [], 'decode_ns': []})
                samples['encode_ns'].append(middle - start)
                samples['decode_ns'].append(end - middle)
    identity = {'witness_stream_sha256': digest(original), 'preset_sha256': digest(preset),
                'preset_B': len(preset), 'reference_saving_B': expected, 'encodings': rows}
    return identity, timings


def run(fixtures, measure):
    evidence, times = {}, {}
    for algorithm in ALGORITHMS:
        bank, records = open_fixture(algorithm, fixtures[algorithm])
        orders = {'retained_first': records, 'retained_last': records[8:] + records[:8]}
        for order, panel in orders.items():
            name = f'{algorithm}/{order}'
            evidence[name], times[name] = inspect_panel(panel, bank, measure)
        for control in ('raw', 'references'):
            sizes = {evidence[f'{algorithm}/{order}']['encodings'][control]['wire_B'] for order in orders}
            check(len(sizes) == 1, 'reordering changed uncompressed control size')
    return evidence, times


def compact_report(receipt):
    report = {}
    for name, panel in receipt['evidence'].items():
        sizes = {key: row['wire_B'] for key, row in panel['encodings'].items()}
        best = min((f'preset_{g}' for g in GROUPS), key=lambda key: sizes[key])
        timing = receipt['thread_cpu'][name][best]['decode_ns']
        report[name] = {'raw_B': sizes['raw'], 'explicit_refs_B': sizes['references'],
                        'preset_B_by_group_1_4_16': [sizes[f'preset_{g}'] for g in GROUPS],
                        'plain_B_by_group_1_4_16': [sizes[f'plain_{g}'] for g in GROUPS],
                        'smallest_preset_mode': best,
                        'smallest_preset_minus_refs_B': sizes[best] - sizes['references'],
                        'archived_median_decode_ns_for_smallest_preset': statistics.median(timing)}
    return report


def verify_receipt(receipt):
    check(receipt['schema'] == 1 and set(receipt['fixtures']) == set(ALGORITHMS), 'fixture schema')
    check(receipt['zlib_runtime'] == zlib.ZLIB_RUNTIME_VERSION, 'exact wire replay requires archived zlib version')
    rebuilt, _ = run(receipt['fixtures'], False)
    check(rebuilt == receipt['evidence'], 'archived wire measurements differ')
    check(set(receipt['thread_cpu']) == set(rebuilt), 'timing panel set')
    for name, panel in rebuilt.items():
        samples = receipt['thread_cpu'][name]
        check(set(samples) == set(panel['encodings']), 'timing codec set')
        for pair in samples.values():
            check(set(pair) == {'encode_ns', 'decode_ns'}, 'timing fields')
            for values in pair.values():
                check(len(values) == ROUNDS and all(type(v) is int and v > 0 for v in values), 'timing samples')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    if args.replay:
        receipt = json.loads(DATA.read_text())
        verify_receipt(receipt)
    else:
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
        fixtures = {algorithm: make_fixture(algorithm) for algorithm in ALGORITHMS}
        evidence, times = run(fixtures, True)
        receipt = {'schema': 1, 'fixtures': fixtures, 'evidence': evidence, 'thread_cpu': times,
                   'cpu_pin': cpu, 'machine': platform.machine(), 'python': platform.python_version(),
                   'zlib_runtime': zlib.ZLIB_RUNTIME_VERSION, 'liboqs': oqs.oqs_version(),
                   'scope': 'Two-item witness payload experiment on synthetic signed digests. Both peers already hold the same ordered eight keys from verified prior witnesses. Wire bytes include mode, restart interval and group lengths where applicable. The requested count and order are shared. Warm thread CPU covers framing, codec creation, encode or decode. Index and preset preparation, signature verification, transaction envelopes, network transport and Core acceptance are excluded.'}
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, prefix='.preset-restart-', delete=False) as out:
            temporary = Path(out.name)
        try:
            temporary.write_text(json.dumps(receipt, sort_keys=True, indent=2) + '\n')
            verify_receipt(json.loads(temporary.read_text()))
            os.replace(temporary, DATA)
        finally:
            temporary.unlink(missing_ok=True)
    print(json.dumps({'status': 'replay_passed' if args.replay else 'passed',
                      'dataset': str(DATA.relative_to(ROOT)), 'panels': compact_report(receipt)}))


if __name__ == '__main__':
    main()
