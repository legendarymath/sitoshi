"""Benchmark the signature-field boundary of the proposed R6 interpreter."""
import hashlib
import json
import os
import platform
import random
import statistics
import sys
import tempfile
import time
from contextlib import ExitStack
from importlib import metadata
from pathlib import Path

import oqs


ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / 'benchmarks' / 'pq_signature_field_gate.json'
SCHEMES = [('Falcon-padded-512', 897, 666), ('ML-DSA-44', 1312, 2420)]
MESSAGES = 64
ROUNDS = 10


class FieldError(ValueError):
    pass


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def compact_size(n):
    if n < 253:
        return bytes([n])
    for tag, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([tag]) + n.to_bytes(width, 'little')
    raise ValueError('field too large')


def generic_field(frame):
    # The caller supplies exactly one encoded witness field, including its prefix.
    if not frame:
        raise FieldError('missing CompactSize')
    tag = frame[0]
    start = 1
    size = tag
    if tag >= 253:
        width, minimum = ((2, 253), (4, 65536), (8, 1 << 32))[tag - 253]
        start += width
        if len(frame) < start:
            raise FieldError('incomplete CompactSize')
        size = int.from_bytes(frame[1:start], 'little')
        if size < minimum:
            raise FieldError('nonminimal CompactSize')
    if len(frame) - start != size:
        raise FieldError('field boundary mismatch')
    return frame[start:]


def fixed_decoder(size):
    prefix = compact_size(size)
    start = len(prefix)
    wire_size = start + size

    def decode(frame):
        if len(frame) != wire_size or not frame.startswith(prefix):
            raise FieldError('incorrect signature field width or prefix')
        return frame[start:]

    return decode


def check_entry(entry, decode, verify):
    message, key, frame = entry
    signature = decode(frame)
    return verify(message, signature, key)


def boundary_controls(size, sample, fixed, verify):
    message, key, valid = sample
    payload = valid[len(compact_size(size)):]
    short = bytes(size - 1)
    long = bytes(size + 1)
    cases = {
        'missing_field': b'',
        'empty_field': bytes(1),
        'canonical_short_field': compact_size(len(short)) + short,
        'canonical_long_field': compact_size(len(long)) + long,
        'incomplete_prefix': bytes([253]),
        'nonminimal_prefix': bytes([254]) + size.to_bytes(4, 'little') + payload,
        'declared_width_missing_byte': valid[:-1],
        'surplus_byte_after_field': valid + bytes(1),
        'wrong_prefix_same_total_size': compact_size(size - 1) + payload,
    }
    calls = 0

    def counted(msg, sig, pk):
        nonlocal calls
        calls += 1
        return verify(msg, sig, pk)

    # These two fields are structurally valid and isolate the extra width rule.
    require(generic_field(cases['canonical_short_field']) == short, 'short structural control')
    require(generic_field(cases['canonical_long_field']) == long, 'long structural control')
    results = {}
    for label, frame in cases.items():
        before = calls
        try:
            check_entry((message, key, frame), fixed, counted)
        except FieldError:
            pass
        else:
            raise RuntimeError('field admitted: ' + label)
        results[label] = calls - before
        require(results[label] == 0, 'native dispatch: ' + label)
    require(check_entry(sample, fixed, counted) and calls == 1, 'valid width and signature')
    changed = bytes([message[0] ^ 1]) + message[1:]
    require(not check_entry((changed, key, valid), fixed, counted) and calls == 2,
            'correct-width changed-message control')
    return {'rejected_field_native_calls': results, 'valid_signature_native_calls': 1,
            'changed_message_native_calls': 1, 'changed_message_accepted': False}


def run_batch(entries, decode, verify, stage, width):
    repeats = 16 if stage == 'decode_only' else 1
    cpu_start = time.process_time_ns()
    start = time.perf_counter_ns()
    total = 0
    if stage == 'decode_only':
        for _ in range(repeats):
            for _, _, frame in entries:
                total += len(decode(frame))
        expected = width * repeats * len(entries)
    else:
        for entry in entries:
            total += bool(check_entry(entry, decode, verify))
        expected = len(entries)
    wall_ns = time.perf_counter_ns() - start
    cpu_ns = time.process_time_ns() - cpu_start
    require(total == expected, 'batch control failed: ' + stage)
    return {'fields': repeats * len(entries), 'wall_ns': wall_ns, 'cpu_ns': cpu_ns}


def measure(name, key_width, width):
    fixed = fixed_decoder(width)
    decoders = {'generic': generic_field, 'fixed': fixed}
    stages = ('decode_only', 'decode_and_verify')
    rows = []
    corpus = hashlib.sha256()
    with ExitStack() as stack:
        signers = [stack.enter_context(oqs.Signature(name)) for _ in range(4)]
        keys = [signer.generate_keypair() for signer in signers]
        require(all(len(key) == key_width for key in keys), 'unexpected key width')
        require(len(set(keys)) == len(keys), 'expected distinct public keys')
        verifier = stack.enter_context(oqs.Signature(name))
        verify = verifier.verify
        entries = []
        for i in range(MESSAGES):
            slot = i % len(keys)
            message = hashlib.sha256(f'Sitoshi/R6/field/{name}/{i}'.encode()).digest()
            signature = signers[slot].sign(message)
            require(len(signature) == width, 'unexpected native signing width')
            frame = compact_size(width) + signature
            require(generic_field(frame) == fixed(frame) == signature, 'decoder disagreement')
            entries.append((message, keys[slot], frame))
            corpus.update(message + keys[slot] + frame)
        require(len({entry[0] for entry in entries}) == MESSAGES, 'duplicate message')
        controls = boundary_controls(width, entries[0], fixed, verify)
        for stage in stages:
            for decoder in decoders.values():
                run_batch(entries, decoder, verify, stage, width)
        for r in range(ROUNDS):
            ordered = list(entries)
            random.Random(r).shuffle(ordered)
            order = ['generic', 'fixed'] if r % 2 == 0 else ['fixed', 'generic']
            for stage in stages:
                samples = {label: run_batch(ordered, decoders[label], verify, stage, width)
                           for label in order}
                rows.append({'round': r, 'stage': stage, 'order': order, 'samples': samples})
    summary = {}
    for stage in stages:
        samples = [row['samples'] for row in rows if row['stage'] == stage]
        summary[stage] = {}
        for clock in ('wall_ns', 'cpu_ns'):
            rates = {mode: [pair[mode][clock] / pair[mode]['fields'] for pair in samples]
                     for mode in decoders}
            differences = [b - a for a, b in zip(rates['generic'], rates['fixed'])]
            summary[stage][clock + '_per_field'] = {
                'generic_median': statistics.median(rates['generic']),
                'fixed_median': statistics.median(rates['fixed']),
                'paired_fixed_minus_generic_median': statistics.median(differences)}
    return {'algorithm': name, 'public_key_B': key_width, 'payload_B': width,
            'signature_field_B': len(entries[0][2]), 'distinct_keys': len(keys),
            'distinct_messages': len(entries), 'corpus_sha256': corpus.hexdigest(),
            'controls': controls, 'rounds': rows, 'summary': summary}


def main():
    data = {'schema_version': 1, 'python': sys.version, 'platform': platform.platform(),
            'timer': 'perf_counter_ns and process_time_ns',
            'scope': 'One isolated serialized Bitcoin witness field with its algorithm selected by the caller. Timings cover Python field decoding and, where labeled, native liboqs verification. Signing, transaction parsing, key resolution, sighash construction and Bitcoin Core validation are outside the timer.',
            'schemes': []}
    for package in ('liboqs-python', 'oqs'):
        try:
            data['python_distribution'] = {package: metadata.version(package)}
            break
        except metadata.PackageNotFoundError:
            continue
    version = getattr(oqs, 'oqs_version', None)
    if callable(version):
        data['liboqs_version'] = str(version())
    for spec in SCHEMES:
        row = measure(*spec)
        data['schemes'].append(row)
        print(row['algorithm'], json.dumps(row['summary']), flush=True)
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=OUTPUT.parent,
                                     prefix=OUTPUT.stem + '.', delete=False) as stream:
        tmp = Path(stream.name)
    try:
        tmp.write_text(json.dumps(data, indent=2, allow_nan=False) + '\n', encoding='utf-8')
        require(json.loads(tmp.read_text(encoding='utf-8')) == data, 'receipt round trip')
        os.replace(tmp, OUTPUT)
    finally:
        if tmp.exists():
            tmp.unlink()
    print('PASS', OUTPUT, flush=True)


if __name__ == '__main__':
    main()
