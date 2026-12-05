"""Measure lossless SLH-DSA-SHA2-128s signature transport on a Linux host.

Keys, messages and their input order are supplied by the caller. Both wire
formats use a one-byte mode and a two-byte little-endian signature count.
The grouped control requires a wallet able to sign a fresh group digest.
This experiment measures neither complete transactions nor STARK proofs.
"""

import hashlib
import importlib.metadata
import json
import multiprocessing
import os
import platform
import statistics
import tempfile
import time
from pathlib import Path

import oqs


SIZES = (16, 64, 256, 1024)
MAX_COUNT = max(SIZES)
N = 16
LAYERS = 7
HEIGHT = 9
WOTS_BYTES = 35 * N
PREFIX = N + 14 * (12 + 1) * N  # R and the entire FORS signature
WIDTHS = (WOTS_BYTES,) + (N,) * HEIGHT
WIDTHS = WIDTHS * LAYERS
MASK_BYTES = (len(WIDTHS) + 7) // 8
SIG_BYTES = PREFIX + sum(WIDTHS)
DATASET = 'benchmarks/slh_batch_subtree_dictionary.json'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def algorithm():
    for name in oqs.get_enabled_sig_mechanisms():
        normalized = ''.join(c for c in name.lower() if c.isalnum())
        if normalized in {'slhdsasha2128s', 'slhdsapuresha2128s'}:
            return name
    raise RuntimeError('pure SLH-DSA-SHA2-128s is missing from liboqs')


def input_message(index):
    return hashlib.sha256(b'Sitoshi/SLH/input/v1\x00' + index.to_bytes(4, 'little')).digest()


def group_message(public_key, messages):
    digest = hashlib.sha256(b'Sitoshi/SLH/group/v1\x00' + public_key + len(messages).to_bytes(4, 'little'))
    for message in messages:
        digest.update(message)
    return digest.digest()


def generate_chunk(job):
    name, secret, start, stop = job
    rows = []
    with oqs.Signature(name, secret_key=secret) as shared:
        for i in range(start, stop):
            message = input_message(i)
            with oqs.Signature(name) as other:
                key = other.generate_keypair()
                independent_sig = other.sign(message)
            rows.append((shared.sign(message), key, independent_sig))
    return rows


def header(mode, count):
    require(1 <= count <= MAX_COUNT, 'signature count outside fixture bounds')
    return bytes([mode]) + count.to_bytes(2, 'little')


def plain(signatures):
    require(all(len(s) == SIG_BYTES for s in signatures), 'unexpected signature length')
    return header(0, len(signatures)) + b''.join(signatures)


def pack(signatures):
    count = len(signatures)
    out = bytearray(header(1, count))
    tables = [{} for _ in WIDTHS]
    hits = [0] * len(WIDTHS)
    ref_bytes = 1 if count <= 256 else 2
    for index, sig in enumerate(signatures):
        require(len(sig) == SIG_BYTES, 'unexpected signature length')
        out.extend(sig[:PREFIX])
        mask = 0
        data = bytearray()
        pos = PREFIX
        for slot, width in enumerate(WIDTHS):
            field = sig[pos:pos + width]
            pos += width
            first = tables[slot].get(field)
            if first is None:
                tables[slot][field] = index
                data.extend(field)
            else:
                mask |= 1 << slot
                hits[slot] += 1
                data.extend(first.to_bytes(ref_bytes, 'little'))
        out.extend(mask.to_bytes(MASK_BYTES, 'little'))
        out.extend(data)
    return bytes(out), hits


def unpack(wire, expected_count):
    require(len(wire) >= 3, 'short header')
    mode = wire[0]
    count = int.from_bytes(wire[1:3], 'little')
    require(count == expected_count and 1 <= count <= MAX_COUNT, 'wrong count')
    if mode == 0:
        require(len(wire) == 3 + count * SIG_BYTES, 'wrong plain length')
        return [wire[p:p + SIG_BYTES] for p in range(3, len(wire), SIG_BYTES)]
    require(mode == 1, 'unknown encoding')
    ref_bytes = 1 if count <= 256 else 2
    pos = 3
    result = []

    def take(length):
        nonlocal pos
        end = pos + length
        require(end <= len(wire), 'truncated encoding')
        part = wire[pos:end]
        pos = end
        return part

    for index in range(count):
        sig = bytearray(take(PREFIX))
        mask = int.from_bytes(take(MASK_BYTES), 'little')
        require(mask >> len(WIDTHS) == 0, 'nonzero reserved mask bits')
        for slot, width in enumerate(WIDTHS):
            if mask & (1 << slot):
                source = int.from_bytes(take(ref_bytes), 'little')
                require(source < index, 'reference must point to an earlier signature')
                offset = len(sig)
                sig.extend(result[source][offset:offset + width])
            else:
                sig.extend(take(width))
        result.append(bytes(sig))
    require(pos == len(wire), 'trailing data')
    return result


def malformed_controls(packed, count):
    first_mask = 3 + PREFIX
    forward = bytearray(packed)
    forward[first_mask] |= 1
    reserved = bytearray(packed)
    reserved[first_mask + MASK_BYTES - 1] |= 128
    cases = {'short': packed[:-1], 'trailing': packed + b'\x00', 'forward': bytes(forward), 'reserved': bytes(reserved), 'mode': b'\xff' + packed[1:]}
    for label, wire in cases.items():
        try:
            unpack(wire, count)
        except ValueError:
            continue
        raise AssertionError('decoder accepted ' + label)


def verify_bundle(verifier, wire, keys, messages):
    signatures = unpack(wire, len(messages))
    for i, sig in enumerate(signatures):
        require(verifier.verify(messages[i], sig, keys[i]), 'signature verification failed')


def timed(call):
    start = time.perf_counter_ns()
    call()
    return time.perf_counter_ns() - start


def benchmark(verifier, signatures, keys, messages):
    count = len(messages)
    raw = plain(signatures)
    packed, hits = pack(signatures)
    require(unpack(raw, count) == signatures, 'plain round trip failed')
    require(unpack(packed, count) == signatures, 'packed round trip failed')
    ref_bytes = 1 if count <= 256 else 2
    removed = sum(hit * (width - ref_bytes) for hit, width in zip(hits, WIDTHS))
    require(len(raw) - len(packed) == removed - count * MASK_BYTES, 'byte accounting mismatch')
    malformed_controls(packed, count)
    require(not verifier.verify(messages[1], signatures[0], keys[0]), 'signature accepted for a different input')
    damaged = bytearray(packed)
    damaged[3] ^= 1  # first randomizer, preserved literally by the codec
    require(not verifier.verify(messages[0], unpack(bytes(damaged), count)[0], keys[0]), 'changed randomizer accepted')
    wires = {'plain': raw, 'packed': packed}
    samples = {mode: [] for mode in wires}
    for wire in wires.values():
        verify_bundle(verifier, wire, keys, messages)
    for r in range(4):
        for mode in (('plain', 'packed') if r % 2 == 0 else ('packed', 'plain')):
            samples[mode].append(timed(lambda: verify_bundle(verifier, wires[mode], keys, messages)))
    return {'inputs': count, 'distinct_keys': len(set(keys)), 'plain_bytes': len(raw), 'packed_bytes': len(packed), 'saved_bytes_signed': len(raw) - len(packed), 'mask_bytes_per_input': MASK_BYTES, 'bytes_per_reference': ref_bytes, 'wots_hits_by_layer': hits[::HEIGHT + 1], 'auth_node_hits_by_layer': [sum(hits[i + 1:i + HEIGHT + 1]) for i in range(0, len(hits), HEIGHT + 1)], 'decode_and_verify_ns': samples, 'median_decode_and_verify_ns': {k: statistics.median(v) for k, v in samples.items()}, 'packed_sha256': hashlib.sha256(packed).hexdigest()}


def grouped_control(verifier, signer, key, messages):
    wire = plain([signer.sign(group_message(key, messages))])

    def verify_group():
        sig = unpack(wire, 1)[0]
        require(verifier.verify(group_message(key, messages), sig, key), 'group signature verification failed')

    verify_group()
    require(not verifier.verify(group_message(key, list(reversed(messages))), wire[3:], key), 'reordered group accepted')
    times = [timed(verify_group) for _ in range(4)]
    return {'inputs': len(messages), 'signature_count': 1, 'wire_bytes': len(wire), 'hash_decode_and_verify_ns': times, 'median_ns': statistics.median(times)}


def cpu_model():
    for line in Path('/proc/cpuinfo').read_text().splitlines():
        if line.startswith('model name'):
            return line.partition(':')[2].strip()
    return platform.machine()


def main():
    name = algorithm()
    allowed = sorted(os.sched_getaffinity(0))
    workers = min(16, len(allowed))
    require(SIG_BYTES == 7856, 'parameter layout error')
    with oqs.Signature(name) as signer:
        shared_key = signer.generate_keypair()
        secret = signer.export_secret_key()
        jobs = [(name, secret, start, min(start + 16, MAX_COUNT)) for start in range(0, MAX_COUNT, 16)]
        with multiprocessing.get_context('spawn').Pool(workers) as pool:
            rows = [row for chunk in pool.map(generate_chunk, jobs, chunksize=1) for row in chunk]
        shared_sigs, distinct_keys, distinct_sigs = map(list, zip(*rows))
        require(len(rows) == MAX_COUNT and len(set(distinct_keys + [shared_key])) == MAX_COUNT + 1, 'invalid key layout')
        require(all(len(k) == 32 for k in distinct_keys + [shared_key]), 'unexpected public key length')
        messages = [input_message(i) for i in range(MAX_COUNT)]
        require(len(set(messages)) == MAX_COUNT, 'duplicate input message')
        measured = []
        grouped = []
        verify_cpu = allowed[0]
        os.sched_setaffinity(0, {verify_cpu})
        try:
            with oqs.Signature(name) as verifier:
                for count in SIZES:
                    for layout, sigs, keys in [('shared', shared_sigs, [shared_key] * count), ('independent', distinct_sigs, distinct_keys[:count])]:
                        row = benchmark(verifier, sigs[:count], keys, messages[:count])
                        measured.append(dict(layout=layout, **row))
                    grouped.append(grouped_control(verifier, signer, shared_key, messages[:count]))
        finally:
            os.sched_setaffinity(0, set(allowed))
    result = {'status': 'PASS', 'algorithm': name, 'oqs_c_version': oqs.oqs_version(), 'oqs_python_version': importlib.metadata.version('liboqs-python'), 'cpu_model': cpu_model(), 'verify_cpu': verify_cpu, 'fixture_signing_workers': workers, 'clock': 'perf_counter_ns', 'timing_scope': 'warm in-memory bundle decode and all individual liboqs checks, alternating order, four samples per encoding', 'scope': 'Signature transport with externally supplied enrolled keys, input order and 32-byte messages. The encoder selects the first equal field at each slot. Decoder equality is checked byte for byte. Wire canonicality and Bitcoin consensus integration are outside this experiment.', 'group_scope': 'One owner signs one ordered digest over all input messages. This models the shared-authorization choice in SIT-BIP-0102 using SLH-DSA and a fixture digest. Enrollment, tree openings, transaction framing and work debits are excluded.', 'sizes_reuse_prefixes_of_same_corpus': True, 'signature_bytes': SIG_BYTES, 'rows': measured, 'grouped_control': grouped}
    dst = Path(__file__).resolve().parents[2] / DATASET
    payload = (json.dumps(result, sort_keys=True, indent=2) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=dst.parent, prefix='.slh-batch-', delete=False) as temp:
        temp.write(payload)
        temp_name = temp.name
    os.replace(temp_name, dst)
    print(json.dumps({'status': 'PASS', 'dataset': DATASET, 'sha256': hashlib.sha256(payload).hexdigest(), 'signature_bytes_saved_by_layout_and_count': {layout: {r['inputs']: r['saved_bytes_signed'] for r in measured if r['layout'] == layout} for layout in ('shared', 'independent')}, 'grouped_wire_bytes': [g['wire_bytes'] for g in grouped], 'verify_cpu': verify_cpu}))


if __name__ == '__main__':
    main()
