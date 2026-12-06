"""Measure lossless relay of SLH-DSA-SHA2-128s signature sections.

The receiver already has the ordered public keys and payment digests in both
arms. A literal carries one complete XMSS signature record. A reference names
an earlier literal for the same public key and hypertree layer in this bundle.
No state survives the bundle. All reconstructed signatures go to stock liboqs.
"""

import hashlib
import json
import multiprocessing
import os
import platform
import random
import statistics
import struct
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import oqs


SIZES = (16, 64, 256, 1024)
ROUNDS = 6
N = 16
LAYERS = 7
PREFIX = N + 14 * (12 + 1) * N  # R and all FORS records
RECORD = (35 + 9) * N  # WOTS+ signature and XMSS authentication path
SIG_BYTES = PREFIX + LAYERS * RECORD
HEADER = struct.Struct('<4sH')
INDEX = struct.Struct('<H')
RAW = b'SHR0'
SHARED = b'SHR1'
TARGET = 50_000
DATASET = Path(__file__).resolve().parents[2] / 'benchmarks' / 'slh128s_batch_hypertree_sharing.json'


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def mechanism():
    names = sorted(oqs.get_enabled_sig_mechanisms())
    aliases = ('slhdsapuresha2128s', 'slhdsasha2128s', 'slhdsasha2128spure')
    def normalized(name):
        return ''.join(c for c in name.lower() if c.isalnum())
    candidates = [name for alias in aliases for name in names if normalized(name) == alias]
    if not candidates:
        nearby = [name for name in names if '128s' in normalized(name) and 'sha2' in normalized(name)]
        raise RuntimeError(f'Pure SLH-DSA-SHA2-128s unavailable. Enabled SHA2/128s names: {nearby!r}')
    method = candidates[0]
    with oqs.Signature(method) as signer:
        require(signer.details['length_public_key'] == 32, f'Unexpected public key length for {method}')
        require(signer.details['length_signature'] == SIG_BYTES == 7856, f'Unexpected signature geometry for {method}')
    return method, candidates


def payment_digest(pk, number):
    # Synthetic, distinct 32-byte messages. Sighash generation is outside timing.
    return hashlib.sha256(b'Sitoshi/SLH-relay-fixture/v1\0' + pk + struct.pack('<I', number)).digest()


def sign_chunk(job):
    method, mode, start, stop, shared_pk, shared_secret = job
    rows = []
    if mode == 'shared_key':
        with oqs.Signature(method, secret_key=shared_secret) as signer:
            for number in range(start, stop):
                msg = payment_digest(shared_pk, number)
                rows.append((shared_pk, msg, signer.sign(msg)))
    else:
        for number in range(start, stop):
            with oqs.Signature(method) as signer:
                pk = signer.generate_keypair()
                msg = payment_digest(pk, number)
                rows.append((pk, msg, signer.sign(msg)))
    return mode, start, rows


def fixtures(method, workers):
    with oqs.Signature(method) as signer:
        shared_pk = signer.generate_keypair()
        shared_secret = signer.export_secret_key()
    modes = ('shared_key', 'distinct_keys')
    rows = {mode: [] for mode in modes}
    jobs = [(method, mode, start, min(start + 16, max(SIZES)),
             shared_pk if mode == 'shared_key' else None,
             shared_secret if mode == 'shared_key' else None)
            for start in range(0, max(SIZES), 16) for mode in modes]
    with ProcessPoolExecutor(max_workers=workers, mp_context=multiprocessing.get_context('spawn')) as pool:
        for mode, start, chunk in pool.map(sign_chunk, jobs):
            require(len(rows[mode]) == start, 'Fixture order changed')
            rows[mode].extend(chunk)
    for mode, panel in rows.items():
        require(len(panel) == max(SIZES), 'Incomplete fixture')
        require(len({pk for pk, _, _ in panel}) == (1 if mode == modes[0] else len(panel)), 'Unexpected key reuse')
        require(len({msg for _, msg, _ in panel}) == len(panel), 'Repeated payment digest')
        require(all(len(pk) == 32 and len(sig) == SIG_BYTES for pk, _, sig in panel), 'Invalid fixture dimensions')
    return rows


def pack(rows):
    count = len(rows)
    plain = HEADER.pack(RAW, count) + b''.join(sig for _, _, sig in rows)
    packed = bytearray(HEADER.pack(SHARED, count))
    tables = {}
    hits = [0] * LAYERS
    for pk, _, sig in rows:
        packed.extend(sig[:PREFIX])
        flag_offset = len(packed)
        packed.append(0)
        for layer in range(LAYERS):
            start = PREFIX + layer * RECORD
            literal = sig[start:start + RECORD]
            table = tables.setdefault((pk, layer), {})
            ordinal = table.get(literal)
            if ordinal is None:
                table[literal] = len(table)
                packed.extend(literal)
            else:
                hits[layer] += 1
                packed[flag_offset] |= 1 << layer
                packed.extend(INDEX.pack(ordinal))
    require(len(packed) == len(plain) + count - sum(hits) * (RECORD - INDEX.size), 'Wire accounting mismatch')
    return plain, bytes(packed), hits


def decode(wire, keys):
    if len(wire) < HEADER.size:
        raise ValueError('Incomplete bundle header')
    kind, count = HEADER.unpack_from(wire)
    require(count == len(keys) and 0 < count <= max(SIZES), 'Unexpected bundle count')
    pos = HEADER.size
    if kind == RAW:
        require(len(wire) == pos + count * SIG_BYTES, 'Invalid raw bundle length')
        return [wire[i:i + SIG_BYTES] for i in range(pos, len(wire), SIG_BYTES)]
    require(kind == SHARED, 'Unknown signature bundle')
    tables = {}
    signatures = []
    for pk in keys:
        require(pos + PREFIX + 1 <= len(wire), 'Incomplete signature prefix')
        sig = bytearray(wire[pos:pos + PREFIX])
        flags = wire[pos + PREFIX]
        pos += PREFIX + 1
        require(flags < 1 << LAYERS, 'Unknown layer flag')
        for layer in range(LAYERS):
            table = tables.setdefault((pk, layer), [])
            if flags & (1 << layer):
                require(pos + INDEX.size <= len(wire), 'Incomplete reference')
                ordinal = INDEX.unpack_from(wire, pos)[0]
                pos += INDEX.size
                require(ordinal < len(table), 'Reference precedes its literal')
                record = table[ordinal]
            else:
                require(pos + RECORD <= len(wire), 'Incomplete XMSS record')
                record = wire[pos:pos + RECORD]
                pos += RECORD
                table.append(record)
            sig.extend(record)
        signatures.append(bytes(sig))
    require(pos == len(wire), 'Trailing bytes')
    return signatures


def codec_test():
    # Force literal, ordinal-zero, ordinal-one and independent-key cases even
    # when a freshly signed small panel happens to contain no repeated records.
    a, b = bytes(32), bytes([1]) * 32
    first = bytes(SIG_BYTES)
    second = bytes([2]) * SIG_BYTES
    rows = [(pk, b'', sig) for pk, sig in [(a, first), (a, second), (a, second), (a, first), (b, first)]]
    keys = [r[0] for r in rows]
    raw, packed, hits = pack(rows)
    require(hits == [2] * LAYERS, 'References crossed a key or layer boundary')
    for wire in (raw, packed):
        require(decode(wire, keys) == [r[2] for r in rows], 'Codec self-test failed')
        for malformed in (wire[:-1], wire + bytes(1)):
            try:
                decode(malformed, keys)
            except ValueError:
                continue
            raise ValueError('Decoder accepted incorrect length')


def panel_result(verifier, rows, mode):
    keys, messages, originals = zip(*rows)
    raw, packed, hits = pack(rows)
    if mode == 'distinct_keys':
        require(not any(hits), 'Independent key referenced another key')
    wires = {'raw': raw, 'shared_records': packed}
    for wire in wires.values():
        require(tuple(decode(wire, keys)) == originals, 'Decoded signature differs from signer output')
    require(not verifier.verify(messages[1], originals[0], keys[0]), 'Wrong payment digest verified')

    def check_bundle(arm):
        signatures = decode(wires[arm], keys)
        for pk, msg, sig in zip(keys, messages, signatures):
            require(verifier.verify(msg, sig, pk), 'Stock verification failed')

    for arm in wires:
        check_bundle(arm)
    orders = [('raw', 'shared_records'), ('shared_records', 'raw')] * (ROUNDS // 2)
    random.Random(len(rows)).shuffle(orders)
    samples = []
    for order in orders:
        cpu = {}
        for arm in order:
            start = time.thread_time_ns()
            check_bundle(arm)
            cpu[arm] = time.thread_time_ns() - start
        samples.append({'order': order, 'thread_cpu_ns': cpu})
    ratios = [s['thread_cpu_ns']['shared_records'] / s['thread_cpu_ns']['raw'] for s in samples]
    floor_bytes = HEADER.size + sum(len(sig[:PREFIX]) for sig in originals)
    return {'key_layout': mode, 'payments': len(rows), 'distinct_keys': len(set(keys)),
            'raw_bundle_bytes': len(raw), 'shared_bundle_bytes': len(packed),
            'saved_bytes': len(raw) - len(packed), 'references_by_layer_bottom_first': hits,
            'header_and_unmodified_R_FORS_bytes': floor_bytes,
            'shared_bundle_below_50000_bytes': len(packed) < TARGET,
            'raw_sha256': hashlib.sha256(raw).hexdigest(), 'shared_sha256': hashlib.sha256(packed).hexdigest(),
            'ordered_public_keys_and_messages_sha256': hashlib.sha256(b''.join(pk + msg for pk, msg in zip(keys, messages))).hexdigest(),
            'paired_samples': samples, 'median_paired_cpu_ratio': statistics.median(ratios),
            'median_bundle_cpu_ms': {arm: statistics.median(s['thread_cpu_ns'][arm] for s in samples) / 1e6 for arm in wires}}


def main():
    codec_test()
    method, aliases = mechanism()
    available = sorted(os.sched_getaffinity(0))
    workers = min(32, len(available))
    print(f'Using {method} with {workers} fixture workers', flush=True)
    rows = fixtures(method, workers)
    os.sched_setaffinity(0, {available[0]})
    try:
        with oqs.Signature(method) as verifier:
            panels = [panel_result(verifier, rows[mode][:size], mode) for size in SIZES for mode in rows]
            algorithm_version = str(verifier.details.get('version', 'unreported'))
    finally:
        os.sched_setaffinity(0, available)
    report = {'status': 'PASS', 'method': method, 'matching_enabled_methods': aliases,
              'algorithm_version': algorithm_version, 'machine': platform.machine(), 'kernel': platform.release(),
              'python': platform.python_version(), 'timing_cpu_id': available[0], 'fixture_workers': workers,
              'sizes_are_nested_prefixes': True, 'signature_bytes': SIG_BYTES, 'R_and_FORS_bytes': PREFIX,
              'xmss_record_bytes': RECORD, 'bundle_header_bytes': HEADER.size, 'panels': panels,
              'scope': 'Signature-section relay for synthetic payment digests and receiver-known ordered keys. Timings include in-memory decoding and stock liboqs verification. The byte floor applies only when R and FORS are transmitted verbatim. Bitcoin transaction framing, sighash calculation and block validation are outside this test.'}
    with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=DATASET.parent, delete=False) as out:
        temporary = Path(out.name)
    try:
        temporary.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
        os.replace(temporary, DATASET)
    finally:
        temporary.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': DATASET.name, 'method': method,
                      'panels': [{k: p[k] for k in ('key_layout', 'payments', 'shared_bundle_bytes', 'saved_bytes', 'median_bundle_cpu_ms')} for p in panels]}))


if __name__ == '__main__':
    main()
