"""Measure lossless SLH-DSA-SHA2-128s signature relay across payment inputs.

Run from the repository root. Packets contain signatures in input order. Keys,
messages and Bitcoin transaction framing are external to all three encodings.
The component codec is experimental relay software. Consensus still receives
ordinary signatures. No persistent key dictionary or signer cooperation is used.
"""
import argparse
import base64
import hashlib
import itertools
import json
import os
import platform
import statistics
import sys
import tempfile
import time
import zlib
from pathlib import Path

import oqs

DATA = Path('benchmarks/slh128s_cross_payment_hypertree_relay.json')
MAGIC = b'SHR1'
RAW, COLUMNS, DEFLATE = range(3)
METHODS = ('raw', 'hypertree', 'deflate')
CASES = ('shared', 'mixed', 'independent')
# FIPS 205 SHA2-128s: R, 14 FORS trees (secret plus 12 siblings),
# then seven XMSS signatures (35 WOTS+ elements and nine auth nodes).
PREFIX = 16 + 14 * (1 + 12) * 16
WIDTHS = ((35 * 16,) + (16,) * 9) * 7
SIZE = PREFIX + sum(WIDTHS)
COLMAP = (len(WIDTHS) + 7) // 8


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def message(i):
    return hashlib.sha256(b'Sitoshi/SLH/payment-relay/v1' + i.to_bytes(4, 'big')).digest()


def header(mode, n):
    return MAGIC + bytes((mode, n))


def encode(sigs):
    n = len(sigs)
    check(1 <= n <= 64 and all(len(s) == SIZE for s in sigs), 'signature dimensions')
    plain = b''.join(sigs)
    raw = header(RAW, n) + plain
    payload = bytearray(b''.join(s[:PREFIX] for s in sigs))
    selected = 0
    offset = PREFIX
    for col, width in enumerate(WIDTHS):
        values = [s[offset:offset + width] for s in sigs]
        offset += width
        first = {}
        flags = 0
        packed = bytearray()
        for row, value in enumerate(values):
            if value in first:
                flags |= 1 << row
                packed.append(first[value])
            else:
                first[value] = row
                packed.extend(value)
        flag_size = (n + 7) // 8
        if flag_size + len(packed) < n * width:
            selected |= 1 << col
            payload.extend(flags.to_bytes(flag_size, 'little'))
            payload.extend(packed)
        else:
            payload.extend(b''.join(values))
    candidate = header(COLUMNS, n) + selected.to_bytes(COLMAP, 'little') + payload
    return {'raw': raw, 'hypertree': candidate if len(candidate) < len(raw) else raw,
            'deflate': header(DEFLATE, n) + zlib.compress(plain, level=6)}


class Reader:
    def __init__(self, packet):
        self.packet = packet
        self.pos = 0

    def take(self, size):
        end = self.pos + size
        check(end <= len(self.packet), 'short packet')
        result = self.packet[self.pos:end]
        self.pos = end
        return result


def decode(packet):
    reader = Reader(packet)
    check(reader.take(4) == MAGIC, 'magic')
    mode, n = reader.take(2)
    check(1 <= n <= 64, 'batch size')
    if mode == RAW:
        sigs = [reader.take(SIZE) for _ in range(n)]
    elif mode == DEFLATE:
        stream = zlib.decompressobj()
        plain = stream.decompress(reader.take(len(packet) - reader.pos), n * SIZE + 1)
        check(stream.eof and not stream.unused_data and not stream.unconsumed_tail, 'deflate framing')
        check(len(plain) == n * SIZE, 'deflate output size')
        sigs = [plain[i:i + SIZE] for i in range(0, len(plain), SIZE)]
    elif mode == COLUMNS:
        selected = int.from_bytes(reader.take(COLMAP), 'little')
        check(selected >> len(WIDTHS) == 0, 'unused column bits')
        rows = [bytearray(reader.take(PREFIX)) for _ in range(n)]
        for col, width in enumerate(WIDTHS):
            flags = 0
            if selected & (1 << col):
                flags = int.from_bytes(reader.take((n + 7) // 8), 'little')
                check(flags >> n == 0, 'unused row bits')
            values = []
            for row in range(n):
                if flags & (1 << row):
                    source = reader.take(1)[0]
                    check(source < row, 'reference must point to an earlier input')
                    value = values[source]
                else:
                    value = reader.take(width)
                values.append(value)
                rows[row].extend(value)
        sigs = [bytes(row) for row in rows]
    else:
        raise ValueError('unknown encoding')
    check(reader.pos == len(packet), 'trailing bytes')
    return sigs


def codec_controls():
    check((PREFIX, len(WIDTHS), SIZE) == (2928, 70, 7856), 'layout')
    # Force the reference path even when a real independent-key batch uses raw.
    item = bytes(range(256)) * 30 + bytes(range(176))
    packets = encode([item, item])
    check(packets['hypertree'][4] == COLUMNS, 'reference control did not select columns')
    for packet in packets.values():
        check(decode(packet) == [item, item], 'control round trip')
        for invalid in (packet[:-1], packet + b'x'):
            try:
                decode(invalid)
            except (ValueError, zlib.error):
                continue
            raise ValueError('invalid framing accepted')
    # In column zero, row 1 references row 0 after the bitmap and first literal.
    broken = bytearray(packets['hypertree'])
    broken[6 + COLMAP + 2 * PREFIX + 1 + WIDTHS[0]] = 1
    try:
        decode(bytes(broken))
    except ValueError as exc:
        check(str(exc) == 'reference must point to an earlier input', 'wrong failure')
    else:
        raise ValueError('self-reference accepted')


def fixture(pk, sig):
    check(len(pk) == 32 and len(sig) == SIZE, 'liboqs wire size')
    return [pk.hex(), base64.b64encode(sig).decode('ascii')]


def make_fixtures(name):
    with oqs.Signature(name) as origin:
        shared_pk = origin.generate_keypair()
        backup = origin.export_secret_key()
    shared = []
    for start in (0, 32):
        with oqs.Signature(name, secret_key=backup) as wallet:
            for i in range(start, start + 32):
                shared.append(fixture(shared_pk, wallet.sign(message(i))))
    independent = []
    for i in range(64):
        with oqs.Signature(name) as wallet:
            pk = wallet.generate_keypair()
            independent.append(fixture(pk, wallet.sign(message(i))))
    return {'shared': shared, 'independent': independent}


def unpack(fixtures, verifier):
    result = {}
    for group in ('shared', 'independent'):
        rows = [(bytes.fromhex(k), base64.b64decode(s, validate=True)) for k, s in fixtures[group]]
        check(len(rows) == 64, 'fixture count')
        for i, (pk, sig) in enumerate(rows):
            check(len(pk) == 32 and len(sig) == SIZE, 'fixture width')
            check(verifier.verify(message(i), sig, pk), 'fixture signature')
            check(not verifier.verify(message(i + 1), sig, pk), 'wrong payment accepted')
        result[group] = rows
    shared_keys = {pk for pk, _ in result['shared']}
    independent_keys = {pk for pk, _ in result['independent']}
    check(len(shared_keys) == 1 and len(independent_keys) == 64, 'key multiplicity')
    check(shared_keys.isdisjoint(independent_keys), 'overlapping key groups')
    return result


def packet_evidence(packets):
    raw_size = len(packets['raw'])
    return {method: {'packet_B': len(p), 'saved_vs_raw_B': raw_size - len(p),
                     'wire_mode': p[4], 'sha256': digest(p)} for method, p in packets.items()}


def verify_batch(verifier, messages, keys, signatures):
    for msg, pk, sig in zip(messages, keys, signatures, strict=True):
        check(verifier.verify(msg, sig, pk), 'decoded payment signature')


def timings(verifier, packets, messages, keys):
    samples = []
    for order in itertools.permutations(METHODS):
        ns = {}
        for method in order:
            start = time.thread_time_ns()
            verify_batch(verifier, messages, keys, decode(packets[method]))
            ns[method] = time.thread_time_ns() - start
        samples.append({'order': list(order), 'batch_thread_ns': ns})
    return samples


def summarize(samples, n):
    check([r['order'] for r in samples] == [list(v) for v in itertools.permutations(METHODS)], 'timing orders')
    times = [r['batch_thread_ns'] for r in samples]
    check(all(set(row) == set(METHODS) and all(isinstance(v, int) and v > 0 for v in row.values()) for row in times), 'timing samples')
    return {m: {'median_decode_verify_us_per_payment': statistics.median(r[m] for r in times) / (1000 * n),
                'paired_median_over_raw': statistics.median(r[m] / r['raw'] for r in times)} for m in METHODS}


def evaluate(doc, replay):
    with oqs.Signature(doc['mechanism']) as verifier:
        rows = unpack(doc['public_fixtures'], verifier)
        for n in (16, 64):
            messages = [message(i) for i in range(n)]
            for group in CASES:
                if group == 'mixed':
                    batch = [rows['independent' if i % 2 else 'shared'][i] for i in range(n)]
                else:
                    batch = rows[group][:n]
                keys = [pk for pk, sig in batch]
                sigs = [sig for pk, sig in batch]
                packets = encode(sigs)
                evidence = packet_evidence(packets)
                for packet in packets.values():
                    restored = decode(packet)
                    check(restored == sigs, 'wire reconstruction')
                    verify_batch(verifier, messages, keys, restored)
                label = f'{group}_{n}'
                if replay:
                    row = doc['cases'][label]
                    check(row['packets'] == evidence and row['distinct_keys'] == len(set(keys)), 'packet receipt')
                    check(row['cpu'] == summarize(row['samples'], n), 'timing summary')
                else:
                    samples = timings(verifier, packets, messages, keys)
                    doc['cases'][label] = {'distinct_keys': len(set(keys)), 'packets': evidence,
                                           'samples': samples, 'cpu': summarize(samples, n)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    codec_controls()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    if args.replay:
        doc = json.loads(DATA.read_text())
        check(doc['schema'] == 1, 'receipt schema')
        evaluate(doc, True)
    else:
        enabled = set(oqs.get_enabled_sig_mechanisms())
        name = next((s for s in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s') if s in enabled), None)
        check(name is not None, 'FIPS 205 pure SHA2-128s mechanism required')
        doc = {'schema': 1, 'mechanism': name, 'cpu_affinity': [cpu], 'platform': platform.platform(),
               'python': sys.version, 'zlib_runtime': zlib.ZLIB_RUNTIME_VERSION,
               'scope': 'Signature-only relay packets over synthetic 32-byte payment messages. Keys and payment fields supplied separately. One host core. DEFLATE level 6. CPU includes Python decoding and liboqs verification. No Bitcoin Core admission, block charge or independent-signer aggregation claim.',
               'public_fixtures': make_fixtures(name), 'cases': {}}
        evaluate(doc, False)
        # Validate the serialized receipt before replacing an earlier dataset.
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, delete=False) as out:
            tmp = Path(out.name)
        try:
            tmp.write_text(json.dumps(doc, separators=(',', ':')) + '\n')
            evaluate(json.loads(tmp.read_text()), True)
            os.replace(tmp, DATA)
        finally:
            tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'replayed': args.replay, 'dataset': str(DATA),
                      'sha256': digest(DATA.read_bytes()), 'cases': {k: {'packet_B': {m: v['packets'][m]['packet_B'] for m in METHODS}, 'cpu': v['cpu']} for k, v in doc['cases'].items()}}, sort_keys=True))


if __name__ == '__main__':
    main()
