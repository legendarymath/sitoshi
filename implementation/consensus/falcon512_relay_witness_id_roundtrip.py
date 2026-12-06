"""Measure reversible Falcon padding removal in a fixed two-item witness profile.

The baseline has Bitcoin's blocktxn payload framing. The experimental encoding
adds a one-byte format selector. Both carry the block identifier, transaction
count and every public key. The receiver gets no padding lengths or original
transactions. Signatures authorize fixture digests. This measures transport
bytes and witness identity, without making a script-validity or deployment claim.
"""
import argparse
import base64
import hashlib
import io
import json
import os
from pathlib import Path
import struct
import tempfile

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'falcon512_relay_witness_id_roundtrip.json'
COUNT = 64
PADDED = 'Falcon-padded-512'
SHORT = 'Falcon-512'
TAG = b'\x01'
VERSION = struct.pack('<I', 2)
MARKER = b'\x00\x01'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def witness_id(raw):
    return sha(sha(raw))[::-1].hex()


def cs(n):
    if 0 <= n < 253:
        return bytes([n])
    require(253 <= n <= 65535, 'value outside fixture CompactSize range')
    return b'\xfd' + struct.pack('<H', n)


def take(stream, size):
    value = stream.read(size)
    require(len(value) == size, 'truncated field')
    return value


def read_cs(stream):
    prefix = take(stream, 1)[0]
    if prefix < 253:
        return prefix
    require(prefix == 253, 'size outside fixture range')
    value = int.from_bytes(take(stream, 2), 'little')
    require(value >= 253, 'noncanonical CompactSize')
    return value


def field(value):
    return cs(len(value)) + value


def read_field(stream):
    return take(stream, read_cs(stream))


def payment_digest(body, lock, key):
    return sha(b'Sitoshi/FalconRelayFixture/v1\x00' + VERSION + body + lock + key)


def transaction(body, key, signature, lock):
    return VERSION + MARKER + body + b'\x02' + field(key) + field(signature) + lock


def make_baseline():
    transactions = []
    keys = set()
    with oqs.Signature(PADDED) as signer:
        for index in range(COUNT):
            key = signer.generate_keypair()
            require(len(key) == 897 and key not in keys, 'fresh funding key required')
            keys.add(key)
            serial = struct.pack('<I', index)
            outpoint = sha(b'funding' + serial + key) + struct.pack('<I', 0)
            output_script = b'\x00\x20' + sha(b'payment' + serial)
            body = b'\x01' + outpoint + b'\x00' + bytes.fromhex('fdffffff')
            body += b'\x01' + struct.pack('<Q', 100000 + index) + field(output_script)
            lock = struct.pack('<I', index)
            sig = signer.sign(payment_digest(body, lock, key))
            require(len(sig) == 666, 'unexpected stock padded signature size')
            transactions.append(transaction(body, key, sig, lock))
    fixture_id = sha(b'Sitoshi relay fixture' + sha(b''.join(transactions)))
    return fixture_id + cs(COUNT) + b''.join(transactions)


def unpack(payload):
    stream = io.BytesIO(payload)
    identifier = take(stream, 32)
    require(read_cs(stream) == COUNT, 'wrong transaction count')
    rows = []
    for _ in range(COUNT):
        start = stream.tell()
        require(take(stream, 6) == VERSION + MARKER, 'wrong transaction version or flags')
        body_start = stream.tell()
        require(read_cs(stream) == 1, 'expected one input')
        take(stream, 36)
        require(read_field(stream) == b'', 'expected empty scriptSig')
        take(stream, 4)
        require(read_cs(stream) == 1, 'expected one output')
        take(stream, 8)
        script = read_field(stream)
        require(len(script) == 34 and script[:2] == b'\x00\x20', 'unexpected output')
        body = payload[body_start:stream.tell()]
        require(read_cs(stream) == 2, 'unexpected witness profile')
        key, sig, lock = read_field(stream), read_field(stream), take(stream, 4)
        require(len(key) == 897, 'wrong key field width')
        rows.append((body, key, sig, lock, payload[start:stream.tell()]))
    require(stream.read(1) == b'', 'trailing payload bytes')
    return identifier, rows


def encode(padded_payload):
    identifier, rows = unpack(padded_payload)
    result = bytearray(TAG + identifier + cs(len(rows)))
    for body, key, sig, lock, _ in rows:
        require(len(sig) == 666 and sig[0] == 0x39, 'wrong padded Falcon field')
        short = sig.rstrip(b'\x00')
        require(len(short) > 41, 'missing Falcon coefficients')
        result.extend(transaction(body, key, short, lock))
    return bytes(result)


def restore(wire):
    require(wire[:1] == TAG, 'unknown relay format')
    identifier, rows = unpack(wire[1:])
    result = bytearray(identifier + cs(len(rows)))
    for body, key, short, lock, _ in rows:
        require(41 < len(short) <= 666 and short[0] == 0x39 and short[-1] != 0,
                'invalid short field framing')
        result.extend(transaction(body, key, short.ljust(666, b'\x00'), lock))
    return bytes(result)


def measure_receipt(baseline):
    wire = encode(baseline)
    recovered = restore(wire)
    require(recovered == baseline, 'receiver changed baseline payload')
    _, original = unpack(baseline)
    _, compact = unpack(wire[1:])
    _, restored = unpack(recovered)
    require(len({row[1] for row in original}) == COUNT, 'funding keys repeat')
    rows = []
    with oqs.Signature(PADDED) as padded_verifier, oqs.Signature(SHORT) as short_verifier:
        for a, b, c in zip(original, compact, restored, strict=True):
            body, key, signature, lock, raw = a
            digest = payment_digest(body, lock, key)
            require(padded_verifier.verify(digest, c[2], key), 'restored verification failed')
            require(short_verifier.verify(digest, b[2], key), 'short verification failed')
            require(not short_verifier.verify(sha(digest), b[2], key), 'changed payment accepted')
            original_id = witness_id(raw)
            removed = len(signature) - len(b[2])
            require(witness_id(c[4]) == original_id, 'restored witness ID changed')
            require((witness_id(b[4]) != original_id) == (removed > 0), 'short witness ID mismatch')
            rows.append({'original_wtxid': original_id, 'short_signature_bytes': len(b[2]),
                         'signature_bytes_removed': removed})
    require(len({row['original_wtxid'] for row in rows}) == COUNT, 'duplicate transaction')
    gross = sum(row['signature_bytes_removed'] for row in rows)
    net = len(baseline) - len(wire)
    require(net == gross - len(TAG), 'framing delta does not reconcile')
    return {'schema': 1, 'transactions': COUNT, 'oqs_version': str(oqs.oqs_version()),
            'baseline_payload_bytes': len(baseline), 'experimental_payload_bytes': len(wire),
            'gross_padding_bytes': gross, 'format_selector_bytes': len(TAG), 'net_bytes_saved': net,
            'baseline_sha256': sha(baseline).hex(), 'experimental_sha256': sha(wire).hex(),
            'restored_wtxids_matched': COUNT, 'rows': rows,
            'experimental_payload_base64': base64.b64encode(wire).decode('ascii')}


def replay(record):
    wire = base64.b64decode(record['experimental_payload_base64'], validate=True)
    rebuilt = measure_receipt(restore(wire))
    # Library version records the generating host. Replay tests the actual bytes.
    rebuilt['oqs_version'] = record['oqs_version']
    require(rebuilt == record, 'archive replay disagrees with recorded observations')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    if args.replay:
        record = json.loads(DATA.read_text())
        replay(record)
    else:
        record = measure_receipt(make_baseline())
        replay(record)
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, delete=False) as tmp:
            name = tmp.name
            try:
                json.dump(record, tmp, sort_keys=True, separators=(',', ':'))
                tmp.write('\n')
            except BaseException:
                os.unlink(name)
                raise
        try:
            replay(json.loads(Path(name).read_text()))
            os.replace(name, DATA)
        finally:
            Path(name).unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'mode': 'replay' if args.replay else 'measure',
                      'dataset': str(DATA.relative_to(ROOT)), 'dataset_sha256': sha(DATA.read_bytes()).hex(),
                      **{k: record[k] for k in ('transactions', 'baseline_payload_bytes',
                         'experimental_payload_bytes', 'net_bytes_saved', 'restored_wtxids_matched')}}))


if __name__ == '__main__':
    main()
