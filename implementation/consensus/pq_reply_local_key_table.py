"""Measure key reuse across independently signed payments in one negotiated relay reply.

The transaction envelopes use Bitcoin witness serialization. Prevouts are synthetic.
The two-item authorization and payment digest are lab fixtures. The local-reference
profile models the one-byte reference used in T2658. The reply format is experimental.
Run from the repository root with python3 implementation/consensus/pq_reply_local_key_table.py.
"""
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
import zlib
from contextlib import ExitStack
from pathlib import Path

import oqs


SCHEMES = ('MAYO-2', 'Falcon-padded-512')
MAGIC = b'PQR1'
VERSION = struct.pack('<I', 2)
WITNESS = b'\x00\x01'
LOCKTIME = bytes(4)
DEST = bytes.fromhex('512079be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
DATASET = Path('benchmarks/pq_reply_local_key_table.json')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def cs(n):
    if 0 <= n < 253:
        return bytes([n])
    if 253 <= n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    raise ValueError('outside fixture CompactSize range')


def item(data):
    return cs(len(data)) + data


def take(stream, size):
    data = stream.read(size)
    require(len(data) == size, 'truncated relay frame')
    return data


def number(stream):
    lead = take(stream, 1)[0]
    if lead < 253:
        return lead
    require(lead == 253, 'unsupported fixture length')
    size = int.from_bytes(take(stream, 2), 'little')
    require(size >= 253, 'nonminimal length')
    return size


def fixture(signer, verifier, key, tx_index, width):
    inputs = bytearray(cs(width))
    for position in range(width):
        outpoint = sha(b'Sitoshi/reply-prevout/1' + struct.pack('<III', width, tx_index, position))
        inputs.extend(outpoint + bytes(4) + b'\x00' + b'\xff' * 4)
    outputs = b'\x01' + struct.pack('<Q', 1000 * width) + item(DEST)
    body = bytes(inputs) + outputs
    payment = sha(VERSION + body + LOCKTIME)
    prefix = VERSION + WITNESS + body
    stacks = {'full': bytearray(), 'tx_local': bytearray()}
    for position in range(width):
        digest = sha(b'Sitoshi/reply-payment/1' + payment + sha(key) + struct.pack('<I', position))
        sig = signer.sign(digest)
        require(verifier.verify(digest, sig, key), 'stock verification failed')
        if tx_index == 0 and position == 0:
            require(not verifier.verify(sha(digest), sig, key), 'changed payment verified')
        common = b'\x02' + item(sig)
        stacks['full'].extend(common + item(key))
        stacks['tx_local'].extend(common + item(key if position == 0 else b'\x00'))
    return {name: prefix + stack + LOCKTIME for name, stack in stacks.items()}


def relay(frame, pk_bytes, sig_bytes, *, expand):
    """Compress or reconstruct only key fields. All other transaction bytes are copied.

    A zero key length introduces an unsigned one-byte reply-table index. A length
    of one retains the original transaction-local reference. The table starts empty
    for every reply and admits at most 64 distinct keys in first-disclosure order.
    """
    stream = io.BytesIO(frame)
    source_mode = int(expand)
    require(take(stream, 5) == MAGIC + bytes([source_mode]), 'wrong frame mode')
    count = number(stream)
    require(1 <= count <= 64, 'payment count')
    result = bytearray(MAGIC + bytes([1 - source_mode]) + cs(count))
    table = []
    indices = {}
    for _ in range(count):
        start = stream.tell()
        require(take(stream, 6) == VERSION + WITNESS, 'transaction prefix')
        width = number(stream)
        require(width in (1, 4), 'unexpected input count')
        for _ in range(width):
            take(stream, 36)
            require(number(stream) == 0, 'unexpected scriptSig')
            take(stream, 4)
        require(number(stream) == 1, 'unexpected output count')
        take(stream, 8)
        require(number(stream) == len(DEST) and take(stream, len(DEST)) == DEST, 'output script')
        result.extend(frame[start:stream.tell()])
        for position in range(width):
            start = stream.tell()
            require(number(stream) == 2, 'witness stack count')
            require(number(stream) == sig_bytes, 'signature length')
            take(stream, sig_bytes)
            result.extend(frame[start:stream.tell()])
            size = number(stream)
            if size == 1:
                require(position > 0 and take(stream, 1) == b'\x00', 'invalid local reference')
                result.extend(b'\x01\x00')
                continue
            if size == 0:
                require(expand, 'reply reference in source witness')
                slot = take(stream, 1)[0]
                require(slot < len(table), 'unavailable reply key')
                result.extend(item(table[slot]))
                continue
            require(size == pk_bytes, 'public key length')
            key = take(stream, size)
            if key in indices:
                require(not expand, 'repeated inline reply key')
                result.extend(bytes([0, indices[key]]))
            else:
                require(len(table) < 64, 'reply key capacity')
                indices[key] = len(table)
                table.append(key)
                result.extend(item(key))
        end = take(stream, 4)
        require(end == LOCKTIME, 'locktime')
        result.extend(end)
    require(stream.tell() == len(frame), 'trailing frame bytes')
    return bytes(result), len(table)


def timed(operation):
    begin = time.thread_time_ns()
    value = operation()
    return value, time.thread_time_ns() - begin


def measure(raw, pk_bytes, sig_bytes, expected_keys):
    def encode_table():
        return relay(raw, pk_bytes, sig_bytes, expand=False)[0]

    def decode_table(data):
        restored, count = relay(data, pk_bytes, sig_bytes, expand=True)
        require(count == expected_keys, 'receiver key inventory')
        return restored

    codecs = {'reply_table': (encode_table, decode_table),
              'zlib_level_1': (lambda: zlib.compress(raw, 1), zlib.decompress)}
    rows = {name: {'encode_thread_ns': [], 'decode_thread_ns': []} for name in codecs}
    for name, (encode, decode) in codecs.items():
        encoded = encode()
        require(decode(encoded) == raw, 'warmup reconstruction')
        rows[name]['wire_B'] = len(encoded)
    for round_index in range(6):
        order = tuple(codecs) if round_index % 2 == 0 else tuple(reversed(codecs))
        for name in order:
            encode, decode = codecs[name]
            data, sender = timed(encode)
            restored, receiver = timed(lambda: decode(data))
            row = rows[name]
            require(restored == raw and len(data) == row['wire_B'], 'timed reconstruction')
            row['encode_thread_ns'].append(sender)
            row['decode_thread_ns'].append(receiver)
    for row in rows.values():
        row['saved_B'] = len(raw) - row['wire_B']
        for field in ('encode_thread_ns', 'decode_thread_ns'):
            row['median_' + field] = statistics.median(row[field])
    return {'raw_wire_B': len(raw), 'raw_sha256': sha(raw).hex(), 'codecs': rows,
            'reply_distinct_keys': expected_keys, 'reply_table_key_material_B': expected_keys * pk_bytes}


def reject_reference_without_history(tx, pk, sig_bytes):
    tail = item(pk) + LOCKTIME
    require(tx.endswith(tail), 'unexpected single-input witness')
    bad = MAGIC + b'\x01\x01' + tx[:-len(tail)] + b'\x00\x00' + LOCKTIME
    try:
        relay(bad, len(pk), sig_bytes, expand=True)
    except ValueError as exc:
        require(str(exc) == 'unavailable reply key', 'unexpected rejection reason')
        return
    raise ValueError('receiver reused a key across replies')


def save(receipt):
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, delete=False, encoding='utf-8') as tmp:
        name = tmp.name
        try:
            json.dump(receipt, tmp, indent=2, allow_nan=False)
            tmp.write('\n')
            tmp.flush()
            os.fsync(tmp.fileno())
        except BaseException:
            tmp.close()
            os.unlink(name)
            raise
    try:
        require(json.loads(Path(name).read_text(encoding='utf-8')) == receipt, 'receipt serialization')
        os.replace(name, DATASET)
    finally:
        if os.path.exists(name):
            os.unlink(name)


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    selected = {'all': list(range(64)), 'sample': sorted(random.Random(2658).sample(range(64), 16))}
    panels = []
    comparisons = {}
    for scheme in SCHEMES:
        with ExitStack() as stack:
            signers = [stack.enter_context(oqs.Signature(scheme)) for _ in range(64)]
            keys = [signer.generate_keypair() for signer in signers]
            verifier = stack.enter_context(oqs.Signature(scheme))
            pk_bytes = verifier.details['length_public_key']
            sig_bytes = verifier.details['length_signature']
            require(len(set(keys)) == 64 and all(len(k) == pk_bytes for k in keys), 'fixture key set')
            for key_count in (1, 8, 64):
                for width in (1, 4):
                    txs = [fixture(signers[i % key_count], verifier, keys[i % key_count], i, width)
                           for i in range(64)]
                    if width == 1:
                        require(all(t['full'] == t['tx_local'] for t in txs), 'single-input baseline')
                        reject_reference_without_history(txs[0]['full'], keys[0], sig_bytes)
                    profiles = ('full',) if width == 1 else ('full', 'tx_local')
                    for profile in profiles:
                        for selection, indexes in selected.items():
                            raw = MAGIC + b'\x00' + cs(len(indexes)) + b''.join(txs[i][profile] for i in indexes)
                            used = len({i % key_count for i in indexes})
                            row = measure(raw, pk_bytes, sig_bytes, used)
                            disclosures = len(indexes) * (width if profile == 'full' else 1)
                            expected_saving = (disclosures - used) * (len(item(keys[0])) - 2)
                            require(row['codecs']['reply_table']['saved_B'] == expected_saving, 'key byte accounting')
                            row.update(scheme=scheme, pool_keys=key_count, inputs_per_tx=width,
                                       source_profile=profile, selection=selection, full_disclosures=disclosures)
                            panels.append(row)
                            cell = f'{key_count}keys/{width}inputs/{profile}/{selection}'
                            comparisons.setdefault(cell, {})[scheme] = {
                                'raw': len(raw), **{k: v['wire_B'] for k, v in row['codecs'].items()}}
    require(len(panels) == 36 and len(comparisons) == 18, 'missing grid cell')
    differences = {}
    for cell, pair in comparisons.items():
        mayo, falcon = (pair[name] for name in SCHEMES)
        differences[cell] = {codec: value - falcon[codec] for codec, value in mayo.items()}
    receipt = {'status': 'passed', 'host': {'arch': platform.machine(), 'kernel': platform.release(),
               'cpu': cpu, 'python': platform.python_version(), 'liboqs': oqs.oqs_version(),
               'zlib': zlib.ZLIB_RUNTIME_VERSION}, 'included_payment_indexes': selected,
               'panels': panels, 'MAYO2_minus_padded_Falcon_wire_B': differences,
               'scope': 'Synthetic prevouts, benchmark signing digest, stock liboqs verification. Raw and table frames include full serialized lab transactions under equal-size mode headers. The zlib size includes its stream wrapper over the raw frame. Selection models reply contents only. CPU covers warmed Python relay encoding and decoding on one logical CPU. Signatures are verified outside timing. Key material excludes container overhead. Bitcoin script validity, network latency and consensus work pricing are outside this test.'}
    save(receipt)
    print(json.dumps({'status': 'passed', 'dataset': str(DATASET), 'panels': len(panels),
                      'single_input_all_payments_MAYO2_minus_Falcon_B': {
                          k: v for k, v in differences.items() if k.endswith('/1inputs/full/all')}}))


if __name__ == '__main__':
    main()
