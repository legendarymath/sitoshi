"""Measure key references to locally retained transactions during compact-block repair.

The raw control uses getblocktxn/blocktxn payload framing. The two reference
encodings are experimental. The fixture ID is synthetic. Payments have Bitcoin
wire serialization and real PQ signatures over a fixture-specific digest.
This experiment measures relay payloads with parsed payments already resident.
It does not exercise network negotiation, Bitcoin script activation or block acceptance.
"""
import argparse
import base64
import hashlib
import io
import json
import os
import platform
import struct
import tempfile
from dataclasses import dataclass
from pathlib import Path
from time import thread_time_ns

import oqs


DATA = Path('benchmarks/pq_compact_reply_retained_witness_keys.json')
ALGORITHMS = ('Falcon-padded-512', 'MAYO-2')
MODES = ('raw', 'reply_only', 'retained')
VERSION = struct.pack('<I', 2)
MARKER = b'\x00\x01'
LOCK = bytes(4)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def hash256(data):
    return sha(sha(data))


def compact(n):
    if n < 253:
        return bytes([n])
    for tag, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([tag]) + n.to_bytes(width, 'little')
    raise ValueError('CompactSize overflow')


def field(data):
    return compact(len(data)) + data


def take(stream, count):
    data = stream.read(count)
    require(len(data) == count, 'truncated field')
    return data


def size(stream):
    tag = take(stream, 1)[0]
    if tag < 253:
        return tag
    n = int.from_bytes(take(stream, {253: 2, 254: 4, 255: 8}[tag]), 'little')
    require(compact(n)[0] == tag, 'noncanonical CompactSize')
    return n


def body(slot):
    index = struct.pack('<I', slot)
    prevout = sha(b'funding' + index) + bytes(4)
    output_script = b'\x00\x14' + sha(b'payee' + index)[:20]
    return (b'\x01' + prevout + b'\x00' + bytes.fromhex('fdffffff') + b'\x01'
            + struct.pack('<Q', 50000 + slot) + field(output_script))


BODY_BYTES = len(body(1))


@dataclass(frozen=True)
class Payment:
    body: bytes
    signature: bytes
    key: bytes

    def wire(self, key_field=None):
        if key_field is None:
            key_field = field(self.key)
        return VERSION + MARKER + self.body + b'\x02' + field(self.signature) + key_field + LOCK


def digest(algorithm, tx_body, key):
    return sha(b'Sitoshi/retained-key-relay/v1\x00' + field(algorithm.encode())
               + sha(key) + VERSION + tx_body + LOCK)


def generate(algorithm):
    payments = {}
    for first in range(1, 33):
        with oqs.Signature(algorithm) as signer:
            key = signer.generate_keypair()
            for slot in (first, first + 32):
                tx_body = body(slot)
                sig = signer.sign(digest(algorithm, tx_body, key))
                payments[slot] = Payment(tx_body, sig, key)
    return payments


def read_payment(stream, referenced, sources):
    require(take(stream, 6) == VERSION + MARKER, 'wrong transaction version or witness flag')
    tx_body = take(stream, BODY_BYTES)
    require(take(stream, 1) == b'\x02', 'expected two witness items')
    sig = take(stream, size(stream))
    if referenced:
        source = size(stream)
        require(source in sources, 'key source unavailable')
        key = sources[source].key
    else:
        key = take(stream, size(stream))
    require(take(stream, 4) == LOCK, 'wrong locktime')
    return Payment(tx_body, sig, key)


def witness_root(payments):
    leaves = [bytes(32)] + [hash256(payments[i].wire()) for i in range(1, 65)]
    while len(leaves) > 1:
        if len(leaves) % 2:
            leaves.append(leaves[-1])
        leaves = [hash256(a + b) for a, b in zip(leaves[::2], leaves[1::2])]
    return leaves[0]


def requested_slots(pairs):
    # Omit both disclosures of the first keys, then just one disclosure per key.
    # Alternate halves so a retained source may precede or follow its target.
    both = [slot for i in range(1, pairs + 1) for slot in (i, i + 32)]
    singles = [pairs + 1 + j + 32 * (j % 2) for j in range(16 - 2 * pairs)]
    return sorted(both + singles)


def request_payload(identity, slots):
    prior = -1
    parts = [identity, compact(len(slots))]
    for slot in slots:
        parts.append(compact(slot - prior - 1))
        prior = slot
    return b''.join(parts)


def encode(mode, identity, payments, known, slots):
    out = bytearray(identity + compact(len(slots)))
    source_by_key = {}
    if mode == 'retained':
        for slot, tx in sorted(known.items()):
            source_by_key.setdefault(tx.key, slot)
    counts = {'literal': 0, 'earlier_in_reply': 0, 'retained': 0}
    for slot in slots:
        tx = payments[slot]
        source = source_by_key.get(tx.key)
        if mode == 'raw':
            out.extend(tx.wire())
            counts['literal'] += 1
        elif source is None:
            out.extend(b'\x00' + tx.wire())
            source_by_key[tx.key] = slot
            counts['literal'] += 1
        else:
            out.extend(b'\x01' + tx.wire(compact(source)))
            counts['retained' if source in known else 'earlier_in_reply'] += 1
    return bytes(out), counts


def decode(mode, identity, payload, known, slots):
    stream = io.BytesIO(payload)
    require(take(stream, 32) == identity and size(stream) == len(slots), 'wrong reply header')
    sources = dict(known) if mode == 'retained' else {}
    restored = {}
    for slot in slots:
        tag = 0 if mode == 'raw' else take(stream, 1)[0]
        require(tag in (0, 1), 'unknown record tag')
        tx = read_payment(stream, tag == 1, sources)
        restored[slot] = tx
        sources[slot] = tx
    require(not stream.read(1), 'trailing reply bytes')
    return restored


def measure(algorithm, payments):
    require(set(payments) == set(range(1, 65)), 'wrong fixture slots')
    require(len({tx.key for tx in payments.values()}) == 32, 'wrong key count')
    for slot in payments:
        require(payments[slot].body == body(slot), 'unexpected transaction body')
        if slot <= 32:
            require(payments[slot].key == payments[slot + 32].key, 'wrong key pairing')
    root = witness_root(payments)
    identity = hash256(b'Sitoshi/compact-reply-fixture/v1' + root)
    rows = []
    with oqs.Signature(algorithm) as verifier:
        def check_sig(tx):
            require(verifier.verify(digest(algorithm, tx.body, tx.key), tx.signature, tx.key),
                    'stock liboqs rejected payment')

        for tx in payments.values():
            check_sig(tx)
        for pairs in range(9):
            slots = requested_slots(pairs)
            known = {i: tx for i, tx in payments.items() if i not in slots}
            require(len(slots) == len(set(slots)) == 16 and len(known) == 48, 'wrong request')
            request = request_payload(identity, slots)
            modes = {}
            clocks = {mode: {'encode_ns': [], 'decode_ns': []} for mode in MODES}
            for repeat in range(6):
                order = MODES[repeat % 3:] + MODES[:repeat % 3]
                if repeat >= 3:
                    order = order[::-1]
                for mode in order:
                    begin = thread_time_ns()
                    payload, counts = encode(mode, identity, payments, known, slots)
                    encoded = thread_time_ns()
                    restored = decode(mode, identity, payload, known, slots)
                    decoded = thread_time_ns()
                    clocks[mode]['encode_ns'].append(encoded - begin)
                    clocks[mode]['decode_ns'].append(decoded - encoded)
                    require(all(restored[i].wire() == payments[i].wire() for i in slots),
                            'witness reconstruction mismatch')
                    require(witness_root({**known, **restored}) == root, 'witness root mismatch')
                    if repeat == 0:
                        for tx in restored.values():
                            check_sig(tx)
                        modes[mode] = {'reply_B': len(payload), 'request_plus_reply_B': len(request) + len(payload),
                                       'counts': counts, 'reply_sha256': sha(payload).hex()}
            expected = {'literal': pairs, 'earlier_in_reply': pairs, 'retained': 16 - 2 * pairs}
            require(modes['retained']['counts'] == expected, 'retained source accounting mismatch')
            require(modes['reply_only']['counts']['literal'] == 16 - pairs, 'reply-only count mismatch')
            savings = modes['reply_only']['reply_B'] - modes['retained']['reply_B']
            key_sizes = {len(tx.key) for tx in payments.values()}
            require(len(key_sizes) == 1, 'expected fixed-size public keys')
            exemplar = payments[1].key
            require(savings == expected['retained'] * (len(field(exemplar)) - 1), 'wire debit mismatch')
            if pairs == 0:
                payload, _ = encode('retained', identity, payments, known, slots)
                try:
                    decode('retained', identity, payload, {}, slots)
                except ValueError as error:
                    require(str(error) == 'key source unavailable', 'unexpected missing-source failure')
                else:
                    raise ValueError('accepted a reference without its source')
                # A changed source witness keeps the stripped transaction intact.
                first = slots[0]
                src = next(i for i, tx in known.items() if tx.key == payments[first].key)
                original = known[src]
                other = next(tx.key for tx in known.values() if tx.key != original.key)
                altered = dict(known)
                altered[src] = Payment(original.body, original.signature, other)
                repaired = decode('retained', identity, payload, altered, slots)
                require(repaired[first].key == other, 'changed-source control did not reach target')
                require(witness_root({**altered, **repaired}) != root, 'changed source preserved root')
            rows.append({'fully_missing_key_pairs': pairs, 'requested_slots': slots, 'request_B': len(request),
                         'saved_vs_reply_only_B': savings, 'modes': modes, 'thread_cpu': clocks})
    return {'witness_root_internal_hex': root.hex(), 'fixture_id': identity.hex(), 'panels': rows}


def pack(payments):
    return [base64.b64encode(payments[i].wire()).decode('ascii') for i in range(1, 65)]


def unpack(records):
    payments = {}
    for i, record in enumerate(records, 1):
        stream = io.BytesIO(base64.b64decode(record, validate=True))
        payments[i] = read_payment(stream, False, {})
        require(not stream.read(1), 'trailing fixture bytes')
    return payments


def stable(result):
    return {**result, 'panels': [{k: v for k, v in row.items() if k != 'thread_cpu'}
                                 for row in result['panels']]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    if args.replay:
        data = json.loads(DATA.read_text(encoding='utf-8'))
        require(set(data['algorithms']) == set(ALGORITHMS), 'missing replay algorithm')
        for alg in ALGORITHMS:
            record = data['algorithms'][alg]
            result = measure(alg, unpack(record['payments_base64']))
            require(stable(result) == stable(record['result']), 'replay differed from saved receipt')
    else:
        data = {'schema': 1, 'algorithms': {}, 'host': platform.platform(),
                'python': platform.python_version(), 'liboqs': oqs.oqs_version(),
                'scope': 'Synthetic one-input payments. Common differential request and reply payloads only. Transport headers, negotiation, eviction and fallback traffic excluded. Thread CPU covers Python encode/decode from parsed resident payments, including source-index setup. Hash checks and signature verification occur outside the timed interval.'}
        for alg in ALGORITHMS:
            payments = generate(alg)
            data['algorithms'][alg] = {'payments_base64': pack(payments), 'result': measure(alg, payments)}
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATA.parent, delete=False) as output:
            tmp = Path(output.name)
            try:
                json.dump(data, output, indent=2, allow_nan=False)
                output.write('\n')
            except BaseException:
                output.close()
                tmp.unlink(missing_ok=True)
                raise
        try:
            os.replace(tmp, DATA)
        finally:
            tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'replay_passed' if args.replay else 'passed', 'dataset': str(DATA),
                      'saved_vs_reply_only_B_by_fully_missing_pairs_0_through_8': {
                          alg: [row['saved_vs_reply_only_B'] for row in data['algorithms'][alg]['result']['panels']]
                          for alg in ALGORITHMS}}))


if __name__ == '__main__':
    main()
