"""Measure block-local PQ key references after compact-block short-ID matching.

The experimental reply adds one mode byte after the block hash. At the key's
witness position it sends either the literal public key or a witness item
containing the CompactSize absolute transaction index of a key source. Index
zero is the prefilled coinbase and is ineligible. The request is an ordinary
differentially indexed getblocktxn payload. In partial mode the requester must
list *all* unfilled positions and retain the other transactions for this block.
The decoder receives only that slot vector and the reply. It emits no key lookup
or key-specific retry. Short-ID matching, fallback traffic, transport headers,
peer negotiation and concurrent pending-block memory are outside this replay.

The two-item witnesses are serialization fixtures. liboqs signs a test digest
of the stripped transaction. Bitcoin Core script execution, PQ sighash rules,
PoW and propagation time are outside the measurement. Only the key item changes
between reply formats. The full block includes a coinbase witness commitment.
"""
import hashlib
import io
import json
import os
from pathlib import Path
import random
import struct
import tempfile
from collections import Counter
from dataclasses import dataclass

import oqs


PAYMENTS = 768
CAP_WU = 4_000_000
PREFIX = bytes.fromhex('02000000000101')
LOCK = bytes(4)
NONCE = bytes(32)
ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/annex_p_partial_block_slot_replay.json'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def hash256(data):
    return sha(sha(data))


def compact(n):
    if n < 0:
        raise ValueError('negative CompactSize')
    if n < 253:
        return bytes([n])
    for tag, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([tag]) + n.to_bytes(width, 'little')
    raise ValueError('CompactSize overflow')


def item(data):
    return compact(len(data)) + data


def take(stream, size):
    data = stream.read(size)
    require(len(data) == size, 'truncated reply')
    return data


def number(stream):
    tag = take(stream, 1)[0]
    if tag < 253:
        return tag
    raw = take(stream, {253: 2, 254: 4, 255: 8}[tag])
    value = int.from_bytes(raw, 'little')
    require(compact(value) == bytes([tag]) + raw, 'noncanonical CompactSize')
    return value


def read_item(stream, limit):
    size = number(stream)
    require(size <= limit, 'oversized fixture item')
    return take(stream, size)


def merkle(leaves):
    level = list(leaves)
    require(bool(level), 'empty Merkle tree')
    while len(level) > 1:
        if len(level) % 2:
            level.append(level[-1])
        level = [hash256(a + b) for a, b in zip(level[::2], level[1::2])]
    return level[0]


@dataclass(frozen=True)
class Payment:
    prefix: bytes
    signature: bytes
    key: bytes

    def wire(self, key_field):
        return self.prefix + b'\x02' + item(self.signature) + item(key_field) + LOCK

    def stripped(self):
        return self.prefix[:4] + self.prefix[6:] + LOCK


def tx_prefix(index):
    label = struct.pack('<I', index)
    txin = sha(b'fixture prevout' + label) + bytes(4) + b'\x00' + b'\xff' * 4
    output = struct.pack('<Q', 12000) + item(b'\x51\x20' + sha(b'destination' + label))
    return PREFIX + txin + b'\x01' + output


PREFIX_SIZE = len(tx_prefix(0))


def build_payments(method, pool):
    owners = list(range(pool)) * (PAYMENTS // pool)
    random.Random(157201 + pool).shuffle(owners)
    result = [None] * PAYMENTS
    by_owner = [[] for _ in range(pool)]
    for idx, owner in enumerate(owners):
        by_owner[owner].append(idx)
    with oqs.Signature(method) as signer:
        pk_len = signer.details['length_public_key']
        sig_len = signer.details['length_signature']
        for positions in by_owner:
            key = signer.generate_keypair()
            require(len(key) == pk_len, 'public key length')
            for idx in positions:
                prefix = tx_prefix(idx)
                stripped = prefix[:4] + prefix[6:] + LOCK
                digest = sha(b'Sitoshi/partial-block/fixture/v1' + stripped)
                signature = signer.sign(digest)
                require(len(signature) == sig_len and signer.verify(digest, signature, key), 'fixture signature')
                result[idx] = Payment(prefix, signature, key)
    require(len({p.key for p in result}) == pool, 'distinct owner keys')
    return result, owners, pk_len, sig_len


def make_block(payments):
    wires = [p.wire(p.key) for p in payments]
    commitment = hash256(merkle([bytes(32)] + [hash256(w) for w in wires]) + NONCE)
    height = bytes.fromhex('03400d03')
    txin = bytes(32) + b'\xff' * 4 + item(height) + b'\xff' * 4
    output = bytes(8) + item(bytes.fromhex('6a24aa21a9ed') + commitment)
    body = b'\x01' + txin + b'\x01' + output
    version = struct.pack('<I', 2)
    cb_base = version + body + LOCK
    cb_full = version + b'\x00\x01' + body + b'\x01' + item(NONCE) + LOCK
    root = merkle([hash256(cb_base)] + [hash256(p.stripped()) for p in payments])
    header = version + bytes(32) + root + struct.pack('<III', 1700000000, 0x207fffff, 0)
    common = len(header) + len(compact(len(payments) + 1))
    base = common + len(cb_base) + sum(len(p.stripped()) for p in payments)
    full = common + len(cb_full) + sum(map(len, wires))
    weight = 3 * base + full
    require(weight <= CAP_WU, 'fixture block exceeds weight ceiling')
    return hash256(header), commitment, wires, weight


def request_wire(block_id, requested):
    previous = 0
    fields = []
    for slot in requested:
        fields.append(compact(slot - previous))
        previous = slot + 1
    return block_id + compact(len(fields)) + b''.join(fields)


def requested_slots(block_id, wire, n):
    stream = io.BytesIO(wire)
    require(take(stream, 32) == block_id, 'wrong request block')
    count = number(stream)
    require(count <= n, 'request count')
    result = []
    previous = -1
    for _ in range(count):
        previous += number(stream) + 1
        require(1 <= previous <= n, 'requested slot out of range')
        result.append(previous)
    require(not stream.read(1), 'trailing request bytes')
    return result


def encode(block_id, payments, request, mode):
    slots = requested_slots(block_id, request, len(payments))
    missing = set(slots)
    sources = {}
    counts = Counter()
    if mode == 'partial':
        for idx, payment in enumerate(payments, 1):
            if idx not in missing:
                sources.setdefault(payment.key, idx)
    header = {'full': b'', 'reply': b'\x01', 'partial': b'\x02'}[mode]
    chunks = [block_id, header, compact(len(slots))]
    for idx in slots:
        payment = payments[idx - 1]
        source = sources.get(payment.key)
        if source is None or mode == 'full':
            field = payment.key
            counts['literal'] += 1
        else:
            field = compact(source)
            counts['from_reply' if source in missing else 'from_retained'] += 1
        chunks.append(payment.wire(field))
        if mode != 'full':
            # Keep the lowest available slot to minimize later CompactSize fields.
            sources[payment.key] = min(idx, source) if source is not None else idx
    return b''.join(chunks), dict(counts)


def rebuild(block_id, commitment, request, retained, wire, mode, pk_len, sig_len):
    slots = requested_slots(block_id, request, len(retained) - 1)
    require([i for i in range(1, len(retained)) if retained[i] is None] == slots, 'partial block slot contract')
    ready = list(retained)
    sources = list(retained) if mode == 'partial' else [None] * len(ready)
    stream = io.BytesIO(wire)
    require(take(stream, 32) == block_id, 'wrong reply block')
    if mode != 'full':
        require(take(stream, 1) == {'reply': b'\x01', 'partial': b'\x02'}[mode], 'wrong reply mode')
    require(number(stream) == len(slots), 'reply count')
    for idx in slots:
        prefix = take(stream, PREFIX_SIZE)
        require(prefix.startswith(PREFIX) and take(stream, 1) == b'\x02', 'fixture transaction shape')
        signature = read_item(stream, sig_len)
        field = read_item(stream, pk_len)
        require(len(signature) == sig_len and take(stream, 4) == LOCK, 'fixture signature or locktime')
        if len(field) == pk_len:
            key = field
        else:
            require(mode != 'full', 'reference in full reply')
            ref = io.BytesIO(field)
            source = number(ref)
            require(not ref.read(1) and 0 < source < len(sources), 'invalid source slot')
            require(sources[source] is not None, 'source unavailable in this reply mode')
            key = sources[source].key
        ready[idx] = Payment(prefix, signature, key)
        sources[idx] = ready[idx]
    require(not stream.read(1), 'trailing reply bytes')
    result = [p.wire(p.key) for p in ready[1:]]
    computed = hash256(merkle([bytes(32)] + [hash256(w) for w in result]) + NONCE)
    require(computed == commitment, 'witness commitment mismatch')
    return result


def run_panel(method, pool):
    payments, owners, pk_len, sig_len = build_payments(method, pool)
    block_id, commitment, wires, weight = make_block(payments)
    rows = []
    all_slots = list(range(1, len(payments) + 1))
    shuffled = all_slots.copy()
    random.Random(157202 + pool).shuffle(shuffled)
    grouped = sorted(all_slots, key=lambda i: owners[i - 1])
    negative_checked = False
    for layout, order in [('random', shuffled), ('owner_grouped', grouped)]:
        for count in [1, 8, 64, 256, PAYMENTS]:
            missing = sorted(order[:count])
            request = request_wire(block_id, missing)
            retained = [None] + list(payments)
            for idx in missing:
                retained[idx] = None
            sizes, references = {}, {}
            for mode in ['full', 'reply', 'partial']:
                wire, references[mode] = encode(block_id, payments, request, mode)
                actual = rebuild(block_id, commitment, request, retained, wire, mode, pk_len, sig_len)
                require(actual == wires, 'transaction bytes changed')
                sizes[mode] = len(wire)
                require(sum(references[mode].values()) == count, 'key count mismatch')
                if mode == 'partial' and not negative_checked and count < PAYMENTS:
                    stale = retained.copy()
                    pos = next(i for i in all_slots if stale[i] is not None)
                    old = stale[pos]
                    stale[pos] = Payment(old.prefix, bytes([old.signature[0] ^ 1]) + old.signature[1:], old.key)
                    try:
                        rebuild(block_id, commitment, request, stale, wire, mode, pk_len, sig_len)
                    except ValueError as exc:
                        require(str(exc) == 'witness commitment mismatch', 'unexpected stale-slot failure')
                    else:
                        raise ValueError('stale retained witness passed')
                    negative_checked = True
            if count == PAYMENTS or pool == PAYMENTS:
                require(sizes['partial'] == sizes['reply'], 'unexpected contextual saving on control')
            if pool == PAYMENTS:
                require(sizes['partial'] == sizes['full'] + 1, 'unique-key framing cost')
            if count == 1 and pool < PAYMENTS:
                require(references['partial'].get('from_retained') == 1, 'missing retained-key opportunity')
            rows.append({'layout': layout, 'missing': count, 'request_B': len(request), 'response_B': sizes,
                         'request_plus_response_B': {k: len(request) + v for k, v in sizes.items()},
                         'additional_B_saved_vs_reply_local': sizes['reply'] - sizes['partial'],
                         'B_saved_vs_full': sizes['full'] - sizes['partial'], 'key_sources': references})
    require(negative_checked, 'missing stale-witness control')
    return {'method': method, 'keys': pool, 'pk_B': pk_len, 'sig_B': sig_len,
            'block_weight_WU': weight, 'block_hash_internal_hex': block_id.hex(), 'rows': rows}


def main():
    panels = [run_panel(method, pool) for method in ['ML-DSA-44', 'Falcon-padded-512']
              for pool in [8, 128, PAYMENTS]]
    result = {'status': 'PASS', 'payments_per_block': PAYMENTS, 'liboqs': oqs.oqs_version(),
              'scope': 'Post-matching payload bytes on synthetic blocks, including response mode byte. Fresh liboqs keys and signatures. Recipient has exactly the unrequested slots. No peer cache, fallback traffic, Core acceptance test or concurrent memory measurement.',
              'panels': panels}
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as out:
        tmp = Path(out.name)
        try:
            json.dump(result, out, indent=2, allow_nan=False)
            out.write('\n')
        except BaseException:
            out.close()
            tmp.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(tmp.read_text(encoding='utf-8')) == result, 'dataset readback')
        os.replace(tmp, DATASET)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)),
                      'additional_saved_B_at_64_missing_128_keys': [
                          {'method': p['method'], 'layout': row['layout'], 'bytes': row['additional_B_saved_vs_reply_local']}
                          for p in panels if p['keys'] == 128 for row in p['rows'] if row['missing'] == 64]}))


if __name__ == '__main__':
    main()
