"""Research relay record for the witness section of an otherwise unchanged transaction.

The receiver obtains the input count from the base transaction. Mode 1 is private
 to this experiment. Only in a witness ITEM LENGTH position, fd k 00 for k=0..48
means read 617+k bytes and restore the item to 666 bytes. These three-byte
fields are disjoint from every ordinary minimal CompactSize encoding. Counts
and literal lengths always use minimal CompactSize. The transform is lossless
for arbitrary witness bytes. It makes no assertion about script validity.

Run without arguments for fresh liboqs fixtures. --save FILE retains the public
fixtures; --replay FILE repeats their stock signature checks and exact byte counts.
"""
import argparse
import hashlib
import json
import struct
import tempfile
from pathlib import Path

import oqs

MODE = 1
LOW = 617
PADDED = 666
LIMIT = 4_000_000
WIDTHS = {253: 2, 254: 4, 255: 8}
ALGORITHMS = ('Falcon-padded-512', 'ML-DSA-44')
LAYOUTS = (0, 1, 2, 8, 16, 32)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def compact(n):
    if 0 <= n < 253:
        return bytes([n])
    for lead, width in WIDTHS.items():
        if 0 <= n < 1 << (8 * width):
            return bytes([lead]) + n.to_bytes(width, 'little')
    raise ValueError('CompactSize out of range')


def field(data):
    return compact(len(data)) + data


def prefix_length(item):
    if len(item) == PADDED and item[0] == 0x39 and item[-1] == 0:
        size = len(item.rstrip(b'\0'))
        if LOW <= size < PADDED:
            return size
    return None


def ordinary(stacks):
    return b''.join(compact(len(stack)) + b''.join(field(x) for x in stack) for stack in stacks)


def encode(stacks):
    record = bytearray([MODE])
    for stack in stacks:
        record.extend(compact(len(stack)))
        for item in stack:
            size = prefix_length(item)
            if size is None:
                record.extend(field(item))
            else:
                record.extend((253, size - LOW, 0))
                record.extend(item[:size])
    return bytes(record)


class Reader:
    def __init__(self, data):
        self.data = memoryview(data)
        self.pos = 0

    def remaining(self):
        return len(self.data) - self.pos

    def take(self, count):
        check(0 <= count <= self.remaining(), 'truncated record')
        start = self.pos
        self.pos += count
        return self.data[start:self.pos]

    def number(self, item_position=False):
        lead = self.take(1)[0]
        if lead < 253:
            return lead, False
        value = int.from_bytes(self.take(WIDTHS[lead]), 'little')
        if item_position and lead == 253 and value < PADDED - LOW:
            return LOW + value, True
        minimum = {253: 253, 254: 65536, 255: 1 << 32}[lead]
        check(value >= minimum, 'nonminimal ordinary field')
        return value, False


def decode(record, input_count, limit=LIMIT):
    check(0 < input_count <= limit <= LIMIT, 'invalid expansion budget or input count')
    check(input_count + 1 <= len(record) <= limit + 1, 'wire length outside budget')
    reader = Reader(record)
    check(reader.take(1)[0] == MODE, 'unknown relay mode')
    result = bytearray()
    for _ in range(input_count):
        count, _ = reader.number()
        count_field = compact(count)
        check(count <= reader.remaining(), 'item count exceeds available fields')
        check(len(result) + len(count_field) + count <= limit, 'stack exceeds budget')
        result.extend(count_field)
        for _ in range(count):
            size, packed = reader.number(item_position=True)
            expanded = PADDED if packed else size
            length_field = compact(expanded)
            check(len(result) + len(length_field) + expanded <= limit, 'item exceeds budget')
            body = reader.take(size)
            if packed:
                check(body[0] == 0x39 and body[-1] != 0, 'invalid trimmed prefix')
            elif size == PADDED:
                check(prefix_length(bytes(body)) is None, 'compressible literal')
            result.extend(length_field)
            result.extend(body)
            if packed:
                result.extend(bytes(PADDED - size))
    check(reader.remaining() == 0, 'trailing relay bytes')
    return bytes(result)


def sha(data):
    return hashlib.sha256(data).digest()


def hash256(data):
    return sha(sha(data))


def u32(n):
    return struct.pack('<I', n)


def tx_parts(falcon_count):
    version = u32(2)
    locktime = u32(0)
    tag = b'Sitoshi/mixed-witness-relay/1' + u32(falcon_count)
    inputs = [sha(tag + u32(i)) + u32(i) + field(b'') + u32(0xfffffffd) for i in range(32)]
    output = struct.pack('<Q', 100000) + field(b'\x51\x20' + sha(tag))
    middle = compact(len(inputs)) + b''.join(inputs) + compact(1) + output
    return version, middle, locktime


def payment_message(parts, index):
    # Application fixture digest only. This is not a Bitcoin consensus sighash.
    return sha(b'Sitoshi/relay-fixture/payment/1' + b''.join(parts) + u32(index))


def make_fixtures():
    layouts = []
    for count in LAYOUTS:
        parts = tx_parts(count)
        entries = []
        for index in range(32):
            # Multiplication by 13 permutes the 32 input positions.
            alg = ALGORITHMS[int((13 * index) % 32 >= count)]
            with oqs.Signature(alg) as signer:
                pk = signer.generate_keypair()
                sig = signer.sign(payment_message(parts, index))
            entries.append({'alg': alg, 'pk': pk.hex(), 'sig': sig.hex()})
        layouts.append(entries)
    return layouts


def opaque_item(index):
    # Literal lengths in the marker's decoded range, with the same first byte.
    length = LOW + index % (PADDED - LOW)
    return b'\x39' + bytes(length - 2) + b'\x01'


def measure(layouts):
    check(len(layouts) == len(LAYOUTS), 'wrong layout count')
    rows = []
    for count, entries in zip(LAYOUTS, layouts):
        check(len(entries) == 32, 'wrong input count')
        parts = tx_parts(count)
        stacks = []
        trimmed = 0
        tagged = 0
        keys = set()
        for index, entry in enumerate(entries):
            expected = ALGORITHMS[int((13 * index) % 32 >= count)]
            check(entry['alg'] == expected, 'layout mismatch')
            pk = bytes.fromhex(entry['pk'])
            sig = bytes.fromhex(entry['sig'])
            check(pk not in keys, 'repeated input key')
            keys.add(pk)
            msg = payment_message(parts, index)
            with oqs.Signature(expected) as verifier:
                check(verifier.verify(msg, sig, pk), 'stock verification failed')
            if expected == ALGORITHMS[0]:
                check(len(sig) == PADDED and sig[0] == 0x39, 'unexpected Falcon encoding')
                padding = len(sig) - len(sig.rstrip(b'\0'))
                check(padding <= PADDED - LOW, 'sample outside claimed prefix range')
                trimmed += padding
                tagged += int(padding > 0)
            stacks.append([sig, opaque_item(index)])
        raw = ordinary(stacks)
        packet = encode(stacks)
        restored = decode(packet, len(stacks), len(raw))
        check(restored == raw, 'ordinary witness bytes changed')
        version, middle, locktime = parts
        prefix = version + b'\0\x01' + middle
        original_tx = prefix + raw + locktime
        rebuilt_tx = prefix + restored + locktime
        expected_wtxid = hash256(original_tx)
        check(hash256(rebuilt_tx) == expected_wtxid, 'wtxid mismatch')
        wire_bytes = len(prefix) + len(packet) + len(locktime)
        saved = len(original_tx) - wire_bytes
        check(saved == trimmed - 1, 'wire accounting mismatch')
        rows.append({'falcon_inputs': count, 'mldsa_inputs': 32 - count,
                     'marked_items': tagged, 'padding_removed_B': trimmed,
                     'ordinary_tx_B': len(original_tx), 'relay_tx_B': wire_bytes,
                     'saved_known_wtxid_B': saved, 'relay_tx_with_wtxid_B': wire_bytes + 32,
                     'saved_with_supplied_wtxid_B': saved - 32,
                     'wtxid': expected_wtxid[::-1].hex()})
    return rows


def rejects(packet, count, budget):
    try:
        decode(packet, count, budget)
    except ValueError:
        return
    raise ValueError('invalid relay record accepted')


def boundaries():
    for size in range(LOW, PADDED + 1):
        prefix = b'\x39' + bytes(size - 2) + b'\x01'
        padded = prefix.ljust(PADDED, b'\0')
        stacks = [[], [b'', prefix, padded], [bytes(252), bytes(253)]]
        raw = ordinary(stacks)
        packet = encode(stacks)
        check(decode(packet, 3, len(raw)) == raw, 'boundary roundtrip')
        rejects(packet, 3, len(raw) - 1)
        rejects(packet[:-1], 3, len(raw))
    first = b'\x39' + bytes(LOW - 2) + b'\x01'
    full = first.ljust(PADDED, b'\0')
    rejects(bytes([MODE, 1]) + field(full), 1, LIMIT)
    rejects(bytes([MODE, 253, 0, 0]), 1, LIMIT)
    rejects(bytes([MODE, 1, 253, 49, 0]) + first, 1, LIMIT)
    rejects(bytes([MODE, 1, 253, 0, 0]) + first[:-1] + b'\0', 1, LIMIT)
    rejects(bytes([MODE, 1, 253, 0, 0]) + b'\x38' + first[1:], 1, LIMIT)
    rejects(encode([[full]]) + b'\0', 1, LIMIT)
    for outside in (bytes(PADDED), b'\x39' + bytes(PADDED - 1), b'\x38' + full[1:]):
        check(decode(encode([[outside]]), 1) == ordinary([[outside]]), 'literal damaged')


def main():
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--save', type=Path)
    group.add_argument('--replay', type=Path)
    args = parser.parse_args()
    boundaries()
    with tempfile.TemporaryDirectory() as folder:
        if args.replay:
            path = args.replay
        else:
            path = args.save or Path(folder) / 'public-fixtures.json'
            with path.open('x', encoding='utf-8') as out:
                json.dump(make_fixtures(), out, separators=(',', ':'))
        data = path.read_bytes()
        rows = measure(json.loads(data))
    print(json.dumps({'status': 'PASS', 'public_fixture_sha256': sha(data).hex(),
                      'length_boundaries_checked': PADDED - LOW + 1, 'rows': rows,
                      'scope': 'Serialized witness relay and stock signature checks on synthetic transactions. The comparison excludes common network framing. A wtxid supplied by the sender is a checksum; independent transaction identification requires a previously known wtxid. No Bitcoin script execution, transport negotiation or consensus pricing was tested.'}, separators=(',', ':')))


if __name__ == '__main__':
    main()
