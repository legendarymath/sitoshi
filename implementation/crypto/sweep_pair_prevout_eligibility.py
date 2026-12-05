"""Authenticate the native witness-version input predicate for the R5.7 fee display.

The caller supplies the exact stripped prior and replacement transactions, plus
stripped funding bodies indexed by their wire-order txid. A missing body means
that the display must wait. Success establishes the input-type predicate only.
The caller still needs the release's signature-mode, size, fee and peer-policy
checks, and a trusted source for which prior transaction is being replaced.
"""

import hashlib
import json
import struct
from collections import Counter
from io import BytesIO


class Withhold(ValueError):
    pass


def txid(body):
    return hashlib.sha256(hashlib.sha256(body).digest()).digest()


def take(stream, count):
    data = stream.read(count)
    if len(data) != count:
        raise Withhold('truncated transaction')
    return data


def compact(stream):
    tag = take(stream, 1)[0]
    if tag < 253:
        return tag
    width, minimum = {253: (2, 253), 254: (4, 65536), 255: (8, 4294967296)}[tag]
    value = int.from_bytes(take(stream, width), 'little')
    if value < minimum:
        raise Withhold('noncanonical CompactSize')
    return value


def script(stream, body_size):
    count = compact(stream)
    if count > body_size - stream.tell():
        raise Withhold('truncated script')
    return take(stream, count)


def parse_stripped(body):
    if not isinstance(body, bytes) or len(body) > 1_000_000:
        raise Withhold('invalid stripped body')
    stream = BytesIO(body)
    take(stream, 4)
    count = compact(stream)
    if count == 0 or count > len(body) // 41:
        raise Withhold('expected stripped transaction with inputs')
    inputs = []
    for _ in range(count):
        parent = take(stream, 32)
        index = int.from_bytes(take(stream, 4), 'little')
        script_sig = script(stream, len(body))
        take(stream, 4)
        inputs.append((parent, index, script_sig))
    count = compact(stream)
    if count == 0 or count > len(body) // 9:
        raise Withhold('invalid output count')
    outputs = []
    for _ in range(count):
        take(stream, 8)
        outputs.append(script(stream, len(body)))
    take(stream, 4)
    if stream.read(1):
        raise Withhold('trailing transaction bytes')
    return inputs, outputs


def native_v1_or_later(spk):
    return (4 <= len(spk) <= 42 and 0x51 <= spk[0] <= 0x60
            and spk[1] == len(spk) - 2)


def check_pair(prior, replacement, funding):
    """Return both ordered input counts or raise Withhold before the fee display."""
    resolved = {}
    sides = []
    for name, body in (('prior', prior), ('replacement', replacement)):
        inputs, _ = parse_stripped(body)
        seen = set()
        for position, (parent, index, script_sig) in enumerate(inputs):
            where = f'{name} input {position}'
            outpoint = parent, index
            if outpoint in seen:
                raise Withhold(f'{where}: duplicate outpoint')
            seen.add(outpoint)
            if script_sig:
                raise Withhold(f'{where}: nonempty scriptSig')
            if parent not in resolved:
                raw = funding.get(parent)
                if not isinstance(raw, bytes) or len(raw) > 1_000_000 or txid(raw) != parent:
                    raise Withhold(f'{where}: missing or mismatched funding body')
                _, resolved[parent] = parse_stripped(raw)
            outputs = resolved[parent]
            if index >= len(outputs):
                raise Withhold(f'{where}: funding output index out of range')
            if not native_v1_or_later(outputs[index]):
                raise Withhold(f'{where}: ineligible funding script')
        sides.append(seen)
    if sides[0].isdisjoint(sides[1]):
        raise Withhold('no direct conflict')
    return tuple(map(len, sides))


# Small wire fixtures. The parser above also handles multibyte CompactSize.
def fixture(inputs, outputs, locktime=0):
    def field(data):
        if len(data) >= 253:
            raise ValueError('fixture field too long')
        return bytes([len(data)]) + data
    parts = [struct.pack('<I', 2), bytes([len(inputs)])]
    for parent, index, sig in inputs:
        parts.extend((parent, struct.pack('<I', index), field(sig), b'\xfd\xff\xff\xff'))
    parts.append(bytes([len(outputs)]))
    for spk in outputs:
        parts.extend((struct.pack('<Q', 50_000), field(spk)))
    parts.append(struct.pack('<I', locktime))
    return b''.join(parts)


def conformance(check):
    """Reusable vectors for a release adapter with the check_pair interface."""
    taproot = b'\x51\x20' + bytes.fromhex('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
    allowed = [taproot, b'\x52\x02ab', b'\x60\x28' + b'x' * 40]
    excluded = {
        'p2wpkh': b'\x00\x14' + bytes(20),
        'p2wsh': b'\x00\x20' + bytes(32),
        'p2sh': b'\xa9\x14' + bytes(20) + b'\x87',
        'legacy': b'\x76\xa9\x14' + bytes(20) + b'\x88\xac',
        'pushdata1': b'\x51\x4c\x20' + bytes(32),
        'short_program': b'\x51\x01a',
        'long_program': b'\x51\x29' + bytes(41),
        'trailing_opcode': taproot + b'\x51',
    }
    parent = fixture([(b'p' * 32, 0, b'')], allowed + list(excluded.values()))
    key = txid(parent)
    store = {key: parent}
    ordinary = [(key, i, b'') for i in range(len(allowed))]
    def spend(rows, side):
        return fixture(rows, [taproot], locktime=side)
    pair = [spend(ordinary, 0), spend(ordinary[::-1], 1)]
    if check(*pair, store) != (3, 3):
        raise AssertionError('valid reordered common-parent inputs must pass')
    refused = Counter()
    def reject(label, transactions, bodies, reason):
        try:
            check(*transactions, bodies)
        except Withhold as exc:
            if str(exc) != reason:
                raise AssertionError((label, str(exc), reason)) from exc
            refused[label] += 1
            return
        raise AssertionError(f'eligible display returned for {label}')
    for side, name in enumerate(('prior', 'replacement')):
        for pos in range(len(ordinary)):
            where = f'{name} input {pos}: '
            for offset, label in enumerate(excluded, len(allowed)):
                rows = ordinary.copy()
                rows[pos] = (key, offset, b'')
                transactions = pair.copy()
                transactions[side] = spend(rows, side)
                reject(label, transactions, store, where + 'ineligible funding script')
            for row, label, reason in [((key, 1000, b''), 'index', 'funding output index out of range'),
                                       ((key, pos, b'\x00'), 'scriptSig', 'nonempty scriptSig'),
                                       ((b'q' * 32, pos, b''), 'missing_parent', 'missing or mismatched funding body')]:
                rows = ordinary.copy()
                rows[pos] = row
                transactions = pair.copy()
                transactions[side] = spend(rows, side)
                reject(label, transactions, store, where + reason)
    wrong = parent[:-4] + struct.pack('<I', 99)
    reject('substituted_parent', pair, {key: wrong}, 'prior input 0: missing or mismatched funding body')
    reject('duplicate', [pair[0], spend([ordinary[0]] * 2, 1)], store, 'replacement input 1: duplicate outpoint')
    reject('unrelated', [spend(ordinary[:1], 0), spend(ordinary[1:], 1)], store, 'no direct conflict')
    for broken, reason in [(pair[1][:-1], 'truncated transaction'),
                           (pair[1] + b'\x00', 'trailing transaction bytes'),
                           (pair[1][:4] + b'\xfd\x03\x00' + pair[1][5:], 'noncanonical CompactSize')]:
        reject('serialization', [pair[0], broken], store, reason)
    return dict(refused)


if __name__ == '__main__':
    counts = conformance(check_pair)
    print(json.dumps({'result': 'PASS', 'withheld_by_case': counts,
                      'withheld_total': sum(counts.values()),
                      'scope': 'Native witness-version predicate on authenticated prevouts of both stripped transactions. Synthetic wire fixtures. Release signer integration pending.',
                      'verify_cmd': 'python3 implementation/crypto/sweep_pair_prevout_eligibility.py'}, sort_keys=True))
