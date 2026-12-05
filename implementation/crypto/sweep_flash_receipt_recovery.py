"""Exercise interrupted flash updates below the shared sweep fee policy.

Run with python3 implementation/crypto/sweep_flash_receipt_recovery.py.
Each slot is an independent erase unit. Operations are ordered, an interrupted
operation affects only its target, and read-back observes durable bytes. The
simulator samples tears within a program unit and checks every unit boundary
in the specified orders. Firmware, real flash and whole-device rollback need
separate qualification. Fixture messages are public test data.
"""
import base64
import hashlib
import json
import struct
from collections import Counter

import oqs


SLOT_BYTES = 8192
UNIT = 16
SEAL_AT = SLOT_BYTES - UNIT
ERASED = bytes([255]) * SLOT_BYTES
SEAL = bytes(UNIT)
HEADER = struct.Struct('>4sQI')
MAGIC = b'SFJ1'
CAP = 10280


def require(condition, description):
    if not condition:
        raise RuntimeError(description)


def encode_rows(rows):
    return json.dumps(rows, separators=(',', ':'), sort_keys=True).encode('ascii')


def image(record):
    generation, payload = record
    head = HEADER.pack(MAGIC, generation, len(payload))
    body = head + payload + hashlib.sha256(head + payload).digest()
    require(len(body) <= SEAL_AT, 'snapshot exceeds erase unit')
    return body.ljust(SEAL_AT, bytes([255])) + SEAL


def read_slot(page):
    if page[SEAL_AT:] != SEAL:
        return None
    magic, generation, size = HEADER.unpack_from(page)
    end = HEADER.size + size
    if magic != MAGIC or end + 32 > SEAL_AT:
        return None
    if hashlib.sha256(page[:end]).digest() != page[end:end + 32]:
        return None
    return generation, bytes(page[HEADER.size:end])


def recover(slots):
    valid = [(record[0], index, record) for index, page in enumerate(slots)
             if (record := read_slot(page)) is not None]
    require(valid, 'no committed snapshot')
    valid.sort(reverse=True)
    require(len(valid) == 1 or valid[0][0] != valid[1][0], 'ambiguous generation')
    return valid[0][1], valid[0][2]


def partial(before, after, mask):
    return bytes(old ^ ((old ^ new) & mask) for old, new in zip(before, after))


def transition(slots, rows, counts):
    active, previous = recover(slots)
    target = 1 - active
    original = bytes(slots[target])
    successor = previous[0] + 1, encode_rows(rows)
    desired = image(successor)
    page = slots[target]

    def check(phase, expected):
        require(recover(slots)[1] == expected,
                f'incorrect recovery at generation {successor[0]} during {phase}')
        counts[phase] += 1

    # Start each erase order from the actual retired page, including its seal.
    # On the third and fourth updates this page contains earlier wallet state.
    for reverse in (False, True):
        page[:] = original
        offsets = range(0, SLOT_BYTES, UNIT)
        for offset in reversed(offsets) if reverse else offsets:
            section = slice(offset, offset + UNIT)
            before = bytes(page[section])
            after = ERASED[:UNIT]
            for mask in (0x55, 0xaa):
                page[section] = partial(before, after, mask)
                check('erase_partial', previous)
            page[section] = after
            check('erase_boundary', previous)
    require(page == ERASED, 'erase read-back failed')

    for offset in range(0, SEAL_AT, UNIT):
        section = slice(offset, offset + UNIT)
        after = desired[section]
        if after == ERASED[:UNIT]:
            continue
        before = bytes(page[section])
        require(before == ERASED[:UNIT], 'program attempted on a non-erased unit')
        for mask in (0x55, 0xaa):
            page[section] = partial(before, after, mask)
            check('program_partial', previous)
        page[section] = after
        check('program_boundary', previous)
    require(page[:SEAL_AT] == desired[:SEAL_AT], 'body read-back failed')

    # The last unit publishes the entire snapshot. Every proper byte prefix
    # and two interleaved bit masks must leave the previous snapshot selected.
    for length in range(UNIT):
        page[SEAL_AT:] = SEAL[:length] + ERASED[:UNIT - length]
        check('seal_prefix', previous)
    for mask in (0x55, 0xaa):
        page[SEAL_AT:] = partial(ERASED[:UNIT], SEAL, mask)
        check('seal_partial', previous)
    page[SEAL_AT:] = SEAL
    check('committed', successor)
    return json.loads(recover(slots)[1][1])


def message(label, fee):
    return b'Sitoshi public flash fixture v1' + label.encode('ascii') + struct.pack('>Q', fee)


def main():
    slots = [bytearray(ERASED), bytearray(ERASED)]
    try:
        recover(slots)
    except RuntimeError as error:
        require(str(error) == 'no committed snapshot', 'unexpected empty-store result')
    else:
        raise RuntimeError('empty storage silently reopened a wallet budget')
    # Explicit enrollment is the only initialization path in this fixture.
    slots[0][:] = image((0, encode_rows([])))
    counts = Counter()
    issued = {}
    calls = 0
    with oqs.Signature('ML-DSA-44') as signer:
        public_key = signer.generate_keypair()
        for label, fee in [('0102', 3000), ('0103', 7280)]:
            rows = json.loads(recover(slots)[1][1])
            require(sum(row['fee'] for row in rows) + fee <= CAP, 'fixture exceeds cap')
            rows.append({'label': label, 'fee': fee, 'signature': None})
            durable = transition(slots, rows, counts)
            request = durable[-1]
            require(request == {'label': label, 'fee': fee, 'signature': None},
                    'provider called without the exact durable reservation')
            signature = signer.sign(message(request['label'], request['fee']))
            calls += 1
            request['signature'] = base64.b64encode(signature).decode('ascii')
            committed = transition(slots, durable, counts)
            receipt = base64.b64decode(committed[-1]['signature'], validate=True)
            require(receipt == signature, 'released receipt differs from provider output')
            issued[label] = receipt

    # Reopen from raw media with only a verification key. Both issued receipts
    # must still be retrievable even after their old physical slot was reused.
    reopened = [bytearray(bytes(page)) for page in slots]
    _, (generation, payload) = recover(reopened)
    rows = json.loads(payload)
    require(generation == 4 and [row['label'] for row in rows] == ['0102', '0103'],
            'reopen lost an issued approval')
    with oqs.Signature('ML-DSA-44') as verifier:
        for row in rows:
            receipt = base64.b64decode(row['signature'], validate=True)
            require(receipt == issued[row['label']], 'reopened receipt changed')
            require(verifier.verify(message(row['label'], row['fee']), receipt, public_key),
                    'reopened signature failed verification')
    reserved = sum(row['fee'] for row in rows)
    require(reserved == CAP, 'reopen changed reserved fees')
    print(json.dumps({'schema': 'sitoshi/sweep-flash-receipt-recovery/1',
                      'scope': 'ordered single-writer flash model with independent erase units; synthetic approval messages',
                      'slot_bytes': SLOT_BYTES, 'program_unit_bytes': UNIT,
                      'recovery_checks_by_phase': dict(counts), 'reserved_sat': reserved,
                      'provider_calls': calls, 'exact_verified_receipts': len(rows),
                      'provider_calls_on_reopen': 0}, sort_keys=True))


if __name__ == '__main__':
    main()
