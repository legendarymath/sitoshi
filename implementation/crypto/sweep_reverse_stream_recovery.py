"""Recover the fee allowance of a single-input, single-change sweep lineage.

The caller supplies an independently trusted enrollment and the exact unsigned
transaction under review. The untrusted archive returns stripped parents from
newest to oldest. Each record is prefixed by a harness-only uint16 LE length.
This wallet policy covers version 2 transactions with one native witness input,
an empty scriptSig and up to eight short output scripts. Additional funding,
split change and new enrollments require a different review path.
"""

import hashlib
import io
import json
import statistics
import struct
import time
import tracemalloc
from dataclasses import dataclass


MAX_MONEY = 21_000_000 * 100_000_000
MAX_RECORD = 1024


class Refused(ValueError):
    pass


def exact(stream, size):
    data = stream.read(size)
    if len(data) != size:
        raise Refused('truncated evidence')
    return data


def txid(raw):
    # Digest bytes are already in outpoint wire order.
    return hashlib.sha256(hashlib.sha256(raw).digest()).digest()


@dataclass(frozen=True)
class Enrollment:
    outpoint: bytes
    amount: int
    cap: int
    change_script: bytes

    def __post_init__(self):
        if len(self.outpoint) != 36 or not 0 <= self.cap <= self.amount <= MAX_MONEY:
            raise ValueError('invalid trusted enrollment')
        if not 1 <= len(self.change_script) <= 80:
            raise ValueError('invalid enrolled script')


@dataclass(frozen=True)
class Spend:
    prevout: bytes
    total_out: int
    change_index: int | None
    change_value: int


def parse(raw, change_script):
    if len(raw) > MAX_RECORD:
        raise Refused('transaction size')
    stream = io.BytesIO(raw)
    if exact(stream, 5) != b'\x02\x00\x00\x00\x01':
        raise Refused('single-input stripped v2 required')
    prevout = exact(stream, 36)
    if exact(stream, 1) != b'\x00':
        raise Refused('nonempty scriptSig')
    exact(stream, 4)  # sequence remains committed by txid
    count = exact(stream, 1)[0]
    if not 1 <= count <= 8:
        raise Refused('output count')
    total = 0
    change_index = None
    change_value = 0
    for index in range(count):
        value = int.from_bytes(exact(stream, 8), 'little')
        total += value
        if total > MAX_MONEY:
            raise Refused('output value')
        width = exact(stream, 1)[0]
        if width > 80:
            raise Refused('output script size')
        if exact(stream, width) == change_script:
            if change_index is not None:
                raise Refused('split change')
            change_index, change_value = index, value
    exact(stream, 4)  # locktime remains committed by txid
    if stream.read(1):
        raise Refused('trailing transaction bytes')
    return Spend(prevout, total, change_index, change_value)


def review(enrollment, candidate, archive, parent_limit):
    """Return the fee decision for these candidate bytes under one pinned root."""
    current = parse(candidate, enrollment.change_script)
    candidate_id = txid(candidate)
    parents = archive_bytes = total_fee = 0
    candidate_fee = candidate_input = None
    while True:
        at_root = current.prevout == enrollment.outpoint
        if at_root:
            input_value = enrollment.amount
        else:
            if parents >= parent_limit:
                raise Refused('review work limit')
            size = int.from_bytes(exact(archive, 2), 'little')
            if not 1 <= size <= MAX_RECORD:
                raise Refused('parent record size')
            raw = exact(archive, size)
            if txid(raw) != current.prevout[:32]:
                raise Refused('parent txid')
            parent = parse(raw, enrollment.change_script)
            vout = int.from_bytes(current.prevout[32:], 'little')
            if parent.change_index != vout:
                raise Refused('prevout is not enrolled change')
            input_value = parent.change_value
            archive_bytes += 2 + size
            parents += 1
        fee = input_value - current.total_out
        if fee < 0:
            raise Refused('negative fee')
        if candidate_fee is None:
            candidate_fee, candidate_input = fee, input_value
        total_fee += fee
        if total_fee > enrollment.cap:
            raise Refused('lineage fee cap')
        if at_root:
            break
        current = parent
    if archive.read(1):
        raise Refused('extra evidence')
    ancestor_fee = total_fee - candidate_fee
    return {
        'candidate_txid': candidate_id[::-1].hex(), 'parents': parents,
        'archive_bytes': archive_bytes, 'candidate_fee_sat': candidate_fee,
        'ancestor_fee_sat': ancestor_fee, 'compatible_fee_sat': total_fee,
        'available_before_candidate_sat': min(candidate_input, enrollment.cap - ancestor_fee),
    }


def encode(prevout, outputs):
    raw = bytearray(struct.pack('<iB', 2, 1) + prevout + b'\x00' + struct.pack('<I', 0xfffffffd))
    raw.append(len(outputs))
    for amount, script in outputs:
        raw.extend(struct.pack('<QB', amount, len(script)) + script)
    return bytes(raw) + bytes(4)


def record(raw):
    return struct.pack('<H', len(raw)) + raw


CHANGE = b'\x00\x20' + hashlib.sha256(b'enrolled change fixture').digest()
PAY = b'\x00\x20' + hashlib.sha256(b'outside recipient fixture').digest()
ROOT = Enrollment(hashlib.sha256(b'pinned funding fixture').digest() + bytes(4), 5_000_000, 10_280, CHANGE)


def fixture(depth):
    outpoint, amount = ROOT.outpoint, ROOT.amount
    records = []
    for hop in range(depth):
        amount -= 1203  # independent oracle: 1,200 paid out, 3 paid in fees
        outputs = [(1200, PAY), (amount, CHANGE)]
        index = 1
        if hop % 2:
            outputs.reverse()
            index = 0
        raw = encode(outpoint, outputs)
        records.append(record(raw))
        outpoint = txid(raw) + struct.pack('<I', index)
    remaining = ROOT.cap - 3 * depth
    candidate = encode(outpoint, [(amount - remaining, PAY)])
    one_over = encode(outpoint, [(amount - remaining - 1, PAY)])
    return candidate, one_over, b''.join(reversed(records))


def must_refuse(label, reason, candidate, archive, limit):
    try:
        review(ROOT, candidate, io.BytesIO(archive), limit)
    except Refused as err:
        if str(err) != reason:
            raise AssertionError((label, reason, str(err))) from err
        return label
    raise AssertionError('unexpected acceptance: ' + label)


def semantic_controls():
    good, _, history = fixture(2)
    size = 2 + int.from_bytes(history[:2], 'little')
    altered = bytearray(history)
    altered[size - 1] ^= 1
    base = encode(ROOT.outpoint, [(1000, PAY), (ROOT.amount - 1003, CHANGE)])
    wrong_vout = encode(txid(base) + bytes(4), [(999, PAY)])
    split = encode(ROOT.outpoint, [(2000, CHANGE), (ROOT.amount - 2003, CHANGE)])
    split_child = encode(txid(split) + bytes(4), [(1999, PAY)])
    creates_value = encode(ROOT.outpoint, [(ROOT.amount + 1, CHANGE)])
    inflated_child = encode(txid(creates_value) + bytes(4), [(ROOT.amount, PAY)])
    cases = [
        ('changed parent', 'parent txid', good, bytes(altered), 2),
        ('wrong order', 'parent txid', good, history[size:] + history[:size], 2),
        ('missing oldest parent', 'truncated evidence', good, history[:size], 2),
        ('short record', 'truncated evidence', good, history[:-1], 2),
        ('archive suffix', 'extra evidence', good, history + b'\x00', 2),
        ('work exhaustion', 'review work limit', good, history, 1),
        ('recipient output', 'prevout is not enrolled change', wrong_vout, record(base), 1),
        ('two enrolled outputs', 'split change', split_child, record(split), 1),
        ('negative ancestor fee', 'negative fee', inflated_child, record(creates_value), 1),
    ]
    return [must_refuse(*case) for case in cases]


def main():
    controls = semantic_controls()
    rows = []
    for depth in (0, 9, 33, 256, 1024):
        candidate, one_over, payload = fixture(depth)
        stream = io.BytesIO(payload)  # archive storage belongs to the host
        timings = []
        for _ in range(5):
            stream.seek(0)
            start = time.perf_counter_ns()
            result = review(ROOT, candidate, stream, depth)
            timings.append(time.perf_counter_ns() - start)
        stream.seek(0)
        tracemalloc.start()
        try:
            reviewed = review(ROOT, candidate, stream, depth)
            _, peak = tracemalloc.get_traced_memory()
        finally:
            tracemalloc.stop()
        expected = (depth, len(payload), 3 * depth, ROOT.cap - 3 * depth, ROOT.cap)
        observed = tuple(result[k] for k in ('parents', 'archive_bytes', 'ancestor_fee_sat', 'available_before_candidate_sat', 'compatible_fee_sat'))
        if reviewed != result or observed != expected or result['candidate_fee_sat'] != ROOT.cap - 3 * depth:
            raise AssertionError((observed, expected))
        must_refuse('one sat over', 'lineage fee cap', one_over, payload, depth)
        rows.append({**result, 'peak_traced_review_bytes': peak,
                     'median_review_ms': round(statistics.median(timings) / 1_000_000, 4)})
    print(json.dumps({'schema': 'sitoshi/reverse-stream-fee-recovery/1', 'rows': rows,
                      'semantic_refusals': controls, 'one_sat_boundary_passes': len(rows),
                      'scope': 'Synthetic stripped Bitcoin transactions. One trusted root, one input per spend, one eligible change output per ancestor. Archive bytes include all record prefixes. Allocation excludes host archive storage and interpreter startup. Spend signatures, chain membership, hardware RAM and physical timing are outside this test.'}, sort_keys=True))


if __name__ == '__main__':
    main()
