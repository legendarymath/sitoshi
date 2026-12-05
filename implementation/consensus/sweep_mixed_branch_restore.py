"""Recover a joined sweep from any mix of signed checkpoints and raw ancestry.

Run from the repository root. Inputs are a compatible synthetic Bitcoin history.
The fixture uses one enrolled change script and only equal or singleton splits.
"""
import hashlib
import io
import itertools
import json
import os
import platform
import statistics
import struct
import sys
import tempfile
import time
from functools import lru_cache
from pathlib import Path

import oqs


ALG = 'ML-DSA-44'
SCRIPT = bytes.fromhex('512079be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
BUDGET = 10280
FUNDING_VALUE = 2002000
ROOT = (hashlib.sha256(b'Sitoshi mixed-branch fixture funding').digest(), 0)
OUTPUT = Path(__file__).resolve().parents[2] / 'benchmarks/sweep_mixed_branch_restore.json'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def txid(raw):
    return digest(digest(raw))


def outpoint(point):
    return point[0] + struct.pack('<I', point[1])


def take(stream, count):
    value = stream.read(count)
    check(len(value) == count, 'truncated packet or transaction')
    return value


def byte(stream):
    return take(stream, 1)[0]


def end(stream):
    check(stream.read(1) == b'', 'trailing bytes')


def encode_tx(inputs, amounts):
    # The fixture uses single-byte CompactSize counts, empty scriptSigs and fixed sequences.
    check(0 < len(inputs) < 253 and 0 < len(amounts) < 253, 'fixture counts')
    body = b''.join(outpoint(p) + b'\x00\xff\xff\xff\xff' for p in inputs)
    outputs = b''.join(struct.pack('<Q', v) + bytes([len(SCRIPT)]) + SCRIPT for v in amounts)
    return b'\x02\x00\x00\x00' + bytes([len(inputs)]) + body + bytes([len(amounts)]) + outputs + bytes(4)


def decode_tx(raw):
    stream = io.BytesIO(raw)
    check(take(stream, 4) == b'\x02\x00\x00\x00', 'version')
    count = byte(stream)
    check(0 < count < 253, 'input count')
    inputs = []
    for _ in range(count):
        inputs.append((take(stream, 32), int.from_bytes(take(stream, 4), 'little')))
        check(take(stream, 5) == b'\x00\xff\xff\xff\xff', 'fixture input encoding')
    check(len(set(inputs)) == len(inputs), 'duplicate input')
    count = byte(stream)
    check(0 < count < 253, 'output count')
    amounts = []
    for _ in range(count):
        amounts.append(int.from_bytes(take(stream, 8), 'little'))
        check(take(stream, byte(stream)) == SCRIPT, 'change script')
    check(take(stream, 4) == bytes(4), 'locktime')
    end(stream)
    return inputs, amounts


def packet(records, receipts):
    # Archive framing is local to this benchmark. Transaction IDs are derived from the wire bytes.
    parts = [b'MBR1', bytes([len(records)])]
    for _, raw in sorted(records.items()):
        parts.extend((struct.pack('<H', len(raw)), raw))
    parts.append(bytes([len(receipts)]))
    for point, receipt in sorted(receipts.items()):
        parts.extend((outpoint(point), struct.pack('<H', len(receipt)), receipt))
    return b''.join(parts)


def unpack(data):
    stream = io.BytesIO(data)
    check(take(stream, 4) == b'MBR1', 'archive version')
    records = {}
    for _ in range(byte(stream)):
        raw = take(stream, int.from_bytes(take(stream, 2), 'little'))
        ident = txid(raw)
        check(ident not in records, 'duplicate parent')
        records[ident] = raw
    receipts = {}
    for _ in range(byte(stream)):
        point = (take(stream, 32), int.from_bytes(take(stream, 4), 'little'))
        check(point not in receipts, 'duplicate receipt')
        receipts[point] = take(stream, int.from_bytes(take(stream, 2), 'little'))
    end(stream)
    return records, receipts


def enrollment(pk):
    return digest(b'Sitoshi/mixed-restore/fixture-enrollment/v1\x00' + pk + outpoint(ROOT) + struct.pack('<QQ', FUNDING_VALUE, BUDGET) + SCRIPT)


def receipt_message(pin, point, carry_bytes):
    return b'Sitoshi/mixed-restore/checkpoint/v1\x00' + pin + outpoint(point) + carry_bytes


def reviewer(data, pk, verifier):
    records, receipts = unpack(data)
    pin = enrollment(pk)

    @lru_cache(maxsize=None)
    def state(point):
        if point == ROOT:
            return FUNDING_VALUE, BUDGET
        raw = records.get(point[0])
        check(raw is not None, 'missing parent')
        inputs, amounts = decode_tx(raw)
        check(point[1] < len(amounts), 'output index')
        if point in receipts:
            receipt = receipts[point]
            width = verifier.details['length_signature']
            check(len(receipt) == 8 + width, 'receipt width')
            field = receipt[:8]
            check(verifier.verify(receipt_message(pin, point, field), receipt[8:], pk), 'checkpoint signature')
            carry = int.from_bytes(field, 'little')
            check(carry <= min(BUDGET, amounts[point[1]]), 'checkpoint range')
            return amounts[point[1]], carry
        values = [state(p) for p in inputs]
        available = remaining(values, amounts)
        # This workload deliberately avoids depending on a wallet-specific rounding convention.
        check(len(set(amounts)) == 1 and available % len(amounts) == 0, 'fixture requires exact equal split')
        return amounts[point[1]], available // len(amounts)

    return state


def remaining(values, outputs):
    fee = sum(amount for amount, _ in values) - sum(outputs)
    allowance = sum(carry for _, carry in values)
    check(0 <= fee <= allowance <= BUDGET, 'fee outside allowance')
    return allowance - fee


def review(data, child, pk, verifier):
    state = reviewer(data, pk, verifier)
    inputs, amounts = decode_tx(child)
    return remaining([state(p) for p in inputs], amounts)


def fixture():
    records = {}

    def store(inputs, amounts):
        raw = encode_tx(inputs, amounts)
        ident = txid(raw)
        records[ident] = raw
        return ident

    split = store([ROOT], [1000000, 1000000])
    tips = []
    for index, depth in enumerate((4, 40)):
        point = (split, index)
        amount = 1000000
        for _ in range(depth):
            amount -= 50
            point = (store([point], [amount]), 0)
        tips.append(point)
    return records, tips


def recovery_packet(all_records, tips, checkpoints):
    needed = {}

    def visit(point):
        if point == ROOT:
            return
        raw = all_records[point[0]]
        needed[point[0]] = raw
        if point not in checkpoints:
            for previous in decode_tx(raw)[0]:
                visit(previous)

    for point in tips:
        visit(point)
    return packet(needed, checkpoints)


def must_refuse(action, reason):
    try:
        action()
    except ValueError as exc:
        check(str(exc) == reason, 'unexpected refusal: ' + str(exc))
        return reason
    raise AssertionError('accepted case requiring refusal: ' + reason)


def run():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    records, tips = fixture()
    full = packet(records, {})
    with oqs.Signature(ALG) as signer, oqs.Signature(ALG) as verifier:
        pk = signer.generate_keypair()
        pinned = enrollment(pk)
        history = reviewer(full, pk, verifier)
        signed = {}
        for point in tips:
            _, carry = history(point)
            field = struct.pack('<Q', carry)
            signed[point] = field + signer.sign(receipt_message(pinned, point, field))
        # Independent accounting from the constructed payments, without walking the archive.
        paid = 2000 + (4 + 40) * 50
        limit = BUDGET - paid
        joined_value = FUNDING_VALUE - paid
        exact = encode_tx(tips, [joined_value - limit])
        over = encode_tx(tips, [joined_value - limit - 1])
        under = encode_tx(tips, [joined_value - limit + 1])
        rows = []
        for flags in itertools.product((False, True), repeat=2):
            chosen = {p: signed[p] for p, flag in zip(tips, flags) if flag}
            data = recovery_packet(records, tips, chosen)
            parents, receipts = unpack(data)
            check(review(data, exact, pk, verifier) == 0, 'exact fee')
            check(review(data, under, pk, verifier) == 1, 'one sat left')
            must_refuse(lambda: review(data, over, pk, verifier), 'fee outside allowance')
            rows.append({'short_checkpoint': flags[0], 'long_checkpoint': flags[1], 'parent_records': len(parents), 'signed_receipts': len(receipts), 'packet_bytes': len(data), 'samples': [], 'data': data})
        check(rows[0]['data'] == full, 'history coverage')
        check(len({r['parent_records'] for r in rows}) == 4, 'branch pruning coverage')
        # Interleave warmed reviews. Each review constructs a fresh archive index and state cache.
        for trial in range(32):
            for offset in range(len(rows)):
                row = rows[(trial + offset) % len(rows)]
                start = time.thread_time_ns()
                result = review(row['data'], exact, pk, verifier)
                elapsed = time.thread_time_ns() - start
                check(result == 0, 'timed fee decision')
                row['samples'].append(elapsed)
        for row in rows:
            row.pop('data')
            samples = row.pop('samples')
            row['review_thread_ns'] = samples
            row['median_review_thread_ns'] = statistics.median(samples)
        both = recovery_packet(records, tips, signed)
        parents, receipts = unpack(both)
        wrong = dict(receipts)
        wrong[tips[0]] = receipts[tips[1]]
        swapped = packet(parents, wrong)
        missing = dict(parents)
        del missing[tips[0][0]]
        incomplete = packet(missing, receipts)
        controls = {'other_branch_receipt': must_refuse(lambda: review(swapped, exact, pk, verifier), 'checkpoint signature'), 'receipt_without_parent': must_refuse(lambda: review(incomplete, exact, pk, verifier), 'missing parent')}
        with oqs.Signature(ALG) as other:
            other_pk = other.generate_keypair()
            controls['different_enrollment_key'] = must_refuse(lambda: review(both, exact, other_pk, verifier), 'checkpoint signature')
    return {'schema': 'sitoshi/mixed-branch-restore/1', 'algorithm': ALG, 'fixture_depths': [4, 40], 'original_budget_sat': BUDGET, 'prior_fees_sat': paid, 'accepted_join_fee_sat': limit, 'refused_join_fee_sat': limit + 1, 'common_child_bytes': len(exact), 'measurements': rows, 'negative_controls': controls, 'cpu_affinity': cpu, 'host_arch': platform.machine(), 'python_version': sys.version.split()[0], 'clock': 'thread_time_ns', 'source_sha256': digest(Path(__file__).read_bytes()).hex(), 'scope': 'Packet bytes include all supplied stripped parents, receipts and archive framing. The child and independently trusted enrollment are common to all cases and excluded from packet bytes. Timings include decoding, indexing, signature verification and reviewing the joined payment. The fixture assumes compatible confirmed ancestry. Checkpoints are issued by a software-held enrolled key using the full-history result. Chain membership, physical key isolation and integrated sweep signing are outside this measurement.'}


def main():
    result = run()
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=OUTPUT.parent, delete=False) as f:
        tmp = Path(f.name)
        json.dump(result, f, indent=2, allow_nan=False)
        f.write('\n')
    try:
        check(json.loads(tmp.read_text(encoding='utf-8')) == result, 'dataset round trip')
        os.replace(tmp, OUTPUT)
    finally:
        tmp.unlink(missing_ok=True)
    summary = [{k: v for k, v in row.items() if k != 'review_thread_ns'} for row in result['measurements']]
    print(json.dumps({'dataset': 'benchmarks/' + OUTPUT.name, 'sha256': digest(OUTPUT.read_bytes()).hex(), 'accepted_join_fee_sat': result['accepted_join_fee_sat'], 'refused_join_fee_sat': result['refused_join_fee_sat'], 'negative_controls': result['negative_controls'], 'measurements': summary}, sort_keys=True))


if __name__ == '__main__':
    main()
