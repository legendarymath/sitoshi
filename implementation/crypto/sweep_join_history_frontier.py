"""Replay stripped parents before issuing a sweep fee checkpoint.

The caller supplies the original enrollment and the txid being reviewed. The
archive supplies length-prefixed stripped transactions in dependency order.
Each accepted input removes one live outpoint. Each eligible output receives
only its share of the allowance of the inputs that transaction actually spent.
The result is an issuer input, with no new checkpoint or signature encoding.
"""
import gc
import hashlib
import io
import json
import platform
import statistics
import struct
import time
import tracemalloc
from dataclasses import dataclass


MAX_MONEY = 21_000_000 * 100_000_000
MAX_RECORD = 32_768
MAX_RECORDS = 8_192
MAX_LIVE = 128
CHANGE = bytes.fromhex('512079be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
RECIPIENT = bytes.fromhex('5120c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5')


class Refusal(ValueError):
    pass


def txhash(raw):
    return hashlib.sha256(hashlib.sha256(raw).digest()).digest()


def read_exact(stream, count):
    data = stream.read(count)
    if len(data) != count:
        raise Refusal('truncated record')
    return data


def small_size(stream, upper):
    # Every supported count and script length fits the one-byte CompactSize form.
    n = read_exact(stream, 1)[0]
    if n > upper:
        raise Refusal('unsupported count or script length')
    return n


def parse(raw):
    stream = io.BytesIO(raw)
    if read_exact(stream, 4) != struct.pack('<i', 2):
        raise Refusal('transaction version')
    inputs = []
    for _ in range(small_size(stream, 32)):
        prevout = read_exact(stream, 36)
        if read_exact(stream, 1) != b'\x00':
            raise Refusal('nonempty scriptSig')
        read_exact(stream, 4)
        inputs.append(prevout)
    outputs = []
    for _ in range(small_size(stream, 32)):
        amount = struct.unpack('<Q', read_exact(stream, 8))[0]
        script = read_exact(stream, small_size(stream, 80))
        outputs.append((amount, script))
    read_exact(stream, 4)
    if not inputs or not outputs or stream.read(1):
        raise Refusal('transaction framing')
    if sum(amount for amount, _ in outputs) > MAX_MONEY:
        raise Refusal('output amount')
    return inputs, outputs


@dataclass(frozen=True)
class Enrollment:
    outpoint: bytes
    amount: int
    cap: int
    change_script: bytes


ROOT = Enrollment(txhash(b'Sitoshi frontier fixture funding') + bytes(4), 20_000_000, 10_280, CHANGE)


def review(enrollment, archive, target):
    if len(enrollment.outpoint) != 36 or not 0 <= enrollment.cap <= enrollment.amount <= MAX_MONEY:
        raise Refusal('invalid enrollment')
    stream = io.BytesIO(archive)
    live = {enrollment.outpoint: (enrollment.amount, enrollment.cap)}
    peak_live = 1
    records = 0
    last_hash = None
    last_carry = None
    while True:
        prefix = stream.read(4)
        if not prefix:
            break
        if len(prefix) != 4:
            raise Refusal('truncated record')
        size = struct.unpack('<I', prefix)[0]
        if not 1 <= size <= MAX_RECORD or records >= MAX_RECORDS:
            raise Refusal('archive work limit')
        raw = read_exact(stream, size)
        inputs, outputs = parse(raw)
        amount_in = allowance_in = 0
        for outpoint in inputs:
            coin = live.pop(outpoint, None)
            if coin is None:
                raise Refusal('input absent from live enrollment')
            amount_in += coin[0]
            allowance_in += coin[1]
        fee = amount_in - sum(amount for amount, _ in outputs)
        if not 0 <= fee <= allowance_in:
            raise Refusal('fee exceeds available funds or allowance')
        carry = allowance_in - fee
        eligible = [(i, amount) for i, (amount, script) in enumerate(outputs) if script == enrollment.change_script]
        eligible_value = sum(amount for _, amount in eligible)
        if not eligible_value:
            raise Refusal('no eligible change value')
        if len(live) + len(eligible) > MAX_LIVE:
            raise Refusal('live outpoint limit')
        digest = txhash(raw)
        for index, amount in eligible:
            share, remainder = divmod(carry * amount, eligible_value)
            if remainder:
                raise Refusal('fixture requires an exactly divisible split')
            output = digest + struct.pack('<I', index)
            if output in live:
                raise Refusal('duplicate live output')
            live[output] = (amount, share)
        peak_live = max(peak_live, len(live))
        records += 1
        last_hash, last_carry = digest, carry
    if records == 0 or last_hash != target:
        raise Refusal('reviewed transaction does not match target')
    return last_carry, records, peak_live


def transaction(inputs, outputs):
    raw = bytearray(struct.pack('<iB', 2, len(inputs)))
    for outpoint in inputs:
        raw.extend(outpoint + b'\x00' + struct.pack('<I', 0xfffffffd))
    raw.append(len(outputs))
    for amount, script in outputs:
        raw.extend(struct.pack('<QB', amount, len(script)) + script)
    raw.extend(bytes(4))
    return bytes(raw)


def outpoint(raw, index=0):
    return txhash(raw) + struct.pack('<I', index)


def frame(raw):
    return struct.pack('<I', len(raw)) + raw


def fixture(rounds):
    history = bytearray()
    prev, value = ROOT.outpoint, ROOT.amount
    for _ in range(rounds):
        # The two-satoshi split fee and the recipient output leave equal change.
        part = (value - 2 - 100) // 2
        split = transaction([prev], [(part, CHANGE), (100, RECIPIENT), (part, CHANGE)])
        left = transaction([outpoint(split, 0)], [(part - 1, CHANGE)])
        right = transaction([outpoint(split, 2)], [(part - 1, CHANGE)])
        value = 2 * (part - 1) - 2
        join = transaction([outpoint(right), outpoint(left)], [(value, CHANGE)])
        for raw in (split, left, right, join):
            history.extend(frame(raw))
        prev = outpoint(join)
    return bytes(history), prev, value


def refused(label, enrollment, wire, target, expected):
    try:
        review(enrollment, wire, target)
    except Refusal as error:
        if str(error) != expected:
            raise AssertionError((label, str(error), expected)) from error
        return label
    raise AssertionError('unexpected acceptance: ' + label)


def main():
    rows = []
    refusals = []
    for rounds in (1, 16, 128, 1024):
        wire, tip, value = fixture(rounds)
        # Independent accounting: each round pays 2 + 1 + 1 + 2 in fees.
        expected = ROOT.cap - 6 * rounds
        observed = review(ROOT, wire, tip[:32])
        if observed != (expected, 4 * rounds, 2):
            raise AssertionError((rounds, observed))
        exact = transaction([tip], [(value - expected, CHANGE)])
        over = transaction([tip], [(value - expected - 1, CHANGE)])
        if review(ROOT, wire + frame(exact), txhash(exact))[0] != 0:
            raise AssertionError('exact fee did not exhaust allowance')
        refusals.append(refused(f'one sat over at {rounds} rounds', ROOT, wire + frame(over), txhash(over), 'fee exceeds available funds or allowance'))
        samples = []
        for _ in range(7):
            start = time.thread_time_ns()
            review(ROOT, wire, tip[:32])
            samples.append(time.thread_time_ns() - start)
        gc.collect()
        tracemalloc.start()
        try:
            review(ROOT, wire, tip[:32])
            peak = tracemalloc.get_traced_memory()[1]
        finally:
            tracemalloc.stop()
        rows.append(dict(rounds=rounds, replayed_parents=observed[1], peak_live_outpoints=observed[2], framed_archive_bytes=len(wire), reconstructed_carry_sat=expected, peak_python_bytes=peak, median_review_thread_ns=statistics.median(samples)))

    wire, tip, _ = fixture(1)
    stream = io.BytesIO(wire)
    split, left, right, join = [read_exact(stream, struct.unpack('<I', read_exact(stream, 4))[0]) for _ in range(4)]
    def packet(*parents):
        return b''.join(frame(parent) for parent in parents)
    absent = 'input absent from live enrollment'
    for label, parents in [('missing sibling', (split, left, join)), ('stale parent replay', (split, left, left, right, join)), ('join before sibling', (split, left, join, right))]:
        refusals.append(refused(label, ROOT, packet(*parents), tip[:32], absent))
    swapped = review(ROOT, packet(split, right, left, join), tip[:32])
    if swapped != review(ROOT, wire, tip[:32]):
        raise AssertionError('independent sibling order changed decision')
    # The right branch stays live while the left is reviewed. Its allowance
    # must never enter the result returned for the left transaction.
    left_only = review(ROOT, packet(split, left), txhash(left))[0]
    if left_only != (ROOT.cap - 2) // 2 - 1:
        raise AssertionError('unspent sibling contributed to target allowance')
    refusals.append(refused('wrong target', ROOT, wire, txhash(left), 'reviewed transaction does not match target'))
    refusals.append(refused('archive truncation', ROOT, wire[:-1], tip[:32], 'truncated record'))
    print(json.dumps(dict(schema='sitoshi/sweep-join-history-frontier/1', python=platform.python_version(), machine=platform.machine(), source_sha256=hashlib.sha256(__import__('pathlib').Path(__file__).read_bytes()).hexdigest(), rows=rows, negative_controls=refusals, partial_branch_carry_sat=left_only, scope='Single independently pinned root and change script. Synthetic stripped transactions, exactly divisible splits, bounded live set. Allocation excludes the prebuilt archive. No chain membership, checkpoint key custody, production signature, physical RAM or general S10 rounding claim.'), sort_keys=True))


if __name__ == '__main__':
    main()
