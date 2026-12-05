"""Offline amount and fee review for the SIT-BIP-0103 wallet experiment.

review() takes the exact unsigned transaction and untrusted parent transactions.
Parent map keys are 32-byte hashes in serialized outpoint order. Both stripped
and witnessed parents are accepted. The result retains the immutable unsigned
bytes and the ordered prevouts for the caller that constructs the signature
message. Display every output, including change. Change recognition, wallet
key enrollment, chain inclusion, unspentness and signing are separate checks.
"""
import hashlib
import json
import statistics
import time
from typing import NamedTuple


MAX_MONEY = 21_000_000 * 100_000_000


class Invalid(ValueError):
    pass


class Output(NamedTuple):
    sats: int
    script: bytes


class Parsed(NamedTuple):
    txid_wire: bytes
    inputs: tuple
    outputs: tuple


class Review(NamedTuple):
    unsigned_tx: bytes
    prevouts: tuple
    outputs: tuple
    fee_sats: int


def require(condition, reason):
    if not condition:
        raise Invalid(reason)


def money(value):
    require(0 <= value <= MAX_MONEY, 'amount outside MoneyRange')
    return value


class Reader:
    def __init__(self, raw):
        require(type(raw) is bytes, 'expected immutable transaction bytes')
        self.raw = raw
        self.pos = 0

    def take(self, width):
        end = self.pos + width
        require(end <= len(self.raw), 'truncated transaction')
        part = self.raw[self.pos:end]
        self.pos = end
        return part

    def integer(self, width):
        return int.from_bytes(self.take(width), 'little')

    def compact(self):
        prefix = self.integer(1)
        if prefix < 253:
            return prefix
        width, minimum = {253: (2, 253), 254: (4, 65536), 255: (8, 1 << 32)}[prefix]
        value = self.integer(width)
        require(value >= minimum, 'noncanonical CompactSize')
        return value

    def item(self):
        return self.take(self.compact())


def sha256d(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def parse(raw, *, unsigned=False):
    r = Reader(raw)
    version = r.take(4)
    body_start = r.pos
    count = r.compact()
    witnessed = count == 0
    if witnessed:
        require(not unsigned, 'unsigned transaction contains witness framing')
        require(r.integer(1) == 1, 'unknown witness flags')
        body_start = r.pos
        count = r.compact()
    require(count > 0, 'no inputs')
    inputs = []
    for _ in range(count):
        inputs.append((r.take(32), r.integer(4)))
        script_sig = r.item()
        require(not unsigned or not script_sig, 'unsigned transaction contains scriptSig')
        r.take(4)
    outputs = []
    total = 0
    for _ in range(r.compact()):
        value = money(r.integer(8))
        total = money(total + value)
        outputs.append(Output(value, r.item()))
    require(outputs, 'no outputs')
    body_end = r.pos
    if witnessed:
        has_stack = False
        for _ in inputs:
            items = r.compact()
            has_stack |= items > 0
            for _ in range(items):
                r.item()
        require(has_stack, 'superfluous witness serialization')
    locktime = r.take(4)
    require(r.pos == len(raw), 'trailing transaction bytes')
    stripped = version + raw[body_start:body_end] + locktime if witnessed else raw
    return Parsed(sha256d(stripped), tuple(inputs), tuple(outputs))


def review(unsigned_tx, parents, claimed_prevouts=None):
    tx = parse(unsigned_tx, unsigned=True)
    require(len(set(tx.inputs)) == len(tx.inputs), 'duplicate outpoint')
    cache = {}
    prevouts = []
    credit = 0
    for txid, index in tx.inputs:
        require((txid, index) != (bytes(32), 0xffffffff), 'coinbase input')
        if txid not in cache:
            require(txid in parents, 'missing parent')
            parent = parse(parents[txid])
            require(parent.txid_wire == txid, 'parent txid mismatch')
            cache[txid] = parent.outputs
        require(index < len(cache[txid]), 'parent output index out of range')
        prevout = cache[txid][index]
        credit = money(credit + prevout.sats)
        prevouts.append(prevout)
    ordered = tuple(prevouts)
    if claimed_prevouts is not None:
        require(ordered == tuple(claimed_prevouts), 'host prevout data disagrees with parent')
    fee = credit - sum(out.sats for out in tx.outputs)
    require(fee >= 0, 'outputs exceed inputs')
    return Review(unsigned_tx, ordered, tx.outputs, fee)


# Independent fixture writer. Parent txids are computed directly on the
# stripped writer output, without using the transaction reader.
def le(value, width):
    return value.to_bytes(width, 'little')


def compact(value):
    if value < 253:
        return bytes([value])
    for prefix, width in ((253, 2), (254, 4), (255, 8)):
        if value < 1 << (width * 8):
            return bytes([prefix]) + le(value, width)
    raise ValueError('CompactSize overflow')


def item(data):
    return compact(len(data)) + data


def serialize(inputs, outputs, stacks=None):
    vin = b''.join(txid + le(index, 4) + item(b'') + le(0xfffffffd, 4) for txid, index in inputs)
    vout = b''.join(le(out.sats, 8) + item(out.script) for out in outputs)
    body = compact(len(inputs)) + vin + compact(len(outputs)) + vout
    version, locktime = le(2, 4), le(0, 4)
    if stacks is None:
        return version + body + locktime
    assert len(stacks) == len(inputs)
    witness = b''.join(compact(len(stack)) + b''.join(item(x) for x in stack) for stack in stacks)
    return version + bytes([0, 1]) + body + witness + locktime


def fixture(group_size):
    # Opaque fixture scripts and witnesses. These parents have no chain history.
    deposits = [Output(100_000 + i, bytes([0, 32]) + sha256d(le(i, 4))) for i in range(32)]
    parents, stripped_parents, points = {}, {}, []
    for start in range(0, len(deposits), group_size):
        source = [(sha256d(b'funding' + le(start, 4)), 0)]
        group = deposits[start:start + group_size]
        stripped = serialize(source, group)
        txid = sha256d(stripped)
        stripped_parents[txid] = stripped
        parents[txid] = serialize(source, group, [(bytes([start]) * 64,)])
        points.extend((txid, i) for i in range(len(group)))
    # Reverse wire input order to catch a signer that follows parent map order.
    points.reverse()
    destinations = (Output(3_000_000, bytes([0, 20]) + b'R' * 20), Output(198_000, bytes([0, 32]) + b'C' * 32))
    return parents, stripped_parents, points, tuple(reversed(deposits)), destinations


def rejected(reason, function, *args):
    try:
        function(*args)
    except Invalid as error:
        assert str(error) == reason, (reason, str(error))
        return
    raise AssertionError('accepted: ' + reason)


def exercise(group_size):
    parents, stripped, points, expected, destinations = fixture(group_size)
    raw = serialize(points, destinations)
    plan = review(raw, parents, expected)
    assert plan == review(raw, stripped)
    assert plan.unsigned_tx == raw and plan.prevouts == expected and plan.outputs == destinations
    assert plan.fee_sats == sum(x.sats for x in expected) - sum(x.sats for x in destinations)
    txid, index = points[0]
    parent = parents[txid]
    assert sha256d(parent) != txid and sha256d(stripped[txid]) == txid
    rejected('missing parent', review, raw, {k: v for k, v in parents.items() if k != txid})
    rejected('parent txid mismatch', review, raw, {**parents, txid: parent[:-4] + le(1, 4)})
    rejected('parent output index out of range', review, serialize([(txid, 0xfffffffe)] + points[1:], destinations), parents)
    rejected('duplicate outpoint', review, serialize([points[1]] + points[1:], destinations), parents)
    rejected('host prevout data disagrees with parent', review, raw, parents, (Output(expected[0].sats + 1, expected[0].script),) + expected[1:])
    rejected('host prevout data disagrees with parent', review, raw, parents, (Output(expected[0].sats, expected[1].script),) + expected[1:])
    rejected('host prevout data disagrees with parent', review, raw, parents, expected[:-1])
    rejected('outputs exceed inputs', review, serialize(points, (Output(MAX_MONEY, b'Q'),)), parents)
    rejected('amount outside MoneyRange', review, serialize(points, (Output(MAX_MONEY, b'Q'), Output(1, b'Q'))), parents)
    rejected('trailing transaction bytes', review, raw + bytes(1), parents)
    rejected('truncated transaction', review, raw[:-1], parents)
    rejected('noncanonical CompactSize', review, raw[:4] + bytes([253, len(points), 0]) + raw[5:], parents)
    rejected('unsigned transaction contains witness framing', review, serialize(points, destinations, [(b'x',)] * len(points)), parents)
    # A different recipient or fee must produce a different review. Both are
    # legitimate transaction proposals until the user chooses which to sign.
    changed = (Output(destinations[0].sats - 1, expected[0].script), destinations[1])
    second = review(serialize(points, changed), parents)
    assert second.outputs == changed and second.fee_sats == plan.fee_sats + 1
    assert second.unsigned_tx != plan.unsigned_tx and plan.outputs == destinations
    elapsed = []
    for _ in range(31):
        begin = time.process_time_ns()
        result = review(raw, parents, expected)
        elapsed.append(time.process_time_ns() - begin)
        assert result == plan
    return {'funding_parents': len(parents), 'spend_inputs': len(points), 'unsigned_tx_B': len(raw),
            'unique_parent_payload_B_witnessed': sum(map(len, parents.values())),
            'unique_parent_payload_B_stripped': sum(map(len, stripped.values())),
            'parent_payload_B_witnessed_if_repeated_per_input': sum(len(parents[key]) for key, _ in points),
            'fee_sats': plan.fee_sats, 'displayed_outputs_sats': [x.sats for x in plan.outputs],
            'median_host_review_cpu_ns_witnessed': statistics.median(elapsed)}


if __name__ == '__main__':
    rows = [exercise(size) for size in (32, 1)]
    assert rows[0]['fee_sats'] == rows[1]['fee_sats']
    assert rows[0]['unique_parent_payload_B_witnessed'] < rows[1]['unique_parent_payload_B_witnessed']
    print(json.dumps({'rows': rows, 'scope': 'Synthetic transactions, raw parent payload bytes excluding transport envelopes, in-memory Python host review. No chain lookup, hardware display, signature generation or consensus activation.'}, indent=2))
    print('PASS authenticated amounts, script matching, fee review and parent serialization controls')
