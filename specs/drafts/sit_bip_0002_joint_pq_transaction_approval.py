"""Experimental transaction-wide second approval for SIT-BIP-0002 / 0103 research.

Scope: one homogeneous group containing every input, one ordinary payment output,
fixed transaction version 2, locktime 0 and sequence 0xfffffffd. Each fixture
prevout supplies an authenticated amount and 32-byte policy commitment. No
Bitcoin witness version, leaf version, opcode or sighash number is allocated.

Authorization wire layout, in transaction input order:
  Every input starts with [local_pk, local_sig]. Input zero next carries the
  shared_pk for a dual profile. In 'each' mode every input then carries a
  shared_sig. In 'group' mode only input zero carries a shared_sig. 'single'
  carries the local fields only. Each input starts with its CompactSize item
  count. Each item has its minimal CompactSize byte length. Exact algorithm
  sizes and complete consumption are required. Input zero is selected by
  position, with no witness-supplied selector. Counts below include these
  fields and exclude scripts, control blocks and transaction framing.

The code below specifies the experimental preimages byte for byte. The
transaction digest covers every ordered outpoint, amount, policy commitment,
sequence and output. The policy fixes both key roles and the approval mode.
Local and repeated second approvals sign an indexed digest. The group signer
approves the entire transaction in a separate domain. Key references and a
shared signature are authorized only within this one transaction.
"""
import hashlib
import json
import os
import statistics
import time
from dataclasses import dataclass, replace

import oqs


MAYO = 'MAYO-1'
SQI = 'SQIsign-p324-3'
FALCON = 'Falcon-padded-512'
SIZES = {MAYO: (1456, 464), SQI: (83, 200), FALCON: (897, 666)}
GRID = (1, 8, 32, 64)


def u32(value):
    return value.to_bytes(4, 'little')


def u64(value):
    return value.to_bytes(8, 'little')


def cs(value):
    if 0 <= value < 253:
        return bytes([value])
    if 253 <= value <= 65535:
        return b'\xfd' + value.to_bytes(2, 'little')
    raise ValueError('outside experiment framing range')


def h(label, data):
    return hashlib.sha256(b'Sitoshi/JointTx/1\x00' + label + b'\x00' + data).digest()


@dataclass(frozen=True)
class Rule:
    local: str
    shared: str
    mode: str

    def wire(self):
        return ('/'.join((self.local, self.shared, self.mode))).encode('ascii')


@dataclass(frozen=True)
class Coin:
    outpoint: bytes
    amount: int
    policy: bytes

    def wire(self):
        return self.outpoint + u64(self.amount) + self.policy + u32(0xfffffffd)


RULES = [Rule(local, shared, mode) for local, shared in ((MAYO, SQI), (SQI, MAYO))
         for mode in ('each', 'group')] + [Rule(FALCON, '', 'single')]


def commitment(rule, local_pk, shared_id):
    return h(b'policy', rule.wire() + b'\x00' + h(b'local-key', local_pk) + shared_id)


def payment_output(value):
    script = b'\x51\x20' + h(b'recipient', b'fixture')
    return u64(value) + cs(len(script)) + script


def tx_digest(rule, coins, output):
    body = u32(2) + u32(0) + cs(len(coins)) + b''.join(c.wire() for c in coins)
    return h(b'tx', rule.wire() + b'\x00' + body + cs(1) + output)


def approval(digest, role, index=None):
    return h(role, digest if index is None else digest + u32(index))


def frame(items):
    return cs(len(items)) + b''.join(cs(len(item)) + item for item in items)


def layout(rule, index):
    lengths = list(SIZES[rule.local])
    if rule.shared:
        pk_size, sig_size = SIZES[rule.shared]
        if index == 0:
            lengths.append(pk_size)
        if index == 0 or rule.mode == 'each':
            lengths.append(sig_size)
    return lengths


def parse(raw, lengths):
    count = cs(len(lengths))
    if not raw.startswith(count):
        raise ValueError('item count')
    pos = len(count)
    items = []
    for length in lengths:
        prefix = cs(length)
        if not raw.startswith(prefix, pos):
            raise ValueError('item length')
        pos += len(prefix)
        end = pos + length
        if end > len(raw):
            raise ValueError('short item')
        items.append(raw[pos:end])
        pos = end
    if pos != len(raw):
        raise ValueError('trailing bytes')
    return items


def new_key(alg):
    with oqs.Signature(alg) as signer:
        pk = signer.generate_keypair()
        assert len(pk) == SIZES[alg][0]
        return pk, signer.export_secret_key()


def sign(alg, key, msg):
    with oqs.Signature(alg, secret_key=key[1]) as signer:
        sig = signer.sign(msg)
    assert len(sig) == SIZES[alg][1]
    return sig


def make_case(rule, local_keys, shared_key):
    shared_id = h(b'shared-key', shared_key[0]) if shared_key else b''
    coins = [Coin(h(b'funding', u32(i)) + u32(0), 100000 + i,
                  commitment(rule, key[0], shared_id)) for i, key in enumerate(local_keys)]
    output = payment_output(sum(c.amount for c in coins) - 1000)
    digest = tx_digest(rule, coins, output)
    records = []
    for i, key in enumerate(local_keys):
        items = [key[0], sign(rule.local, key, approval(digest, b'local', i))]
        if shared_key and i == 0:
            items.append(shared_key[0])
        if rule.mode == 'each':
            items.append(sign(rule.shared, shared_key, approval(digest, b'second-input', i)))
        elif rule.mode == 'group' and i == 0:
            items.append(sign(rule.shared, shared_key, approval(digest, b'second-group')))
        records.append(frame(items))
    return coins, output, records


def verify(rule, coins, output, records, backends):
    if not coins or len(records) != len(coins):
        return False
    try:
        rows = [parse(raw, layout(rule, i)) for i, raw in enumerate(records)]
    except ValueError:
        return False
    shared_pk = rows[0][2] if rule.shared else b''
    shared_id = h(b'shared-key', shared_pk) if rule.shared else b''
    digest = tx_digest(rule, coins, output)
    for i, (coin, row) in enumerate(zip(coins, rows)):
        if coin.policy != commitment(rule, row[0], shared_id):
            return False
        if not backends[rule.local].verify(approval(digest, b'local', i), row[1], row[0]):
            return False
        if rule.mode == 'each':
            message = approval(digest, b'second-input', i)
        elif rule.mode == 'group' and i == 0:
            message = approval(digest, b'second-group')
        else:
            continue
        if not backends[rule.shared].verify(message, row[-1], shared_pk):
            return False
    return True


def controls(rule, case, backends, local_keys, shared_key):
    coins, output, records = case
    def accepted(c=coins, o=output, r=records):
        return verify(rule, c, o, r, backends)

    assert accepted()
    other_output = payment_output(sum(c.amount for c in coins) - 1001)
    other_digest = tx_digest(rule, coins, other_output)
    assert not accepted(o=other_output)
    assert not accepted(c=[replace(coins[0], amount=coins[0].amount + 1), *coins[1:]])
    assert not accepted(r=[records[0] + b'\x00', *records[1:]])
    assert not accepted(r=[b'\xfd' + records[0][0:1] + b'\x00' + records[0][1:], *records[1:]])
    last = len(coins) - 1
    row = parse(records[last], layout(rule, last))
    row[1] = sign(rule.local, local_keys[last], approval(other_digest, b'local', last))
    assert not accepted(r=[*records[:last], frame(row)])
    if shared_key:
        first = parse(records[0], layout(rule, 0))
        other_msg = (approval(other_digest, b'second-group') if rule.mode == 'group'
                     else approval(other_digest, b'second-input', 0))
        first[-1] = sign(rule.shared, shared_key, other_msg)
        assert not accepted(r=[frame(first), *records[1:]])
        assert not accepted(r=[frame(first[:-1]), *records[1:]])
        # Verify the shared signer's binding independently of the local checks.
        actual = parse(records[0], layout(rule, 0))[-1]
        assert not backends[rule.shared].verify(other_msg, actual, shared_key[0])
        if last:
            changed = coins[:last] + [replace(coins[last], policy=h(b'other-policy', b''))]
            changed_digest = tx_digest(rule, changed, output)
            msg = (approval(changed_digest, b'second-group') if rule.mode == 'group'
                   else approval(changed_digest, b'second-input', 0))
            assert not backends[rule.shared].verify(msg, actual, shared_key[0])
    if last:
        assert not accepted(c=coins[::-1], r=records[::-1])
        assert not accepted(c=coins[:-1], r=records[:-1])


def run():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    keys = {alg: [new_key(alg) for _ in range(max(GRID))] for alg in SIZES}
    shared = {alg: new_key(alg) for alg in (MAYO, SQI)}
    for alg, bank in keys.items():
        enrolled = [key[0] for key in bank]
        if alg in shared:
            enrolled.append(shared[alg][0])
        assert len(set(enrolled)) == len(enrolled)
    backends = {alg: oqs.Signature(alg) for alg in SIZES}
    results = []
    try:
        for count in GRID:
            cases = {}
            sizes = {}
            times = {r: [] for r in RULES}
            for rule in RULES:
                local_keys = keys[rule.local][:count]
                shared_key = shared.get(rule.shared)
                cases[rule] = make_case(rule, local_keys, shared_key)
                controls(rule, cases[rule], backends, local_keys, shared_key)
                sizes[rule] = sum(map(len, cases[rule][2]))
            for base in (RULES, RULES[::-1]):
                for offset in range(len(base)):
                    for rule in base[offset:] + base[:offset]:
                        start = time.thread_time_ns()
                        ok = verify(rule, *cases[rule], backends)
                        elapsed = time.thread_time_ns() - start
                        assert ok and elapsed > 0
                        times[rule].append(elapsed)
            for rule in RULES:
                row = {'inputs': count, 'local': rule.local, 'shared': rule.shared or None,
                       'mode': rule.mode, 'authorization_B': sizes[rule],
                       'median_verify_cpu_ms': statistics.median(times[rule]) / 1e6,
                       'paired_cpu_ratio_to_distinct_falcon': statistics.median(
                           a / b for a, b in zip(times[rule], times[RULES[-1]]))}
                if rule.mode == 'group':
                    each = replace(rule, mode='each')
                    saved = sizes[each] - sizes[rule]
                    sig_size = SIZES[rule.shared][1]
                    assert saved == (count - 1) * (sig_size + len(cs(sig_size)))
                    row['authorization_B_saved_vs_each'] = saved
                    row['paired_cpu_ratio_to_each'] = statistics.median(
                        a / b for a, b in zip(times[rule], times[each]))
                results.append(row)
    finally:
        for backend in backends.values():
            backend.free()
    print(json.dumps({'schema': 'sitoshi-joint-tx-approval/1', 'status': 'passed',
                      'cpu': cpu, 'liboqs': oqs.oqs_version(), 'rounds_per_cell': 2 * len(RULES),
                      'rows': results, 'scope': 'Synthetic authenticated prevouts and one homogeneous group. Warm Python parsing, hashing and liboqs verification. The two key-role assignments give the shared signer different authority. No consensus price, full transaction weight or physical-device result.'}))


if __name__ == '__main__':
    run()
