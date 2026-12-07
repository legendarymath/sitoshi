"""Compare per-input signatures and one whole-payment approval per enrolled key.

Synthetic authenticated prevouts, a lab sighash, and Bitcoin witness-vector framing.
The caller supplies prevout amounts and policy commitments in transaction input order.
Both rules commit to every outpoint, sequence, amount, policy, output and locktime.
A follower names the first disclosure by absolute input index, from 0 through 63.
Policy commitments distinguish the two rules at funding. No activation is assumed.
"""
import hashlib
import json
import os
import statistics
import struct
import time
from contextlib import ExitStack
from importlib import metadata

import oqs


SCHEMES = ('MAYO-2', 'Falcon-padded-512', 'MAYO-1', 'ML-DSA-44')
WIDTHS = (1, 2, 4, 8, 16, 32, 64)
PER_INPUT, PER_KEY = b'I', b'K'
INPUTS = 64
RECIPIENT = b'\x00\x14' + hashlib.sha256(b'frontier receiver').digest()[:20]


def digest(label, data):
    tag = hashlib.sha256(('Sitoshi/shared-key-study/' + label).encode()).digest()
    return hashlib.sha256(tag + tag + data).digest()


def compact(n):
    if 0 <= n < 253:
        return bytes([n])
    if 253 <= n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    raise ValueError('length outside fixture domain')


def item(data):
    return compact(len(data)) + data


def stack(*items):
    return compact(len(items)) + b''.join(item(field) for field in items)


def read_stack(wire):
    pos = 0

    def take(n):
        nonlocal pos
        end = pos + n
        if end > len(wire):
            raise ValueError('truncated witness')
        field = wire[pos:end]
        pos = end
        return field

    def size():
        first = take(1)[0]
        if first < 253:
            return first
        if first != 253:
            raise ValueError('length outside fixture domain')
        n = int.from_bytes(take(2), 'little')
        if n < 253:
            raise ValueError('nonminimal length')
        return n

    count = size()
    if count not in (1, 2):
        raise ValueError('unexpected witness item count')
    result = tuple(take(size()) for _ in range(count))
    if pos != len(wire):
        raise ValueError('trailing witness bytes')
    return result


def policy(name, rule, pk):
    return digest('policy', item(name.encode()) + rule + item(pk))


def fixture(name, rule, keys, distinct):
    locks = [policy(name, rule, pk) for pk in keys[:distinct]]
    rows = []
    for index in range(INPUTS):
        lock = locks[index % distinct]
        txid = digest('fixture-funding', lock + bytes([index]))
        rows.append((txid + struct.pack('<I', 0), 100000 + index, lock))
    return rows


def payment_root(rows, recipient):
    txins = b''.join(outpoint + b'\x00' + struct.pack('<I', 0xfffffffd) for outpoint, _, _ in rows)
    payout = sum(amount for _, amount, _ in rows) - 1000
    output = struct.pack('<Q', payout) + item(recipient)
    base = struct.pack('<I', 2) + compact(len(rows)) + txins + b'\x01' + output + struct.pack('<I', 0)
    prevouts = b''.join(struct.pack('<Q', amount) + lock for _, amount, lock in rows)
    return digest('payment', item(base) + prevouts)


def message(root, lock, rule, index):
    suffix = bytes([index]) if rule == PER_INPUT else b''
    return digest('authorization', rule + root + lock + suffix)


def sign_payment(rule, rows, owners, keys, distinct):
    root = payment_root(rows, RECIPIENT)
    wires = []
    for index, (_, _, lock) in enumerate(rows):
        owner = index % distinct
        first = index < distinct
        field = keys[owner] if first else bytes([owner])
        if first or rule == PER_INPUT:
            sig = owners[owner].sign(message(root, lock, rule, index))
            wires.append(stack(field, sig))
        else:
            wires.append(stack(field))
    return wires


def verify_payment(verifier, name, rule, rows, recipient, wires):
    if rule not in (PER_INPUT, PER_KEY) or len(wires) != len(rows) or not 1 <= len(rows) <= INPUTS:
        raise ValueError('invalid payment shape')
    root = payment_root(rows, recipient)
    disclosures = {}
    seen = set()
    checks = 0
    for index, ((_, _, lock), wire) in enumerate(zip(rows, wires)):
        fields = read_stack(wire)
        selector = fields[0]
        first = len(selector) != 1
        if first:
            pk = selector
            if len(pk) != verifier.details['length_public_key'] or lock in seen or policy(name, rule, pk) != lock:
                raise ValueError('invalid disclosure')
        else:
            entry = disclosures.get(selector[0])
            if entry is None or entry[0] != lock:
                raise ValueError('reference must select the enrolled key')
            pk = entry[1]
        needs_signature = first or rule == PER_INPUT
        if len(fields) != 1 + int(needs_signature):
            raise ValueError('missing or unexpected signature')
        if needs_signature:
            sig = fields[1]
            if len(sig) != verifier.details['length_signature'] or not verifier.verify(message(root, lock, rule, index), sig, pk):
                raise ValueError('invalid payment authorization')
            checks += 1
        if first:
            disclosures[index] = (lock, pk)
            seen.add(lock)
    return checks


def expect_rejection(call):
    try:
        call()
    except ValueError:
        return
    raise AssertionError('altered fixture accepted')


def measure(name, verifier, owners, keys, distinct):
    fixtures = {}
    for rule in (PER_INPUT, PER_KEY):
        rows = fixture(name, rule, keys, distinct)
        wires = sign_payment(rule, rows, owners, keys, distinct)
        expected = INPUTS if rule == PER_INPUT else distinct
        def check(records, destination, witnesses):
            return verify_payment(verifier, name, rule, records, destination, witnesses)
        assert check(rows, RECIPIENT, wires) == expected
        expect_rejection(lambda: check(rows, RECIPIENT[:-1] + bytes([RECIPIENT[-1] ^ 1]), wires))
        # Preserve total input value and payout, so only authenticated prevout amounts change.
        altered = list(rows)
        for index, delta in ((0, 1), (1, -1)):
            outpoint, amount, lock = rows[index]
            altered[index] = (outpoint, amount + delta, lock)
        expect_rejection(lambda: check(altered, RECIPIENT, wires))
        expect_rejection(lambda: check(rows, RECIPIENT, [wires[0] + b'\x00', *wires[1:]]))
        expect_rejection(lambda: check(rows, RECIPIENT, [stack(keys[0]), *wires[1:]]))
        if 1 < distinct < INPUTS:
            altered_wires = list(wires)
            altered_wires[distinct] = stack(b'\x01', *read_stack(wires[distinct])[1:])
            expect_rejection(lambda: check(rows, RECIPIENT, altered_wires))
        fixtures[rule] = rows, wires, expected

    samples = {PER_INPUT: [], PER_KEY: []}
    for rep in range(8):
        order = (PER_INPUT, PER_KEY) if rep % 2 == 0 else (PER_KEY, PER_INPUT)
        for rule in order:
            rows, wires, expected = fixtures[rule]
            start = time.thread_time_ns()
            observed = verify_payment(verifier, name, rule, rows, RECIPIENT, wires)
            elapsed = time.thread_time_ns() - start
            assert observed == expected
            samples[rule].append(elapsed)
    result = {'scheme': name, 'distinct_keys': distinct}
    for rule, label in ((PER_INPUT, 'per_input'), (PER_KEY, 'per_key')):
        rows, wires, expected = fixtures[rule]
        result[label] = {'witness_B': sum(map(len, wires)), 'checks': expected,
                         'verify_thread_ns': samples[rule], 'median_ns': statistics.median(samples[rule]),
                         'witness_sha256': hashlib.sha256(b''.join(wires)).hexdigest()}
    if distinct == INPUTS:
        assert result['per_input']['witness_B'] == result['per_key']['witness_B']
    return result


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    assert set(SCHEMES) <= set(oqs.get_enabled_sig_mechanisms())
    results = {}
    for name in SCHEMES:
        with ExitStack() as contexts:
            verifier = contexts.enter_context(oqs.Signature(name))
            owners = [contexts.enter_context(oqs.Signature(name)) for _ in range(INPUTS)]
            keys = [owner.generate_keypair() for owner in owners]
            assert len(set(keys)) == INPUTS
            for distinct in WIDTHS:
                cell = measure(name, verifier, owners, keys, distinct)
                results[name, distinct] = cell
                print(json.dumps(cell), flush=True)
    frontier = []
    for distinct in WIDTHS:
        row = {'distinct_keys': distinct}
        for rule in ('per_input', 'per_key'):
            sizes = {name: results[name, distinct][rule]['witness_B'] for name in SCHEMES}
            row[rule] = {'smallest': [name for name in SCHEMES if sizes[name] == min(sizes.values())],
                         'mayo2_minus_falcon_B': sizes['MAYO-2'] - sizes['Falcon-padded-512']}
        frontier.append(row)
    print(json.dumps({'status': 'passed', 'inputs': INPUTS, 'logical_cpu': cpu,
                      'python_binding': metadata.version('liboqs-python'), 'frontier': frontier,
                      'scope': 'Witness stack bytes include item counts, lengths and references. Transaction base and marker/flag are excluded. Thread CPU includes the Python payment digest, parsing, policy lookup and stock liboqs verification on a warm host. Key generation and signing are outside timing. Fresh keys change receipt hashes. This measures shared-authority lab policies only.'}))


if __name__ == '__main__':
    main()
