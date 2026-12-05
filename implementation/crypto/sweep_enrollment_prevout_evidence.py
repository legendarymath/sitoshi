"""Authenticate the immediate input scripts used by the proposed S22 enrollment check.

The device supplies the selected deposit outpoint, expected deposit script and
ownership predicate. The transport supplies stripped transaction bodies only.
This checks evidence for an ordinary funding transaction. Chain membership,
wallet script derivation and the R7 enrollment state transition are separate.
"""
import hashlib
import io
import json
import platform
import statistics
import struct
import time


MAX_STRIPPED = 1_000_000
NULL_OUTPOINT = (bytes(32), 0xffffffff)


class Refusal(ValueError):
    pass


def txid_wire(raw):
    return hashlib.sha256(hashlib.sha256(raw).digest()).digest()


def take(stream, count):
    data = stream.read(count)
    if len(data) != count:
        raise Refusal('truncated transaction')
    return data


def compact_size(stream, limit):
    prefix = take(stream, 1)[0]
    value = prefix
    if prefix >= 253:
        width, minimum = {253: (2, 253), 254: (4, 65536), 255: (8, 1 << 32)}[prefix]
        value = int.from_bytes(take(stream, width), 'little')
        if value < minimum:
            raise Refusal('nonminimal CompactSize')
    if value > limit:
        raise Refusal('field exceeds transaction bound')
    return value


def parse_stripped(raw):
    if not isinstance(raw, bytes) or len(raw) > MAX_STRIPPED:
        raise Refusal('invalid stripped body')
    stream = io.BytesIO(raw)
    take(stream, 4)
    count = compact_size(stream, len(raw) // 41)
    if count == 0:
        raise Refusal('expected stripped transaction with inputs')
    inputs = []
    for _ in range(count):
        inputs.append((take(stream, 32), int.from_bytes(take(stream, 4), 'little')))
        take(stream, compact_size(stream, len(raw)))
        take(stream, 4)
    outputs = []
    count = compact_size(stream, len(raw) // 9)
    if count == 0:
        raise Refusal('missing outputs')
    for _ in range(count):
        take(stream, 8)
        outputs.append(take(stream, compact_size(stream, len(raw))))
    take(stream, 4)
    if stream.read(1):
        raise Refusal('trailing bytes')
    return inputs, outputs


def authenticated_body(raw, expected_id):
    if not isinstance(raw, bytes) or len(raw) > MAX_STRIPPED:
        raise Refusal('invalid stripped body')
    if txid_wire(raw) != expected_id:
        raise Refusal('transaction id mismatch')
    return parse_stripped(raw)


def selected(outputs, index):
    if not 0 <= index < len(outputs):
        raise Refusal('output index out of range')
    return outputs[index]


def review(deposit, expected_script, owns, funding, fetch_parent):
    inputs, outputs = authenticated_body(funding, deposit[0])
    script = selected(outputs, deposit[1])
    if script != expected_script or not owns(script):
        raise Refusal('deposit script mismatch')
    if NULL_OUTPOINT in inputs:
        raise Refusal('coinbase requires separate enrollment policy')
    if len(set(inputs)) != len(inputs):
        raise Refusal('duplicate funding input')
    by_parent = {}
    for parent_id, output_index in inputs:
        by_parent.setdefault(parent_id, []).append(output_index)
    parent_bytes = 0
    for parent_id, indices in by_parent.items():
        try:
            raw = fetch_parent(parent_id)
        except KeyError as exc:
            raise Refusal('missing parent') from exc
        _, parent_outputs = authenticated_body(raw, parent_id)
        for index in indices:
            if owns(selected(parent_outputs, index)):
                raise Refusal('self-funded deposit')
        parent_bytes += len(raw)
    return {'inputs_checked': len(inputs), 'parent_bodies': len(by_parent),
            'parent_body_bytes': parent_bytes, 'funding_body_bytes': len(funding)}


# The fixture uses opaque witness programs. The device's ownership table is
# fixed independently of the evidence supplier. No fixture spends are signed.
def program(label):
    return b'\x00\x20' + hashlib.sha256(label).digest()


OWN = program(b'fixture wallet deposit')
CHANGE = program(b'fixture wallet change')
FOREIGN = program(b'fixture external output')
OWNS = frozenset((OWN, CHANGE)).__contains__


def fixture_tx(inputs, scripts):
    # All fixture counts and script lengths use one-byte CompactSize.
    if not (0 < len(inputs) < 253 and 0 < len(scripts) < 253):
        raise ValueError('fixture count')
    raw = bytearray(struct.pack('<iB', 2, len(inputs)))
    for parent, index in inputs:
        raw.extend(parent + struct.pack('<I', index) + b'\x00' + bytes.fromhex('ffffffff'))
    raw.append(len(scripts))
    for script in scripts:
        raw.extend(struct.pack('<QB', 10000, len(script)) + script)
    return bytes(raw) + bytes(4)


def parent(serial, scripts):
    previous = hashlib.sha256(struct.pack('<I', serial)).digest()
    return fixture_tx([(previous, 0)], scripts)


def evidence(count, shared):
    bodies = {}
    inputs = []
    for i in range(1 if shared else count):
        width = count if shared else 1
        raw = parent(i, [CHANGE] + [FOREIGN] * width)
        identity = txid_wire(raw)
        bodies[identity] = raw
        inputs.extend((identity, index) for index in range(1, width + 1))
    return bodies, inputs


def enroll(inputs, bodies):
    funding = fixture_tx(inputs, [OWN])
    return review((txid_wire(funding), 0), OWN, OWNS, funding, bodies.__getitem__)


def must_refuse(reason, operation):
    try:
        operation()
    except Refusal as exc:
        if str(exc) == reason:
            return reason
        raise AssertionError((reason, str(exc))) from exc
    raise AssertionError('accepted: ' + reason)


def controls():
    bodies, inputs = evidence(8, False)
    last_id, _ = inputs[-1]
    funding = fixture_tx(inputs, [OWN, FOREIGN])
    identity = txid_wire(funding)
    # The same parent has both a wallet and a foreign output. Only vout changes.
    assert review((identity, 0), OWN, OWNS, funding, bodies.__getitem__)['inputs_checked'] == len(inputs)
    incomplete = dict(bodies)
    del incomplete[last_id]
    substituted = dict(bodies)
    substituted[last_id] = bodies[inputs[0][0]]
    checks = {
        'wallet_change_as_last_input': ('self-funded deposit', lambda: enroll(inputs[:-1] + [(last_id, 0)], bodies)),
        'missing_last_parent': ('missing parent', lambda: enroll(inputs, incomplete)),
        'different_parent_body': ('transaction id mismatch', lambda: enroll(inputs, substituted)),
        'nonexistent_parent_vout': ('output index out of range', lambda: enroll([(last_id, 2)], bodies)),
        'repeated_outpoint': ('duplicate funding input', lambda: enroll(inputs + inputs[:1], bodies)),
        'wrong_deposit_vout': ('deposit script mismatch', lambda: review((identity, 1), OWN, OWNS, funding, bodies.__getitem__)),
        'wrong_funding_body': ('transaction id mismatch', lambda: review((identity, 0), OWN, OWNS, funding + b'\x00', bodies.__getitem__)),
        'coinbase_funding': ('coinbase requires separate enrollment policy', lambda: enroll([NULL_OUTPOINT], bodies)),
        'nonminimal_input_count': ('nonminimal CompactSize', lambda: parse_stripped(funding[:4] + b'\xfd\x08\x00' + funding[5:])),
        'trailing_data': ('trailing bytes', lambda: parse_stripped(funding + b'\x00')),
        'truncated_locktime': ('truncated transaction', lambda: parse_stripped(funding[:-1])),
    }
    return {name: must_refuse(reason, operation) for name, (reason, operation) in checks.items()}


def trial(count, shared):
    bodies, inputs = evidence(count, shared)
    funding = fixture_tx(inputs, [OWN])
    deposit = (txid_wire(funding), 0)
    calls = []

    def fetch(identity):
        calls.append(identity)
        return bodies[identity]

    receipt = review(deposit, OWN, OWNS, funding, fetch)
    assert len(calls) == len(set(calls)) == len(bodies) == receipt['parent_bodies']
    assert set(calls) == set(bodies) and receipt['inputs_checked'] == count
    assert receipt['parent_body_bytes'] == sum(map(len, bodies.values()))
    samples = []
    for _ in range(31):
        start = time.thread_time_ns()
        repeated = review(deposit, OWN, OWNS, funding, bodies.__getitem__)
        samples.append(time.thread_time_ns() - start)
        assert repeated == receipt
    return dict(receipt, layout='shared' if shared else 'distinct',
                parent_bytes_if_sent_per_input=sum(len(bodies[identity]) for identity, _ in inputs),
                median_host_review_ns=statistics.median(samples), repetitions=len(samples))


def main():
    rows = [trial(n, shared) for n in (1, 8, 64) for shared in (True, False)]
    print(json.dumps({'schema': 'sitoshi/s22-enrollment-prevout-evidence/1',
                      'python': platform.python_version(), 'machine': platform.machine(),
                      'controls': controls(), 'trials': rows,
                      'scope': 'Synthetic stripped bodies and a fixed local ownership table. Byte counts exclude transport framing. Thread CPU time covers in-memory review. Chain inclusion, script derivation coverage, device RAM and end-to-end R7 signing remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
