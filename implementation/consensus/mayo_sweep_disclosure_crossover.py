"""Measure key-disclosure crossovers on synthetic SegWit sweep transactions.

Run from the repository root. Requires Linux affinity and liboqs-python.
The experimental witness grammar uses ordinary CompactSize item framing.
A first use discloses the public key. Later uses reference the first input.
Each signature carries a layout byte. Roster signatures cover the full list
of inputs owned by the signer. Both layouts bind the entire payment and
all previous outputs. The verifier receives the expected stripped payment
and previous outputs from the fixture and independently parses the witnesses.
"""

import hashlib
import io
import json
import os
import platform
import statistics
import struct
import tempfile
import time
from contextlib import ExitStack
from pathlib import Path

import oqs


ALGORITHMS = ('Falcon-padded-512', 'MAYO-1', 'MAYO-2', 'ML-DSA-44')
LAYOUTS = ('per_input', 'owner_roster')
DATASET = Path('benchmarks/mayo_sweep_disclosure_crossover.json')
VERSION = struct.pack('<I', 2)
LOCKTIME = bytes(4)
SEQUENCE = bytes.fromhex('fdffffff')


def sha(data):
    return hashlib.sha256(data).digest()


def compact(n):
    if 0 <= n < 253:
        return bytes([n])
    if n <= 65535 and n >= 253:
        return b'\xfd' + struct.pack('<H', n)
    raise ValueError('fixture CompactSize range')


def item(data):
    return compact(len(data)) + data


def exact(stream, n):
    value = stream.read(n)
    if len(value) != n:
        raise ValueError('short witness')
    return value


def read_size(stream):
    head = exact(stream, 1)[0]
    if head < 253:
        return head
    if head != 253:
        raise ValueError('size outside fixture range')
    value = int.from_bytes(exact(stream, 2), 'little')
    if value < 253:
        raise ValueError('noncanonical size')
    return value


def txout(amount, script):
    return struct.pack('<Q', amount) + item(script)


def key_program(algorithm, key):
    digest = sha(b'Sitoshi/MAYO-sweep/key/v1\x00' + item(algorithm.encode()) + item(key))
    return b'\x60\x20' + digest


def payment(algorithm, public_keys, owners):
    n = len(owners)
    previous = [txout(100000, key_program(algorithm, public_keys[k])) for k in owners]
    synthetic_input = sha(b'Sitoshi/MAYO-sweep/funding-fixture') + bytes(4) + b'\x00' + SEQUENCE
    funding = VERSION + b'\x01' + synthetic_input + compact(n) + b''.join(previous) + LOCKTIME
    parent = sha(sha(funding))
    inputs = [parent + struct.pack('<I', i) + b'\x00' + SEQUENCE for i in range(n)]
    destination = b'\x00\x20' + sha(b'\x51')
    body = compact(n) + b''.join(inputs) + b'\x01' + txout(n * 100000 - 1000, destination)
    return body, previous


def payment_digest(algorithm, body, previous):
    return sha(b'Sitoshi/MAYO-sweep/payment/v1\x00' + item(algorithm.encode()) + VERSION + body + LOCKTIME + compact(len(previous)) + b''.join(previous))


def authorization(digest, mode, indices):
    return sha(b'Sitoshi/MAYO-sweep/authorize/v1\x00' + bytes([mode]) + digest + compact(len(indices)) + b''.join(compact(i) for i in indices))


def make_wire(algorithm, signers, keys, owners, body, previous, mode):
    digest = payment_digest(algorithm, body, previous)
    first = {}
    stacks = []
    totals = {'disclosed_key_bytes': 0, 'reference_payload_bytes': 0, 'signature_bytes': 0, 'signatures': 0}
    for i, owner in enumerate(owners):
        fresh = owner not in first
        if fresh:
            first[owner] = i
            fields = [keys[owner]]
            totals['disclosed_key_bytes'] += len(fields[0])
        else:
            fields = [compact(first[owner])]
            totals['reference_payload_bytes'] += len(fields[0])
        if mode == 0 or fresh:
            covered = [i] if mode == 0 else [j for j, k in enumerate(owners) if k == owner]
            sig = signers[owner].sign(authorization(digest, mode, covered))
            fields.append(bytes([mode]) + sig)
            totals['signature_bytes'] += len(sig)
            totals['signatures'] += 1
        stacks.append(compact(len(fields)) + b''.join(item(field) for field in fields))
    wire = VERSION + b'\x00\x01' + body + b''.join(stacks) + LOCKTIME
    return wire, totals


def verify_wire(verifier, algorithm, pk_size, body, previous, wire, mode):
    stream = io.BytesIO(wire)
    prefix = VERSION + b'\x00\x01' + body
    if exact(stream, len(prefix)) != prefix:
        raise ValueError('payment mismatch')
    digest = payment_digest(algorithm, body, previous)
    first_for_key = {}
    keys = {}
    members = {}
    checks = []
    for i, prev in enumerate(previous):
        count = read_size(stream)
        if count not in (1, 2):
            raise ValueError('stack shape')
        field = exact(stream, read_size(stream))
        if len(field) == pk_size:
            if field in first_for_key:
                raise ValueError('repeated disclosure')
            root = i
            first_for_key[field] = i
            keys[i] = field
            members[i] = []
        elif len(field) == 1 and field[0] in keys:
            root = field[0]
        else:
            raise ValueError('key reference')
        if prev[8:] != item(key_program(algorithm, keys[root])):
            raise ValueError('previous output key commitment')
        members[root].append(i)
        signed = mode == 0 or root == i
        if count != 1 + int(signed):
            raise ValueError('unexpected signature count')
        if signed:
            sig = exact(stream, read_size(stream))
            if sig[:1] != bytes([mode]):
                raise ValueError('authorization mode')
            checks.append((i, root, sig[1:]))
    if exact(stream, 4) != LOCKTIME or stream.read(1):
        raise ValueError('transaction end')
    for i, root, sig in checks:
        indices = [i] if mode == 0 else members[root]
        if not verifier.verify(authorization(digest, mode, indices), sig, keys[root]):
            raise ValueError('signature verification')
    return len(checks)


def require_rejection(call, reason):
    try:
        call()
    except ValueError as error:
        if str(error) != reason:
            raise AssertionError((str(error), reason)) from error
        return
    raise AssertionError('control accepted')


def measure_case(algorithm, signers, keys, verifier, owners, cohort):
    body, previous = payment(algorithm, keys, owners)
    stripped_bytes = len(VERSION + body + LOCKTIME)
    wires = []
    rows = []
    for mode, layout in enumerate(LAYOUTS):
        wire, parts = make_wire(algorithm, signers, keys, owners, body, previous, mode)
        wires.append(wire)
        checks = verify_wire(verifier, algorithm, len(keys[0]), body, previous, wire, mode)
        assert checks == (len(owners) if mode == 0 else len(set(owners))) == parts['signatures']
        witness_bytes = len(wire) - stripped_bytes
        framing = witness_bytes - sum(parts[k] for k in ('disclosed_key_bytes', 'reference_payload_bytes', 'signature_bytes'))
        assert framing > 0
        rows.append(dict(parts, layout=layout, wire_bytes=len(wire), stripped_bytes=stripped_bytes, witness_bytes_including_marker_flag=witness_bytes, framing_and_mode_bytes=framing, weight_wu=4 * stripped_bytes + witness_bytes, wire_sha256=sha(wire).hex(), verify_thread_ns=[]))
        if len(owners) == 16:
            changed = list(previous)
            changed[-1] = struct.pack('<Q', 100001) + changed[-1][8:]
            require_rejection(lambda: verify_wire(verifier, algorithm, len(keys[0]), body, changed, wire, mode), 'signature verification')
            require_rejection(lambda: verify_wire(verifier, algorithm, len(keys[0]), body, previous, wire + b'\x00', mode), 'transaction end')
    assert rows[0]['disclosed_key_bytes'] == rows[1]['disclosed_key_bytes'] == len(set(owners)) * len(keys[0])
    for repeat in range(6):
        for mode in ((0, 1) if repeat % 2 == 0 else (1, 0)):
            start = time.thread_time_ns()
            checked = verify_wire(verifier, algorithm, len(keys[0]), body, previous, wires[mode], mode)
            elapsed = time.thread_time_ns() - start
            assert checked == rows[mode]['signatures'] and elapsed > 0
            rows[mode]['verify_thread_ns'].append(elapsed)
    for row in rows:
        row.update(algorithm=algorithm, cohort=cohort, inputs=len(owners), owners=len(set(owners)), median_verify_thread_ns=statistics.median(row['verify_thread_ns']))
    return rows


def run():
    missing = set(ALGORITHMS) - set(oqs.get_enabled_sig_mechanisms())
    if missing:
        raise RuntimeError(f'required liboqs mechanisms missing: {sorted(missing)}')
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    rows = []
    for algorithm in ALGORITHMS:
        with ExitStack() as stack:
            signers = [stack.enter_context(oqs.Signature(algorithm)) for _ in range(16)]
            keys = [signer.generate_keypair() for signer in signers]
            assert len(set(keys)) == 16 and len({len(k) for k in keys}) == 1
            verifier = stack.enter_context(oqs.Signature(algorithm))
            for n in range(1, 17):
                rows.extend(measure_case(algorithm, signers, keys, verifier, [0] * n, 'shared'))
            rows.extend(measure_case(algorithm, signers, keys, verifier, list(range(16)), 'independent'))
    index = {(r['algorithm'], r['layout'], r['inputs'], r['cohort']): r for r in rows}
    assert len(index) == len(rows) == len(ALGORITHMS) * 17 * len(LAYOUTS)
    comparisons = []
    for algorithm in ('MAYO-1', 'MAYO-2'):
        for baseline in ('Falcon-padded-512', 'ML-DSA-44'):
            for layout in LAYOUTS:
                def delta(n, cohort):
                    a, b = (index[name, layout, n, cohort] for name in (algorithm, baseline))
                    assert a['stripped_bytes'] == b['stripped_bytes']
                    return a['weight_wu'] - b['weight_wu']
                differences = [delta(n, 'shared') for n in range(1, 17)]
                wins = [n for n, d in enumerate(differences, 1) if d < 0]
                comparisons.append(dict(algorithm=algorithm, baseline=baseline, layout=layout, shared_delta_wu_n1_to_n16=differences, first_observed_strict_win_inputs=min(wins, default=None), all_observed_winning_sizes=wins, independent_16_delta_wu=delta(16, 'independent')))
    result = dict(schema=1, status='PASS', linux_cpu=core, machine=platform.machine(), python=platform.python_version(), liboqs=oqs.oqs_version(), source_sha256=sha(Path(__file__).read_bytes()).hex(), scope='Experimental v16 witness programs and synthetic funding parents. BIP-141 serialized weight only. CPU samples include witness parsing, key commitments, payment binding and liboqs verification on a warm host. Relay, consensus work charges, signing leakage and security levels are outside this measurement. Each run generates fresh keys and signatures.', rows=rows, comparisons=comparisons)
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, suffix='.tmp', delete=False) as tmp:
        tmp_path = Path(tmp.name)
        try:
            json.dump(result, tmp, indent=2, allow_nan=False)
            tmp.write('\n')
            tmp.flush()
            os.fsync(tmp.fileno())
        except BaseException:
            tmp_path.unlink(missing_ok=True)
            raise
    os.replace(tmp_path, DATASET)
    print(json.dumps(dict(status='PASS', dataset=str(DATASET), rows=len(rows), comparisons=comparisons)))


if __name__ == '__main__':
    run()
