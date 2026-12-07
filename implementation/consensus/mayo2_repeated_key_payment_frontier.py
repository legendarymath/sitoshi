"""Measure the authorization fields and verification CPU of repeated-key PQ payments.

Run from the repository root. The reference field is a laboratory encoding of
an earlier input index. The measured bytes cover one witness item count and
both framed authorization items per input. They exclude the rest of the spend.
"""

import gc
import hashlib
import json
import os
import platform
import statistics
import struct
import sys
import tempfile
import time
from contextlib import ExitStack
from pathlib import Path

import oqs


SCHEMES = ('MAYO-1', 'MAYO-2', 'Falcon-padded-512', 'ML-DSA-44')
MODES = ('full', 'reference')
TIMED_WIDTHS = (1, 8, 16, 64)
DEST = Path('benchmarks/mayo2_repeated_key_payment_frontier.json')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    raise ValueError('field exceeds benchmark range')


def take_item(buf, pos):
    if pos >= len(buf):
        raise ValueError('missing item length')
    size = buf[pos]
    pos += 1
    if size == 253:
        require(pos + 2 <= len(buf), 'short CompactSize')
        size = int.from_bytes(buf[pos:pos + 2], 'little')
        pos += 2
        require(size >= 253, 'nonminimal CompactSize')
    elif size > 253:
        raise ValueError('length exceeds benchmark range')
    end = pos + size
    require(end <= len(buf), 'truncated item')
    return buf[pos:end], end


def item(value):
    return compact(len(value)) + value


def key_commitment(name, key):
    return digest(b'Sitoshi/key-disclosure-study/v1\x00' + name.encode('ascii') + b'\x00' + key)


def payment_messages(commitments):
    # Each funded input has a separate synthetic outpoint, even for one owner.
    # The common digest binds all prevouts, owners, amounts and the recipient.
    inputs = bytearray()
    for index, commitment in enumerate(commitments):
        outpoint = digest(b'fund' + commitment + struct.pack('<I', index)) + bytes(4)
        inputs.extend(outpoint + struct.pack('<Q', 10000) + commitment)
    output = struct.pack('<Q', 10000 * len(commitments) - 500) + digest(b'lab recipient')
    root = digest(b'Sitoshi/payment-study/v1\x00' + compact(len(commitments)) + inputs + output)
    return [digest(root + struct.pack('<I', i)) for i in range(len(commitments))]


def encode(keys, signatures, mode):
    first = {}
    fields = bytearray()
    for i, (key, sig) in enumerate(zip(keys, signatures, strict=True)):
        if mode == 'reference' and key in first:
            disclosure = bytes([first[key]])
        else:
            disclosure = key
            first.setdefault(key, i)
        fields.extend(b'\x02' + item(disclosure) + item(sig))
    return bytes(fields)


def verify_fields(name, verifier, key_size, fields, commitments, messages):
    pos = 0
    disclosures = {}
    for index, (owner, message) in enumerate(zip(commitments, messages, strict=True)):
        require(fields[pos:pos + 1] == b'\x02', 'expected two witness items')
        disclosure, pos = take_item(fields, pos + 1)
        signature, pos = take_item(fields, pos)
        if len(disclosure) == key_size:
            key = disclosure
            actual_owner = key_commitment(name, key)
            disclosures[index] = (key, actual_owner)
        else:
            require(len(disclosure) == 1 and disclosure[0] in disclosures, 'unknown key reference')
            key, actual_owner = disclosures[disclosure[0]]
        require(actual_owner == owner, 'key does not match funded input')
        require(verifier.verify(message, signature, key), 'signature failed')
    require(pos == len(fields), 'trailing witness data')


def must_reject(check):
    try:
        check()
    except ValueError:
        return
    raise AssertionError('invalid control passed')


def first_persistent_win(rows, candidate, control, mode):
    wins = [r['bytes'][candidate][mode] < r['bytes'][control][mode] for r in rows]
    return {
        'first_strict_win_inputs': next((i + 1 for i, win in enumerate(wins) if win), None),
        'first_strict_win_through_64_inputs': next((i + 1 for i in range(len(wins)) if all(wins[i:])), None),
        'ties_at_inputs': [r['inputs'] for r in rows if r['bytes'][candidate][mode] == r['bytes'][control][mode]],
    }


def receiver_checks(stack, name, signer, verifier, first_key, key_size):
    # A second owner exercises a reference to a disclosure away from index zero.
    other = stack.enter_context(oqs.Signature(name))
    second_key = other.generate_keypair()
    require(second_key != first_key, 'duplicate control key')
    keys = [first_key, second_key, second_key, first_key]
    owners = [key_commitment(name, k) for k in keys]
    messages = payment_messages(owners)
    signatures = [s.sign(m) for s, m in zip([signer, other, other, signer], messages, strict=True)]
    wire = encode(keys, signatures, 'reference')

    def check(data=wire, funded=owners, signed=messages):
        verify_fields(name, verifier, key_size, data, funded, signed)

    check()
    must_reject(lambda: check(wire[:-1]))
    must_reject(lambda: check(wire + b'\x00'))
    must_reject(lambda: check(funded=[owners[0], owners[1], owners[0], owners[0]]))
    must_reject(lambda: check(signed=[digest(messages[0]), *messages[1:]]))
    missing = b'\x02' + item(b'\x00') + item(signatures[0])
    must_reject(lambda: verify_fields(name, verifier, key_size, missing, owners[:1], messages[:1]))


def run():
    missing = set(SCHEMES) - set(oqs.get_enabled_sig_mechanisms())
    require(not missing, 'missing liboqs schemes: ' + ', '.join(sorted(missing)))
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity did not stick')
    rows = []
    timings = []
    metadata = {}
    with ExitStack() as stack:
        signers, verifiers, keys = {}, {}, {}
        for name in SCHEMES:
            signers[name] = stack.enter_context(oqs.Signature(name))
            verifiers[name] = stack.enter_context(oqs.Signature(name))
            key = keys[name] = signers[name].generate_keypair()
            details = verifiers[name].details
            require(len(key) == details['length_public_key'] and len(key) > 1, 'unexpected public key length')
            metadata[name] = {'public_key_B': len(key), 'liboqs_max_signature_B': details['length_signature']}
            receiver_checks(stack, name, signers[name], verifiers[name], key, len(key))

        for width in range(1, 65):
            fixtures = {}
            row = {'inputs': width, 'bytes': {}, 'signature_bytes': {}}
            for name in SCHEMES:
                key = keys[name]
                owners = [key_commitment(name, key)] * width
                messages = payment_messages(owners)
                signatures = [signers[name].sign(m) for m in messages]
                row['signature_bytes'][name] = [len(s) for s in signatures]
                row['bytes'][name] = {}
                for mode in MODES:
                    fields = encode([key] * width, signatures, mode)
                    args = (name, verifiers[name], len(key), fields, owners, messages)
                    verify_fields(*args)
                    fixtures[name, mode] = args
                    row['bytes'][name][mode] = len(fields)
                expected_saving = (width - 1) * (len(item(key)) - len(item(b'\x00')))
                actual_saving = row['bytes'][name]['full'] - row['bytes'][name]['reference']
                require(actual_saving == expected_saving, 'disclosure accounting mismatch')
            rows.append(row)
            if width not in TIMED_WIDTHS:
                continue
            # Each path occupies every timing position once. Every timed call
            # decodes the fields anew and verifies every input independently.
            paths = list(fixtures)
            samples = {name: {mode: [] for mode in MODES} for name in SCHEMES}
            for r in range(len(paths)):
                order = paths[r:] + paths[:r]
                for name, mode in order:
                    start = time.thread_time_ns()
                    verify_fields(*fixtures[name, mode])
                    elapsed = time.thread_time_ns() - start
                    require(elapsed > 0, 'invalid thread timing')
                    samples[name][mode].append(elapsed)
            timings.append({'inputs': width, 'paired_thread_ns': samples,
                            'median_thread_ns': {name: {m: statistics.median(samples[name][m]) for m in MODES} for name in SCHEMES}})

    crossovers = {control: {mode: first_persistent_win(rows, 'MAYO-2', control, mode) for mode in MODES}
                  for control in SCHEMES if control != 'MAYO-2'}
    return {'status': 'passed', 'source_sha256': digest(Path(__file__).read_bytes()).hex(),
            'host': {'architecture': platform.machine(), 'kernel': platform.release(), 'pinned_cpu': cpu,
                     'python': sys.version.split()[0], 'liboqs': oqs.oqs_version()},
            'schemes': metadata, 'width_rows': rows, 'verify_timings': timings,
            'mayo2_crossover_against': crossovers,
            'scope': 'Synthetic payments with one reused public key and a distinct stock signature per input. Bytes count the two authorization items and their framing. The reference is a one-byte index to an earlier disclosure. CPU includes Python parsing, funding-key checks and stock liboqs verification on one warm Linux thread. Signing, digest construction, script execution and block validation are outside the timer.'}


def main():
    for n in (0, 1, 252, 253, 254, 65535):
        value = bytes(n)
        wire = item(value)
        require(take_item(wire, 0) == (value, len(wire)), 'CompactSize roundtrip failed')
    must_reject(lambda: take_item(b'\xfd\x01\x00x', 0))
    gc.disable()
    data = run()
    DEST.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DEST.parent, delete=False, encoding='utf-8') as fp:
        tmp = Path(fp.name)
    try:
        tmp.write_text(json.dumps(data, indent=2, allow_nan=False) + '\n', encoding='utf-8')
        require(json.loads(tmp.read_text(encoding='utf-8')) == data, 'dataset roundtrip failed')
        os.replace(tmp, DEST)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'status': data['status'], 'dataset': str(DEST), 'host': data['host'],
                      'mayo2_crossover_against': data['mayo2_crossover_against'],
                      'authorization_bytes_at_64_inputs': data['width_rows'][-1]['bytes'],
                      'median_thread_ns_at_64_inputs': data['verify_timings'][-1]['median_thread_ns']}))


if __name__ == '__main__':
    main()
