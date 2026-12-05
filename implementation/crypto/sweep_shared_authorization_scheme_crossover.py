"""Compare per-input and per-owner authorization on the same synthetic sweep.

This is a cost model for an opt-in full-transaction authorization. It does
not implement SIT-BIP-0102's tree openings or an activated Bitcoin spend.
Each fixture prevout commits directly to its owner's scheme and public key.
The first input for a commitment discloses the key. In per-input mode,
followers carry a reference to that first input and a fresh signature. In
per-owner mode, followers carry an empty witness. Both modes sign every
input, sequence, output and spent amount/script. Per-input mode also signs
the input index. The witness itself is excluded from both signing messages.
"""

import hashlib
import json
import os
import platform
import statistics
import struct
import time
from contextlib import ExitStack

import oqs


SCHEMES = ('MAYO-1', 'MAYO-2', 'ML-DSA-44', 'Falcon-padded-512')
SIZES = (16, 64, 256, 1024)
FIRST_FRAME = {'MAYO-1': 1927, 'MAYO-2': 3172, 'ML-DSA-44': 3739, 'Falcon-padded-512': 1570}
NEXT_FRAME = {'MAYO-1': 470, 'MAYO-2': 243, 'ML-DSA-44': 2426, 'Falcon-padded-512': 672}
VERSION = struct.pack('<I', 2)
LOCKTIME = bytes(4)


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 4294967295:
        return b'\xfe' + struct.pack('<I', n)
    return b'\xff' + struct.pack('<Q', n)


def item(data):
    return compact(len(data)) + data


def tagged(label, data):
    domain = hashlib.sha256(label.encode('ascii')).digest()
    return hashlib.sha256(domain + domain + data).digest()


def program(scheme, key):
    commitment = tagged('Sitoshi/Survey/SweepKey/v1', item(scheme.encode('ascii')) + item(key))
    return b'\x53\x20' + commitment


def fixture(scripts, recipient=b'R'):
    n = len(scripts)
    inputs = bytearray(compact(n))
    spent = bytearray(compact(n))
    for i, script in enumerate(scripts):
        txid = hashlib.sha256(b'sweep fixture' + struct.pack('<I', i)).digest()
        inputs.extend(txid + struct.pack('<I', 0) + b'\x00' + struct.pack('<I', 0xfffffffd))
        spent.extend(struct.pack('<Q', 100000) + item(script))
    payout = struct.pack('<Q', 100000 * n - 10000) + item(b'\x51\x20' + recipient * 32)
    return bytes(inputs) + b'\x01' + payout, bytes(spent)


def root_digest(body, spent, grouped):
    return tagged('Sitoshi/Survey/SweepTx/v1', bytes([grouped]) + VERSION + body + LOCKTIME + spent)


def message(root, script, index, grouped):
    suffix = b'' if grouped else struct.pack('<I', index)
    return tagged('Sitoshi/Survey/SweepSignature/v1', root + item(script) + suffix)


def witnesses(signers, keys, scripts, owners, body, spent, grouped):
    root = root_digest(body, spent, grouped)
    leaders = {}
    stacks = []
    for i, owner in enumerate(owners):
        script = scripts[i]
        leader = leaders.setdefault(script, i)
        if grouped and leader != i:
            stacks.append(())
            continue
        signature = signers[owner].sign(message(root, script, i, grouped))
        disclosure = keys[owner] if leader == i else compact(leader)
        stacks.append((disclosure, signature))
    return stacks


def encode_stack(stack):
    return compact(len(stack)) + b''.join(item(field) for field in stack)


def verify(verifier, scheme, scripts, body, spent, stacks, grouped):
    # Stack boundaries are supplied by the transaction decoder in this model.
    if len(scripts) != len(stacks):
        return False
    root = root_digest(body, spent, grouped)
    enrolled = {}
    for i, (script, stack) in enumerate(zip(scripts, stacks)):
        if script in enrolled:
            leader, key = enrolled[script]
            if grouped:
                if stack != ():
                    return False
                continue
            if len(stack) != 2 or stack[0] != compact(leader):
                return False
        else:
            if len(stack) != 2 or program(scheme, stack[0]) != script:
                return False
            key = stack[0]
            enrolled[script] = (i, key)
        if not verifier.verify(message(root, script, i, grouped), stack[1], key):
            return False
    return True


def measure(shape, grouped):
    signers, keys, verifier, scheme, scripts, owners, body, spent = shape
    stacks = witnesses(signers, keys, scripts, owners, body, spent, grouped)
    frames = [encode_stack(stack) for stack in stacks]
    wire = b''.join(frames)
    stripped = VERSION + body + LOCKTIME
    full = VERSION + b'\x00\x01' + body + wire + LOCKTIME
    checks = sum(bool(stack) for stack in stacks)
    expected_checks = len(set(scripts)) if grouped else len(scripts)
    require(checks == expected_checks, 'signature count')
    require(len(frames[0]) == FIRST_FRAME[scheme], 'first disclosure differs from Turn 955')
    if len(set(scripts)) == 1 and len(scripts) > 1:
        require(len(frames[1]) == (1 if grouped else NEXT_FRAME[scheme]), 'follower framing')
    require(verify(verifier, scheme, scripts, body, spent, stacks, grouped), 'warm verification')
    times = []
    for _ in range(3):
        start = time.thread_time_ns()
        valid = verify(verifier, scheme, scripts, body, spent, stacks, grouped)
        times.append(time.thread_time_ns() - start)
        require(valid, 'timed verification')
    if len(scripts) == 16:
        changed_body, _ = fixture(scripts, recipient=b'S')
        require(not verify(verifier, scheme, scripts, changed_body, spent, stacks, grouped), 'recipient binding')
        changed_amount = bytearray(spent)
        changed_amount[len(compact(len(scripts)))] ^= 1
        require(not verify(verifier, scheme, scripts, body, bytes(changed_amount), stacks, grouped), 'spent amount binding')
        require(not verify(verifier, scheme, scripts, body, spent, [()] + stacks[1:], grouped), 'missing leader')
        require(not verify(verifier, scheme, scripts, body, spent, stacks, not grouped), 'mode binding')
        if owners[0] == owners[1]:
            bad_follower = stacks[0] if grouped else (compact(1), stacks[1][1])
            require(not verify(verifier, scheme, scripts, body, spent, [stacks[0], bad_follower] + stacks[2:], grouped), 'noncanonical follower')
    return [checks, len(wire), 3 * len(stripped) + len(full), int(statistics.median(times))]


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    results = {}
    for scheme in SCHEMES:
        with ExitStack() as resources:
            verifier = resources.enter_context(oqs.Signature(scheme))
            signers, keys = [], []
            for _ in range(max(SIZES)):
                signer = resources.enter_context(oqs.Signature(scheme))
                keys.append(signer.generate_keypair())
                signers.append(signer)
            programs = [program(scheme, key) for key in keys]
            require(len(set(programs)) == len(keys), 'duplicate owner commitment')
            for n in SIZES:
                for groups in sorted({1, 16, n}):
                    owners = [i % groups for i in range(n)]
                    scripts = [programs[owner] for owner in owners]
                    body, spent = fixture(scripts)
                    shape = signers, keys, verifier, scheme, scripts, owners, body, spent
                    per_input = measure(shape, False)
                    per_owner = measure(shape, True)
                    if groups == n:
                        require(per_input[:3] == per_owner[:3], 'independent owners must retain every disclosure and signature')
                    else:
                        require(per_owner[2] < per_input[2], 'shared owner weight')
                    results.setdefault(f'{n}/{groups}', {})[scheme] = [per_input, per_owner]
    order = {}
    for shape, rows in results.items():
        order[shape] = [sorted(SCHEMES, key=lambda scheme: rows[scheme][mode][2]) for mode in (0, 1)]
    print(json.dumps({'status': 'PASS', 'cpu': cpu, 'machine': platform.machine(), 'liboqs': oqs.oqs_version(), 'shape': 'input count / distinct owners', 'modes_in_order': ['one signature per input', 'one signature per owner'], 'columns': ['signature_checks', 'serialized_input_witness_bytes', 'complete_transaction_wu', 'median_verify_thread_ns'], 'timing_scope': 'three warm one-core passes over decoded stacks, including commitment matching, digest construction and liboqs verification; excludes wire parsing and signing', 'scope': 'synthetic direct-enrollment sweep; excludes tree openings, enrollment history and consensus work debits', 'rows': results, 'lightest_first_by_mode': order}, sort_keys=True))


if __name__ == '__main__':
    main()
