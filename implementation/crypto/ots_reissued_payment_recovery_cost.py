"""Measure the cold recovery authorization for a payment reissued to the same policy.

Run with the RunPod liboqs Python environment. The funding transactions are byte
fixtures. Their serialization determines real txids. No transaction is broadcast.
The authorization digest below is a research transcript, not a consensus sighash.
The OTS branch is represented by its enrolled commitment. Its secret is never an
input to recovery. The backup in this experiment is a native secret key, not a
mnemonic. Timings exclude backup opening, digest preparation and I/O.
"""
import hashlib
import json
import os
import platform
import statistics
import struct
import time
from pathlib import Path

import oqs


PROFILES = {
    'ML-DSA-44': ('ML-DSA-44',),
    'SLH-DSA-SHA2-128s': ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s'),
    'SQIsign-p324-3': ('SQIsign-p324-3',),
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(label, data):
    tag = sha(label.encode('ascii'))
    return sha(tag + tag + data)


def u32(number):
    return struct.pack('<I', number)


def u64(number):
    return struct.pack('<Q', number)


def compact(number):
    if number < 253:
        return bytes([number])
    if number <= 65535:
        return b'\xfd' + struct.pack('<H', number)
    if number <= 4294967295:
        return b'\xfe' + u32(number)
    return b'\xff' + u64(number)


def item(data):
    return compact(len(data)) + data


def payment_output(value, script):
    return u64(value) + item(script)


def funding(policy, source, change):
    # Opaque witness program for the fixture. This test supplies no spend semantics.
    lock = b'\x52\x20' + policy
    change_lock = b'\x00\x14' + sha(source)[:20]
    txin = source + u32(0) + item(b'') + u32(0xfffffffd)
    enrolled_output = payment_output(100000, lock)
    outputs = enrolled_output + payment_output(change, change_lock)
    raw = u32(2) + compact(1) + txin + compact(2) + outputs + u32(0)
    return sha(sha(raw)) + u32(0), enrolled_output


def authorization(outpoint, spent_output, recipient, value):
    destination = b'\x00\x14' + recipient
    return tagged('Sitoshi/Survey/RecoveryFixture/v1', outpoint + spent_output + payment_output(value, destination))


def enroll(mechanism, trial):
    with oqs.Signature(mechanism) as wallet:
        public = bytes(wallet.generate_keypair())
        backup = bytes(wallet.export_secret_key())
    ots_commitment = tagged('Sitoshi/Survey/OTSFixture', u32(trial))
    # Use a stable scheme label in the enrollment below, independent of the binding's alias.
    return public, backup, ots_commitment


def enrollment(algorithm, public, ots_commitment):
    recovery = tagged('Sitoshi/Survey/RecoveryKey', item(algorithm.encode('ascii')) + item(public))
    return tagged('Sitoshi/Survey/DualPolicy', ots_commitment + recovery)


def timed(operation, *args):
    start = time.perf_counter_ns()
    result = operation(*args)
    return result, time.perf_counter_ns() - start


def run_profile(algorithm, mechanism):
    rows = []
    controls = {'stale_on_reissue': 0, 'replacement_on_old': 0, 'changed_payee': 0,
                'changed_value': 0, 'changed_enrollment': 0, 'wrong_backup': 0}
    enrollments = [enroll(mechanism, trial) for trial in range(2)]
    require(enrollments[0][0] != enrollments[1][0], 'duplicate generated public key')
    backup_lengths = []
    for trial, (public, backup, ots_commitment) in enumerate(enrollments):
        backup_lengths.append(len(backup))
        policy = enrollment(algorithm, public, ots_commitment)
        wrong_public = enrollments[1 - trial][0]
        other_policy = enrollment(algorithm, wrong_public, ots_commitment)
        require(policy != other_policy, 'alternate recovery key retained enrollment')
        # The original key-generation context has closed. Restore from exported bytes.
        with oqs.Signature(mechanism, secret_key=backup) as restored, oqs.Signature(mechanism) as verifier:
            for payment in range(4):
                source = tagged('Sitoshi/Survey/Funding', u32(trial) + u32(payment))
                recipient = sha(b'recipient' + source)[:20]
                first, spent = funding(policy, source, 20000)
                replacement, same_spent = funding(policy, source, 19000)
                require(first != replacement and spent == same_spent, 'invalid reissue fixture')
                messages = [authorization(prevout, spent, recipient, 99000) for prevout in (first, replacement)]
                require(messages[0] != messages[1], 'funding change lost from transcript')
                signatures = {}
                for branch in ((0, 1) if (trial + payment) % 2 == 0 else (1, 0)):
                    signature, sign_ns = timed(restored.sign, messages[branch])
                    accepted, verify_ns = timed(verifier.verify, messages[branch], signature, public)
                    require(accepted, 'restored key failed positive verification')
                    signatures[branch] = signature
                    rows.append({'backup': trial, 'payment': payment, 'branch': ['old', 'reissued'][branch],
                                 'public_key_bytes': len(public), 'signature_bytes': len(signature),
                                 'framed_disclosure_bytes': len(item(public) + item(signature)),
                                 'sign_ns': sign_ns, 'verify_ns': verify_ns})
                _, other_spent = funding(other_policy, source, 19000)
                changed_recipient = bytes([recipient[0] ^ 1]) + recipient[1:]
                cases = {
                    'stale_on_reissue': (messages[1], signatures[0], public),
                    'replacement_on_old': (messages[0], signatures[1], public),
                    'changed_payee': (authorization(replacement, spent, changed_recipient, 99000), signatures[1], public),
                    'changed_value': (authorization(replacement, spent, recipient, 98999), signatures[1], public),
                    'changed_enrollment': (authorization(replacement, other_spent, recipient, 99000), signatures[1], public),
                    'wrong_backup': (messages[1], signatures[1], wrong_public),
                }
                for label, args in cases.items():
                    require(not verifier.verify(*args), f'{algorithm} accepted {label}')
                    controls[label] += 1
    require(len(rows) == 16 and all(count == 8 for count in controls.values()), 'incomplete profile')
    replacement_rows = [row for row in rows if row['branch'] == 'reissued']
    return {'algorithm': algorithm, 'mechanism': mechanism, 'secret_backup_bytes': backup_lengths,
            'reissued_median_sign_ns': statistics.median(row['sign_ns'] for row in replacement_rows),
            'reissued_median_verify_ns': statistics.median(row['verify_ns'] for row in replacement_rows),
            'reissued_disclosure_bytes': sorted({row['framed_disclosure_bytes'] for row in replacement_rows}),
            'rejections': controls, 'measurements': rows}


def main():
    require([compact(x).hex() for x in (252, 253, 65535, 65536)] ==
            ['fc', 'fdfd00', 'fdffff', 'fe00000100'], 'CompactSize boundary error')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    enabled = set(oqs.get_enabled_sig_mechanisms())
    chosen = {}
    for algorithm, names in PROFILES.items():
        mechanism = next((name for name in names if name in enabled), None)
        require(mechanism is not None, f'required liboqs profile unavailable: {names}')
        chosen[algorithm] = mechanism
    results = [run_profile(label, mechanism) for label, mechanism in chosen.items()]
    print(json.dumps({'status': 'PASS', 'machine': platform.machine(), 'cpu_affinity': cpu,
                      'liboqs': oqs.oqs_version(), 'source_sha256': sha(Path(__file__).read_bytes()).hex(),
                      'profiles': results,
                      'scope': 'Recovery requires the same enrolled policy on the replacement output and a surviving recovery secret. Byte counts include only two length-prefixed fields. The witness stack count, script, Merkle path and transaction overhead are additional. Host times include Python bindings. This fixture does not implement SIT-BIP-0413 or establish SQIsign security or device fit.'}, sort_keys=True))


if __name__ == '__main__':
    main()
