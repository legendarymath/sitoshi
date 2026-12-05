"""Recover surviving wallet approvals from decoded full-key and reference records.

Run from the repository root with the Core pod's liboqs-python environment.
The trusted enrollment index survives each loss. Subjects are synthetic 32-byte
witness identifiers. This tests key availability after archive decoding.
"""
from collections import Counter
from dataclasses import dataclass, replace
from hashlib import sha256
from itertools import combinations
import json

import oqs


PROVIDERS = ('ML-DSA-44', 'Falcon-padded-512', 'SLH_DSA_PURE_SHA2_128S')
VERIFY_CMD = 'python3 implementation/crypto/hybrid_archive_key_loss_recovery.py'


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def fingerprint(provider, public_key):
    return sha256(b'Sitoshi/archive-loss/key/v1\0' + provider.encode('ascii') + b'\0' + public_key).digest()


def approval_message(subject):
    return b'Sitoshi/archive-loss/approval/v1\0' + subject


@dataclass(frozen=True)
class Record:
    index: int
    epoch: int
    subject: bytes
    signature: bytes
    full: bool
    key_field: bytes


def fixture(provider):
    keys = []
    records = []
    for epoch in range(2):
        with oqs.Signature(provider) as signer:
            public_key = bytes(signer.generate_keypair())
            keys.append(public_key)
            for offset in range(4):
                index = epoch * 4 + offset
                subject = sha256(b'synthetic witness fixture ' + bytes([index])).digest()
                signature = bytes(signer.sign(approval_message(subject)))
                records.append(Record(index, epoch, subject, signature, True, public_key))
    pins = tuple(fingerprint(provider, key) for key in keys)
    require(pins[0] != pins[1], 'fixture needs two distinct enrollments')
    return keys, pins, records


def recover(provider, verifier, pins, surviving, key_file):
    # Index each candidate by its actual bytes. The key file and other records
    # may supply candidates. Only the independent enrollment pins grant trust.
    available = {}
    for key in list(key_file) + [r.key_field for r in surviving if r.full]:
        digest = fingerprint(provider, key)
        if digest in pins:
            available[digest] = key
    outcomes = {}
    for record in surviving:
        expected = pins[record.epoch]
        supplied = fingerprint(provider, record.key_field) if record.full else record.key_field
        if supplied != expected:
            outcome = 'wrong_enrollment'
        elif expected not in available:
            outcome = 'public_key_unavailable'
        elif verifier.verify(approval_message(record.subject), record.signature, available[expected]):
            outcome = 'verified'
        else:
            outcome = 'wrong_signature'
        outcomes[record.index] = outcome
    return outcomes


def measure_layout(provider, verifier, keys, pins, originals, copies_per_epoch, external):
    records = [r if r.index % 4 < copies_per_epoch else replace(r, full=False, key_field=pins[r.epoch]) for r in originals]
    key_file = tuple(keys) if external else ()
    result = {
        'payment_record_key_field_bytes': sum(len(r.key_field) for r in records),
        'historical_key_file_payload_bytes': sum(map(len, key_file)),
        'loss_groups': [],
    }
    for file_present in ((True, False) if external else (False,)):
        for loss_count in range(3):
            cases = all_verified = worst_missing = 0
            for erased in combinations(range(len(records)), loss_count):
                surviving = [r for r in records if r.index not in erased]
                actual = recover(provider, verifier, pins, surviving, key_file if file_present else ())
                # Independent oracle uses only the designated record positions
                # and erasure pattern. It has no access to keys or signatures.
                for r in surviving:
                    start = 4 * r.epoch
                    embedded_survives = any(i not in erased for i in range(start, start + copies_per_epoch))
                    expected = 'verified' if file_present or embedded_survives else 'public_key_unavailable'
                    require(actual[r.index] == expected, (provider, copies_per_epoch, file_present, erased, r.index, actual))
                missing = sum(v == 'public_key_unavailable' for v in actual.values())
                cases += 1
                all_verified += int(missing == 0)
                worst_missing = max(worst_missing, missing)
            result['loss_groups'].append({
                'historical_key_file': ('present' if file_present else 'lost') if external else 'unused',
                'erased_payment_records': loss_count,
                'cases': cases,
                'cases_verifying_every_surviving_approval': all_verified,
                'worst_unverifiable_surviving_approvals': worst_missing,
            })
    return result


def run_provider(provider):
    keys, pins, originals = fixture(provider)
    layouts = {}
    with oqs.Signature(provider) as verifier:
        for name, copies, external in (
            ('full_key_in_every_payment', 4, False),
            ('full_key_in_first_payment_per_epoch', 1, False),
            ('full_key_in_first_two_payments_per_epoch', 2, False),
            ('references_with_one_shared_key_file', 0, True),
        ):
            layouts[name] = measure_layout(provider, verifier, keys, pins, originals, copies, external)
        refs = [replace(r, full=False, key_field=pins[r.epoch]) for r in originals]
        substituted = recover(provider, verifier, pins, refs, (keys[1], keys[1]))
        require(all(substituted[r.index] == ('public_key_unavailable' if r.epoch == 0 else 'verified') for r in refs), 'substituted historical key')
        changed = [replace(refs[0], subject=refs[1].subject), replace(refs[1], key_field=pins[1]), replace(originals[2], key_field=keys[1]), originals[3]]
        outcomes = recover(provider, verifier, pins, changed, keys)
        require(outcomes == {0: 'wrong_signature', 1: 'wrong_enrollment', 2: 'wrong_enrollment', 3: 'verified'}, outcomes)
    return {
        'provider': provider,
        'public_key_bytes': list(map(len, keys)),
        'signature_bytes_observed': sorted({len(r.signature) for r in originals}),
        'layouts': layouts,
        'substituted_key_file': dict(Counter(substituted.values())),
        'changed_subject_reference_full_key_and_valid_control': outcomes,
    }


def main():
    rows = [run_provider(provider) for provider in PROVIDERS]
    print(json.dumps({
        'schema': 'sitoshi/archive-key-loss-recovery/1', 'result': 'PASS',
        'verify_cmd': VERIFY_CMD, 'providers': rows,
        'scope': 'Decoded wallet records, independent surviving enrollment pins, fresh software keys and synthetic witness identifiers. Bytes count public keys and references only. Erased payments are excluded from recovery counts. A lost shared key file removes both keys. PSBT framing, media failure probabilities, chain inclusion and physical signer behavior are outside this fixture.',
    }, sort_keys=True))


if __name__ == '__main__':
    main()
