"""Measure payment-record key recovery with an independently retained enrollment pin."""
import hashlib
import json
from itertools import combinations

import oqs


PROVIDERS = ('ML-DSA-44', 'Falcon-padded-512', 'SLH_DSA_PURE_SHA2_128S')
VERIFY_CMD = 'python3 implementation/crypto/hybrid_first_payment_xor_key_backup.py'


def require(condition, description):
    if not condition:
        raise ValueError(description)


def fingerprint(key):
    return hashlib.sha256(key).digest()


def xor(left, right):
    return bytes(a ^ b for a, b in zip(left, right, strict=True))


def key_fields(key):
    pin = fingerprint(key)
    half = (len(key) + 1) // 2
    left = key[:half]
    right = key[half:].ljust(half, b'\x00')
    full = b'F' + key
    ref = b'R' + pin
    return {
        'full_in_each': (full,) * 4,
        'three_full_one_reference': (full, full, full, ref),
        'two_full_two_references': (full, full, ref, ref),
        'first_full_then_xor_layout': (full, b'A' + pin + left, b'B' + pin + right, b'X' + pin + xor(left, right)),
    }


def recover(fields, pin, width):
    # The restored wallet already knows the enrolled provider, public-key width and pin.
    half = (width + 1) // 2
    parts = []
    for field in fields:
        kind = field[:1]
        if kind == b'F' and len(field) == 1 + width:
            if fingerprint(field[1:]) == pin:
                return field[1:]
        if kind in (b'A', b'B', b'X') and len(field) == 33 + half and field[1:33] == pin:
            parts.append((kind, field[33:]))
    for one, two in combinations(parts, 2):
        pieces = dict((one, two))
        if len(pieces) != 2:
            continue
        if b'A' not in pieces:
            pieces[b'A'] = xor(pieces[b'B'], pieces[b'X'])
        if b'B' not in pieces:
            pieces[b'B'] = xor(pieces[b'A'], pieces[b'X'])
        padded = pieces[b'A'] + pieces[b'B']
        key = padded[:width]
        if not any(padded[width:]) and fingerprint(key) == pin:
            return key
    return None


def make_payments(provider, epoch):
    with oqs.Signature(provider) as signer:
        key = signer.generate_keypair()
        domain = b'Sitoshi/archive-recovery-fixture/v1\x00' + provider.encode('ascii') + b'\x00'
        messages = [fingerprint(domain + bytes((epoch, slot))) for slot in range(4)]
        signatures = [signer.sign(message) for message in messages]
    return key, messages, signatures


def check_layout(verifier, name, fields, key, messages, signatures):
    pin = fingerprint(key)
    width = len(key)
    groups = {}
    for count in range(1, 5):
        cases = recovered = verified = 0
        for slots in combinations(range(4), count):
            kept = [fields[i] for i in slots]
            result = recover(kept, pin, width)
            if name == 'first_full_then_xor_layout':
                expected = 0 in slots or count >= 2
            else:
                expected = any(field[:1] == b'F' for field in kept)
            require(result == (key if expected else None), (name, slots, 'key recovery'))
            cases += 1
            if result is not None:
                recovered += 1
                for i in slots:
                    require(verifier.verify(messages[i], signatures[i], result), (name, slots, i, 'approval'))
                    verified += 1
        groups[count] = {'cases': cases, 'recovered_key': recovered, 'surviving_approvals_verified': verified}
    require(recover([], pin, width) is None, 'empty archive')
    return {'key_field_bytes_by_payment': list(map(len, fields)), 'key_field_bytes_total': sum(map(len, fields)),
            'first_payment_alone_verified': recover(fields[:1], pin, width) == key and verifier.verify(messages[0], signatures[0], key),
            'by_surviving_payment_count': groups}


def check_controls(key, other_key, fields):
    full, left, right, parity = fields
    pin = fingerprint(key)
    width = len(key)
    damaged = left[:33] + bytes([left[33] ^ 1]) + left[34:]
    foreign = key_fields(other_key)['first_full_then_xor_layout'][2]
    relabeled = foreign[:1] + pin + foreign[33:]
    cases = {'duplicate_left': ([left, left], None), 'truncated_right': ([left, right[:-1]], None),
             'damaged_pair': ([damaged, right], None), 'foreign_full': ([b'F' + other_key], None),
             'foreign_half': ([left, foreign], None), 'relabeled_foreign_half': ([left, relabeled], None),
             'damaged_left_with_two_intact_parts': ([damaged, right, parity], key),
             'damaged_full_with_two_intact_parts': ([full[:-1], left, parity], key)}
    if width % 2:
        bad_padding = right[:-1] + bytes([right[-1] ^ 1])
        cases['noncanonical_odd_width_padding'] = ([left, bad_padding], None)
    for name, (available, expected) in cases.items():
        require(recover(available, pin, width) == expected, name)
    return sorted(cases)


def run(provider):
    cohorts = [make_payments(provider, epoch) for epoch in range(2)]
    require(cohorts[0][0] != cohorts[1][0], 'independent historical keys')
    results = []
    with oqs.Signature(provider) as verifier:
        for epoch, (key, messages, signatures) in enumerate(cohorts):
            other_key = cohorts[1 - epoch][0]
            require(not verifier.verify(messages[0], signatures[0], other_key), 'wrong historical key')
            require(not verifier.verify(messages[1], signatures[0], key), 'wrong payment')
            layouts = key_fields(key)
            rows = {name: check_layout(verifier, name, fields, key, messages, signatures) for name, fields in layouts.items()}
            candidate = rows['first_full_then_xor_layout']['key_field_bytes_total']
            results.append({'historical_key': epoch, 'public_key_bytes': len(key), 'signature_bytes': list(map(len, signatures)),
                            'layouts': rows, 'bytes_saved_by_xor_vs_three_full_one_reference': rows['three_full_one_reference']['key_field_bytes_total'] - candidate,
                            'bytes_saved_by_xor_vs_full_in_each': rows['full_in_each']['key_field_bytes_total'] - candidate,
                            'controls_passed': check_controls(key, other_key, layouts['first_full_then_xor_layout'])})
    return {'provider': provider, 'cohorts': results}


if __name__ == '__main__':
    results = [run(provider) for provider in PROVIDERS]
    print(json.dumps({'result': 'PASS', 'schema': 'sitoshi/first-payment-xor-key-backup/1', 'results': results,
                      'scope': 'Four payments per enrolled key. Recovery receives surviving fields in one cohort, the trusted enrollment pin and key width. Byte counts include each field tag and any embedded pin. Common payment data, trusted enrollment storage, PSBT framing and filesystem overhead are excluded. Signatures cover synthetic payment identifiers. Only surviving approvals are counted. Record loss is enumerated without assigning probabilities to storage failures.',
                      'verify_cmd': VERIFY_CMD}, sort_keys=True))
