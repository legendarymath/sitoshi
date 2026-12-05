"""Measure detached wallet receipts for exact-witness and AS-1 approval history."""

import hashlib
import itertools
import json

import oqs


MAGIC = b'SQAR' + bytes([1])
DOMAIN = b'Sitoshi/wallet-archive/exact-and-AS1/v1\x00'
EXACT, AS1, BOTH = 1, 2, 3
PROFILES = {1: 'ML-DSA-44', 2: 'Falcon-padded-512'}
FIELDS = {EXACT: ('wtxid',), AS1: ('as1',), BOTH: ('wtxid', 'as1')}
VERIFY_CMD = 'python3 implementation/crypto/hybrid_exact_and_as1_receipt.py'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def issue(signer, profile, kind, identifiers):
    # The wallet supplies a wtxid in hash-output byte order and/or the raw AS-1 digest.
    names = FIELDS[kind]
    require(set(identifiers) == set(names), 'receipt fields disagree with purpose')
    require(all(len(identifiers[name]) == 32 for name in names), 'identifier width')
    body = MAGIC + bytes([profile, kind]) + b''.join(identifiers[name] for name in names)
    return body + signer.sign(DOMAIN + body)


def authenticate(record, verifier, public_key, expected_profile, expected_kind):
    # The caller supplies the purpose it intends to check and the trusted enrolled key.
    header = MAGIC + bytes([expected_profile, expected_kind])
    names = FIELDS[expected_kind]
    boundary = len(header) + 32 * len(names)
    signature_bytes = verifier.details['length_signature']
    if len(record) != boundary + signature_bytes or not record.startswith(header):
        return None
    if not verifier.verify(DOMAIN + record[:boundary], record[boundary:], public_key):
        return None
    return {name: record[len(header) + 32 * i:len(header) + 32 * (i + 1)]
            for i, name in enumerate(names)}


def compare(authenticated, observed):
    require(authenticated is not None, 'receipt must authenticate before comparison')
    result = {}
    for name, enrolled in authenticated.items():
        candidate = observed.get(name)
        if candidate is None:
            result[name] = 'unavailable'
        else:
            require(isinstance(candidate, bytes) and len(candidate) == 32, 'candidate width')
            result[name] = 'match' if candidate == enrolled else 'different'
    return result


def flip(data, offset):
    changed = bytearray(data)
    changed[offset] ^= 1
    return bytes(changed)


def exercise(profile, provider):
    # Deliberately opaque identifiers isolate the receipt layer from the subject builder.
    # Equal-byte inputs below separately check that the two single-purpose tags matter.
    values = {name: hashlib.sha256(('fixture/' + name).encode()).digest()
              for name in FIELDS[BOTH]}
    with oqs.Signature(provider) as signer, oqs.Signature(provider) as other, oqs.Signature(provider) as verifier:
        public_key = signer.generate_keypair()
        other_key = other.generate_keypair()
        records = {}
        for kind, names in FIELDS.items():
            selected = {name: values[name] for name in names}
            record = issue(signer, profile, kind, selected)
            require(authenticate(record, verifier, public_key, profile, kind) == selected, 'round trip')
            records[kind] = record

        pair = records[BOTH]
        restored = authenticate(pair, verifier, public_key, profile, BOTH)
        states = ('match', 'different', 'unavailable')
        comparisons = []
        for expected in itertools.product(states, repeat=2):
            observed = {}
            for name, state in zip(FIELDS[BOTH], expected):
                if state != 'unavailable':
                    observed[name] = values[name] if state == 'match' else flip(values[name], 0)
            outcome = compare(restored, observed)
            require(outcome == dict(zip(FIELDS[BOTH], expected)), 'independent evidence comparison')
            comparisons.append(outcome)

        start = len(MAGIC) + 2
        controls = {
            'changed_version': flip(pair, len(MAGIC) - 1),
            'changed_profile': flip(pair, len(MAGIC)),
            'changed_wtxid': flip(pair, start),
            'changed_as1': flip(pair, start + 32),
            'swapped_identifiers': pair[:start] + values['as1'] + values['wtxid'] + pair[start + 64:],
            'truncated_signature': pair[:-1],
            'trailing_byte': pair + bytes(1),
            'single_signature_on_pair': pair[:start + 64] + records[EXACT][start + 32:]
        }
        for label, candidate in controls.items():
            require(authenticate(candidate, verifier, public_key, profile, BOTH) is None, label)
        require(authenticate(pair, verifier, other_key, profile, BOTH) is None, 'wrong enrolled key')

        # With identical identifier bytes and a valid length, only the signed purpose differs.
        relabelled = MAGIC + bytes([profile, AS1]) + records[EXACT][start:]
        require(authenticate(relabelled, verifier, public_key, profile, AS1) is None, 'purpose relabelling')
        equal_value_as1 = issue(signer, profile, AS1, {'as1': values['wtxid']})
        require(authenticate(equal_value_as1, verifier, public_key, profile, AS1) == {'as1': values['wtxid']}, 'equal-value positive control')

        sizes = {label: len(records[kind]) for kind, label in
                 ((EXACT, 'exact_only'), (AS1, 'as1_only'), (BOTH, 'paired'))}
        separate = sizes['exact_only'] + sizes['as1_only']
        require(sizes['paired'] - sizes['as1_only'] == len(values['wtxid']), 'cost of retaining exact identifier')
        require(separate - sizes['paired'] == start + verifier.details['length_signature'], 'saved header and signature')
        return {'provider': provider, 'public_key_bytes': len(public_key),
                'signature_bytes': len(pair) - start - 64, 'serialized_receipt_bytes': sizes,
                'separate_receipts_total_bytes': separate, 'bytes_saved_vs_two_receipts': separate - len(pair),
                'extra_bytes_vs_as1_only': len(pair) - sizes['as1_only'], 'recovery_comparisons': comparisons,
                'rejected_controls': list(controls) + ['wrong_enrolled_key', 'purpose_relabelling']}


def main():
    rows = [exercise(profile, provider) for profile, provider in PROFILES.items()]
    print(json.dumps({'result': 'PASS', 'schema': 'sitoshi/exact-and-as1-receipt/1', 'rows': rows,
                      'verify_cmd': VERIFY_CMD,
                      'scope': 'Newly issued detached wallet receipts over caller-supplied identifiers. The fixture uses opaque digest values and fresh liboqs keys. Recovery requires the trusted enrollment and an independently computed candidate for each comparison. Chain inclusion, AS-1 construction, historical receipt conversion, PSBT framing and physical signer performance are outside this measurement.'}, sort_keys=True))


if __name__ == '__main__':
    main()
