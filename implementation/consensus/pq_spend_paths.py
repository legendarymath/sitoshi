"""Audit the draft spend predicates and measure explicitly revealed authorization items.

Run from the repository root. The wire measurement covers each indicated key and
signature with its Bitcoin CompactSize item-length prefix. It excludes the witness
item count, script, control block, sighash selector and transaction envelope.
The specimens are serialization inputs for a proposed ruleset, not regtest spends.
"""
import hashlib
import itertools
import json

import oqs


def compact_size(n):
    if not 0 <= n < 2**64:
        raise ValueError('CompactSize out of range')
    if n < 253:
        return bytes([n])
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([marker]) + n.to_bytes(width, 'little')


def framed(items):
    return b''.join(compact_size(len(item)) + item for item in items)


def audit_policies():
    # Each input means the corresponding signature check accepts an unauthorized
    # spend of this same transaction. This model assigns no break probabilities.
    policies = {
        'hybrid_active': lambda schnorr, lattice, slh: schnorr and lattice,
        'hybrid_or_slh': lambda schnorr, lattice, slh: (schnorr and lattice) or slh,
        'dedicated_slh': lambda schnorr, lattice, slh: slh,
    }
    names = ('schnorr', 'lattice', 'slh')
    result = {}
    for name, accepts in policies.items():
        accepted = []
        for flags in itertools.product((False, True), repeat=len(names)):
            if accepts(*flags):
                accepted.append(frozenset(n for n, flag in zip(names, flags) if flag))
        minimal = [s for s in accepted if not any(t < s for t in accepted)]
        result[name] = sorted(sorted(s) for s in minimal)
    assert result == {
        'hybrid_active': [['lattice', 'schnorr']],
        'hybrid_or_slh': [['lattice', 'schnorr'], ['slh']],
        'dedicated_slh': [['slh']],
    }
    return result


def normalize(name):
    return ''.join(c for c in name.lower() if c.isalnum())


def measure(mechanism, include_hybrid):
    message = hashlib.sha256(b'Sitoshi spend-path serialization fixture').digest()
    with oqs.Signature(mechanism) as signer:
        public_key = signer.generate_keypair()
        signature = signer.sign(message)
        assert signer.verify(message, signature, public_key)
        assert not signer.verify(hashlib.sha256(message).digest(), signature, public_key)
        public_key_size = signer.details['length_public_key']
        signature_bound = signer.details['length_signature']
        assert len(public_key) == public_key_size and 0 < len(signature) <= signature_bound
        row = {
            'mechanism': mechanism,
            'public_key_B': len(public_key),
            'liboqs_secret_key_encoding_B': signer.details['length_secret_key'],
            'sample_signature_B': len(signature),
            'liboqs_signature_buffer_bound_B': signature_bound,
            'framed_revealed_key_and_signature_B': len(framed([public_key, signature])),
            'framed_key_and_signature_buffer_bound_B': len(framed([public_key, bytes(signature_bound)])),
        }
        if include_hybrid:
            # Length fixtures for a separately revealed x-only key and a default-
            # sighash Schnorr signature. No Schnorr verification timing is inferred.
            schnorr_items = [bytes(32), bytes(64)]
            hybrid = framed([public_key, signature, *schnorr_items])
            row['hybrid_framed_revealed_keys_and_signatures_B'] = len(hybrid)
            row['hybrid_increment_B'] = len(hybrid) - row['framed_revealed_key_and_signature_B']
            assert row['hybrid_increment_B'] == len(framed(schnorr_items))
        return row


def main():
    for size, expected in ((0, '00'), (252, 'fc'), (253, 'fdfd00'),
                           (65535, 'fdffff'), (65536, 'fe00000100'),
                           (2**32, 'ff0000000001000000')):
        assert compact_size(size).hex() == expected
    assert framed([b'abc', b'']).hex() == '0361626300'
    policies = audit_policies()
    enabled = {normalize(name): name for name in oqs.get_enabled_sig_mechanisms()}
    profiles = [
        (('mldsa44',), True),
        (('falcon512',), True),
        (('slhdsapuresha2128s', 'slhdsasha2128s'), False),
    ]
    rows = []
    for aliases, include_hybrid in profiles:
        mechanism = next((enabled[a] for a in aliases if a in enabled), None)
        if mechanism is None:
            raise RuntimeError(f'Required liboqs mechanism unavailable: {aliases}')
        rows.append(measure(mechanism, include_hybrid))
    assert rows[0]['sample_signature_B'] == 2420
    assert rows[2]['sample_signature_B'] == 7856
    print(json.dumps({
        'liboqs_version': oqs.oqs_version(),
        'minimal_check_failures_permitting_unauthorized_spend': policies,
        'authorization_item_measurements': rows,
        'measurement_scope': 'Item framing only. Falcon sample length can vary. Secret-key encoding length excludes signer working memory.',
    }, indent=2))


if __name__ == '__main__':
    main()
