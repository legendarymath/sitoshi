"""Test what a restored wallet must trust and what public bytes it must recover.

Turn 768 measured finalized PSBT sizes. This test starts after archive decoding
and exercises the enrollment lookup independently of PSBT serialization. The
wallet selects the historical enrollment slot from its own trusted backup.
The slot contains the profile and a fingerprint. An archive or directory may
supply public bytes, but neither can select or replace that trusted slot.

The digest domains below belong to this fixture. The subject identifiers are
from the two individually admitted Turn 764 Taproot transactions. This test
establishes key identity for a selected slot. It does not date a signature or
establish whether that slot was authorized at a particular time.
"""

import hashlib
import hmac
import json
from dataclasses import dataclass

import oqs


PROFILES = {
    'ML-DSA-44': ('ML-DSA-44',),
    'Falcon-padded-512': ('Falcon-padded-512',),
    'SLH-DSA-SHA2-128s': ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s'),
}
# Display-order hexadecimal is decoded directly in this fixture's message format.
APPROVED_WITNESS = bytes.fromhex('c492607ecb6365467d86e97b596417db929cf25fe2cfc67b2c01a6eebdb6dfff')
OTHER_WITNESS = bytes.fromhex('2a69496fc3740ded51e477b67116d426a9b2af902d41624474f1e581b4f0c6e4')


def digest(domain, profile, payload):
    return hashlib.sha256(domain + b'\x00' + profile.encode('ascii') + b'\x00' + payload).digest()


def fingerprint(profile, public_key):
    return digest(b'Sitoshi/survey/enrolled-key/v1', profile, public_key)


def approval_message(profile, witness):
    return digest(b'Sitoshi/survey/exact-witness/v1', profile, witness)


@dataclass(frozen=True)
class Enrollment:
    profile: str
    fingerprint: bytes


@dataclass(frozen=True)
class Archive:
    profile: str
    layout: str
    key_field: bytes
    signature: bytes


def recover(verifier, slot, archive, directory, witness):
    if slot is None:
        return 'missing_trusted_enrollment'
    if slot.profile != archive.profile:
        return 'wrong_profile'
    if archive.layout == 'full':
        candidate = archive.key_field
    elif archive.layout == 'reference':
        if not hmac.compare_digest(archive.key_field, slot.fingerprint):
            return 'wrong_reference'
        candidate = directory.get(slot.fingerprint)
        if candidate is None:
            return 'public_key_unavailable'
    else:
        return 'unknown_layout'
    if not hmac.compare_digest(fingerprint(slot.profile, candidate), slot.fingerprint):
        return 'wrong_public_key'
    message = approval_message(slot.profile, witness)
    return 'verified' if verifier.verify(message, archive.signature, candidate) else 'wrong_signature'


def exercise(profile, provider):
    with oqs.Signature(provider) as old_signer, oqs.Signature(provider) as current_signer, oqs.Signature(provider) as verifier:
        old_key = old_signer.generate_keypair()
        current_key = current_signer.generate_keypair()
        old_slot = Enrollment(profile, fingerprint(profile, old_key))
        current_slot = Enrollment(profile, fingerprint(profile, current_key))
        if old_slot == current_slot:
            raise AssertionError('rotation fixture requires distinct enrollments')
        message = approval_message(profile, APPROVED_WITNESS)
        old_sig = old_signer.sign(message)
        current_sig = current_signer.sign(message)
        full = Archive(profile, 'full', old_key, old_sig)
        ref = Archive(profile, 'reference', old_slot.fingerprint, old_sig)
        current_full = Archive(profile, 'full', current_key, current_sig)
        current_ref = Archive(profile, 'reference', current_slot.fingerprint, current_sig)
        recovered_keys = {old_slot.fingerprint: old_key}
        mislabeled_keys = {old_slot.fingerprint: current_key}
        current_keys = {current_slot.fingerprint: current_key}
        results = {}

        def check(name, expected, slot, archive, directory, witness=APPROVED_WITNESS):
            actual = recover(verifier, slot, archive, directory, witness)
            if actual != expected:
                raise AssertionError(f'{profile} {name}: expected {expected}, got {actual}')
            results[name] = actual

        check('full_with_historical_fingerprint_only', 'verified', old_slot, full, {})
        check('reference_with_historical_fingerprint_only', 'public_key_unavailable', old_slot, ref, {})
        check('reference_with_recovered_public_bytes', 'verified', old_slot, ref, recovered_keys)
        check('full_without_trusted_slot', 'missing_trusted_enrollment', None, full, recovered_keys)
        check('reference_without_trusted_slot', 'missing_trusted_enrollment', None, ref, recovered_keys)
        check('old_full_under_current_slot', 'wrong_public_key', current_slot, full, {})
        check('old_reference_under_current_slot', 'wrong_reference', current_slot, ref, recovered_keys)
        check('directory_labels_current_key_as_old', 'wrong_public_key', old_slot, ref, mislabeled_keys)
        check('current_signature_valid_in_current_slot', 'verified', current_slot, current_full, {})
        check('current_key_and_valid_signature_in_old_slot', 'wrong_public_key', old_slot, current_full, {})
        check('current_reference_and_valid_signature_in_old_slot', 'wrong_reference', old_slot, current_ref, current_keys)
        check('old_key_with_current_signature', 'wrong_signature', old_slot, Archive(profile, 'full', old_key, current_sig), {})
        check('full_against_other_witness', 'wrong_signature', old_slot, full, {}, OTHER_WITNESS)
        check('reference_against_other_witness', 'wrong_signature', old_slot, ref, recovered_keys, OTHER_WITNESS)
        return {
            'profile': profile,
            'provider': provider,
            'trusted_fingerprint_payload_bytes': len(old_slot.fingerprint),
            'historical_public_key_payload_bytes': len(old_key),
            'approval_signature_bytes': len(old_sig),
            'cases': results,
        }


def main():
    enabled = set(oqs.get_enabled_sig_mechanisms())
    rows = []
    for profile, names in PROFILES.items():
        provider = next((name for name in names if name in enabled), None)
        if provider is None:
            raise RuntimeError(f'required provider unavailable for {profile}: {names}')
        rows.append(exercise(profile, provider))
    print(json.dumps({
        'result': 'PASS',
        'profiles': rows,
        'scope': 'Decoded archive fields, software signatures and independently trusted historical slots. Byte counts cover individual payloads. Store metadata, PSBT framing, physical signers and signing-time authorization are outside this test.',
        'verify_cmd': 'python3 implementation/crypto/hybrid_historical_fingerprint_restore.py',
    }, sort_keys=True))


if __name__ == '__main__':
    main()
