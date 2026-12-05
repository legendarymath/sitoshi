"""Check an SLH wallet's signing mode while holding its enrolled key fixed."""
import hashlib
import json
from contextlib import ExitStack

import oqs


PURE = 'SLH_DSA_PURE_SHA2_128S'
MODES = ('pure_digest', 'hashslh_sha256', 'pure_rehashed_digest')
VERIFY_CMD = 'python3 implementation/crypto/slh_wallet_signing_mode_restore.py'


def sha256(data):
    return hashlib.sha256(data).digest()


def hash_provider(enabled):
    matches = []
    for name in enabled:
        label = ''.join(c for c in name.upper() if c.isalnum())
        label = label.replace('SHA2256', 'SHA256')
        if ('SLHDSA' in label and 'SHA2128S' in label and
                'SHA256' in label and 'PURE' not in label):
            matches.append(name)
    if len(matches) != 1:
        related = [name for name in enabled if 'SLH' in name.upper() and '128' in name]
        raise RuntimeError(f'Expected one native SHA2-128s HashSLH SHA-256 provider. Matches={matches}, available={related}')
    return matches[0]


def api_input(mode, digest):
    if len(digest) != 32:
        raise ValueError('Expected a 32-byte wallet digest')
    return sha256(digest) if mode == 'pure_rehashed_digest' else digest


def run_fixture(number, prehash):
    digest = sha256(b'Sitoshi SLH signing-mode fixture\x00' + number.to_bytes(4, 'big'))
    changed = bytes([digest[0] ^ 1]) + digest[1:]
    with ExitStack() as stack:
        pure_signer = stack.enter_context(oqs.Signature(PURE))
        public = pure_signer.generate_keypair()
        hash_signer = stack.enter_context(oqs.Signature(prehash, secret_key=pure_signer.export_secret_key()))
        signers = (pure_signer, hash_signer, pure_signer)
        pure_verifier = stack.enter_context(oqs.Signature(PURE))
        hash_verifier = stack.enter_context(oqs.Signature(prehash))
        verifiers = (pure_verifier, hash_verifier, pure_verifier)
        rows = []
        for mode, signer in zip(MODES, signers, strict=True):
            signature = signer.sign(api_input(mode, digest))
            accepted = {}
            changed_accepted = {}
            for candidate, verifier in zip(MODES, verifiers, strict=True):
                accepted[candidate] = bool(verifier.verify(api_input(candidate, digest), signature, public))
                changed_accepted[candidate] = bool(verifier.verify(api_input(candidate, changed), signature, public))
            rows.append({'signed_as': mode, 'signature_bytes': len(signature),
                         'signature_sha256': sha256(signature).hex(), 'accepted': accepted,
                         'changed_digest_accepted': changed_accepted})
        return {'fixture': number, 'digest_hex': digest.hex(), 'public_key_hex': public.hex(),
                'public_key_bytes': len(public), 'rows': rows}


def main():
    enabled = tuple(oqs.get_enabled_sig_mechanisms())
    if PURE not in enabled:
        raise RuntimeError(f'Enrolled provider unavailable: {PURE}')
    prehash = hash_provider(enabled)
    fixtures = [run_fixture(number, prehash) for number in range(2)]
    errors = []
    if len({f['public_key_hex'] for f in fixtures}) != len(fixtures):
        errors.append('Fresh key generation returned duplicate public keys')
    for fixture in fixtures:
        if fixture['public_key_bytes'] != 32:
            errors.append(f"Unexpected key width in fixture {fixture['fixture']}")
        for row in fixture['rows']:
            expected = {candidate: candidate == row['signed_as'] for candidate in MODES}
            if (row['accepted'] != expected or any(row['changed_digest_accepted'].values())
                    or row['signature_bytes'] != 7856):
                errors.append(f"Unexpected result in fixture {fixture['fixture']} for {row['signed_as']}")
    print(json.dumps({'result': 'FAIL' if errors else 'PASS', 'errors': errors,
                      'liboqs': oqs.oqs_version(), 'pure_provider': PURE,
                      'native_prehash_provider': prehash, 'fixtures': fixtures,
                      'scope': 'Software provider, empty context, synthetic wallet digests. Each fixture uses one enrolled public key for every check.',
                      'verify_cmd': VERIFY_CMD}, sort_keys=True), flush=True)
    if errors:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
