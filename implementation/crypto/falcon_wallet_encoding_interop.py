"""Check Falcon wallet interoperability using unmodified signatures from liboqs.

Generate one disposable key in each provider. Import each secret into both
signing profiles, sign identical messages, and verify with the original public
key. All four signer/verifier combinations see the same signatures for a given
key origin and message. No secret key is written or included in the report.
"""

import json
import platform
from collections import Counter
from contextlib import ExitStack

import oqs


PROFILES = ('Falcon-512', 'Falcon-padded-512')
MESSAGE_COUNT = 16
VERIFY_CMD = 'python3 implementation/crypto/falcon_wallet_encoding_interop.py'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def new_key(profile):
    with oqs.Signature(profile) as generator:
        public = generator.generate_keypair()
        secret = generator.export_secret_key()
    return public, secret


def check_controls(verifier, message, signature, public, other_public):
    require(not verifier.verify(message + b'!', signature, public),
            'Accepted a signature with a different message')
    require(not verifier.verify(message, signature, other_public),
            'Accepted a signature with an independently generated key')


def measure_origin(origin, public, secret, other_public):
    rows = []
    with ExitStack() as stack:
        verifiers = {name: stack.enter_context(oqs.Signature(name)) for name in PROFILES}
        for producer in PROFILES:
            with oqs.Signature(producer, secret_key=secret) as signer:
                require(len(secret) == signer.details['length_secret_key'],
                        f'{origin} secret width differs from {producer} import width')
                observations = {name: Counter() for name in PROFILES}
                widths = Counter()
                for index in range(MESSAGE_COUNT):
                    message = b'Sitoshi/FalconWalletInterop/v1\x00' + index.to_bytes(4, 'big')
                    signature = signer.sign(message)
                    width = len(signature)
                    widths[width] += 1
                    if producer == 'Falcon-padded-512':
                        require(width == 666, 'Padded signature differs from the enrolled width')
                    for consumer, verifier in verifiers.items():
                        require(len(public) == verifier.details['length_public_key'],
                                f'{origin} public key width differs from {consumer} input width')
                        if width > verifier.details['length_signature']:
                            outcome = 'above_provider_maximum'
                        elif verifier.verify(message, signature, public):
                            outcome = 'accepted'
                            check_controls(verifier, message, signature, public, other_public)
                        else:
                            outcome = 'rejected_by_verifier'
                        observations[consumer][(width, outcome)] += 1
                        if consumer == producer:
                            require(outcome == 'accepted',
                                    f'{producer} failed its own signature using a {origin} key')
                for consumer, counts in observations.items():
                    require(sum(counts.values()) == MESSAGE_COUNT, 'Incomplete verification row')
                    accepted = sum(n for (_, outcome), n in counts.items() if outcome == 'accepted')
                    rows.append({
                        'key_generated_by': origin,
                        'signed_by': producer,
                        'verified_by': consumer,
                        'public_key_bytes': len(public),
                        'verifier_max_signature_bytes': verifiers[consumer].details['length_signature'],
                        'native_signature_width_histogram': dict(sorted(widths.items())),
                        'outcomes_by_width': [
                            {'bytes': width, 'outcome': outcome, 'count': n}
                            for (width, outcome), n in sorted(counts.items())
                        ],
                        'accepted': accepted,
                        'wrong_message_controls_passed': accepted,
                        'wrong_key_controls_passed': accepted,
                    })
    return rows


def main():
    enabled = set(oqs.get_enabled_sig_mechanisms())
    require(set(PROFILES) <= enabled, f'Missing liboqs profiles: {sorted(set(PROFILES) - enabled)}')
    keys = [new_key(profile) for profile in PROFILES]
    require(keys[0][0] != keys[1][0], 'Independent keys coincided')
    rows = []
    for index, origin in enumerate(PROFILES):
        public, secret = keys[index]
        rows.extend(measure_origin(origin, public, secret, keys[1 - index][0]))
    print(json.dumps({
        'schema': 'sitoshi/falcon-wallet-encoding-interop/1',
        'result': 'PASS',
        'liboqs': oqs.oqs_version(),
        'python': platform.python_version(),
        'messages_per_key_and_producer': MESSAGE_COUNT,
        'rows': rows,
        'scope': 'Fresh software keys and native provider output. A passing run requires same-profile verification and negative controls for every accepted signature. Cross-profile acceptance is reported by observed width. This test does not identify the originating signer from signature bytes, certify FN-DSA conformance, or measure physical hardware.',
        'verify_cmd': VERIFY_CMD,
    }, sort_keys=True))


if __name__ == '__main__':
    main()
