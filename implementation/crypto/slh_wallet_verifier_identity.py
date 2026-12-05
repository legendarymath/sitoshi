"""Check whether serialized SLH-DSA field lengths identify a wallet verifier.

Each substitution changes only the liboqs verification algorithm. The public
key, signature and message are the exact bytes accepted by the enrolled
algorithm. This exercises software verification of a detached signature.
"""

import json
from contextlib import ExitStack

import oqs


WIDTH_PAIRS = (
    ('SLH_DSA_PURE_SHA2_128S', 'SLH_DSA_PURE_SHAKE_128S'),
    ('SLH_DSA_PURE_SHA2_128F', 'SLH_DSA_PURE_SHAKE_128F'),
)
VERIFY_CMD = 'python3 implementation/crypto/slh_wallet_verifier_identity.py'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def witness_item(data):
    size = len(data)
    if size < 253:
        return bytes([size]) + data
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if size < 1 << (8 * width):
            return bytes([marker]) + size.to_bytes(width, 'little') + data
    raise ValueError('Witness item length exceeds CompactSize')


def exercise(enrolled, alternate, verifiers, trial):
    message = b'Sitoshi SLH wallet verifier identity\x00' + trial.to_bytes(4, 'big')
    with oqs.Signature(enrolled) as signer:
        public_key = bytes(signer.generate_keypair())
        signature = bytes(signer.sign(message))

    native = verifiers[enrolled]
    require(native.verify(message, signature, public_key), f'{enrolled} rejected its own signature')
    require(not native.verify(message + b'\x00', signature, public_key), f'{enrolled} accepted a changed message')
    cross_accepted = bool(verifiers[alternate].verify(message, signature, public_key))
    require(not cross_accepted, f'{alternate} accepted a signature from {enrolled} on the original key')
    return {
        'trial': trial,
        'enrolled_verifier': enrolled,
        'alternate_verifier': alternate,
        'public_key_bytes': len(public_key),
        'signature_bytes': len(signature),
        'framed_signature_item_bytes': len(witness_item(signature)),
        'enrolled_accepted': True,
        'alternate_accepted': cross_accepted,
        'changed_message_accepted': False,
    }


def main():
    names = [name for pair in WIDTH_PAIRS for name in pair]
    missing = sorted(set(names) - set(oqs.get_enabled_sig_mechanisms()))
    require(not missing, f'Required pure SLH-DSA providers missing from this build: {missing}')
    rows = []
    with ExitStack() as stack:
        verifiers = {name: stack.enter_context(oqs.Signature(name)) for name in names}
        for sha2, shake in WIDTH_PAIRS:
            for trial in range(2):
                for enrolled, alternate in ((sha2, shake), (shake, sha2)):
                    rows.append(exercise(enrolled, alternate, verifiers, trial))

    fields = ('public_key_bytes', 'signature_bytes', 'framed_signature_item_bytes')
    for pair in WIDTH_PAIRS:
        lengths = {tuple(row[field] for field in fields) for row in rows if row['enrolled_verifier'] in pair}
        require(len(lengths) == 1, f'Observed field lengths distinguish providers in {pair}: {lengths}')

    print(json.dumps({
        'result': 'PASS',
        'verify_cmd': VERIFY_CMD,
        'liboqs_version': oqs.oqs_version(),
        'rows': rows,
        'scope': 'Fresh software keys. Framing includes the CompactSize item length. The witness stack count, public key, script and control block are outside that item.',
        'wallet_rule': 'Select the verifier using the algorithm recorded at enrollment. Both hash families in each tested pair have the same observed field lengths.',
    }, sort_keys=True))


if __name__ == '__main__':
    main()
