"""Compare wallet transfer encodings of the same signed migration opening.

Run from the repository root with python3 implementation/crypto/migration_opening_enrolled_key_transport.py.
The transport mode stays off chain. SVY01 is a survey fixture with a fixed
layout, not a claim about the encoding used by earlier migration receipts.
"""

import hashlib
import json
from pathlib import Path

import oqs


ALG = 'ML-DSA-44'
PROFILE = b'SVY01'
FULL = b'\x00'
OMIT_KEY = b'\x01'
SIGNATURE = b'\x02'


def sha(data):
    return hashlib.sha256(data).digest()


def header(deposit, payment):
    if len(deposit) != 32 or len(payment) != 32:
        raise ValueError('deposit and reviewed payment must be 32-byte digests')
    return PROFILE + deposit + payment


def signed_message(public_header, key):
    return sha(b'Sitoshi survey opening approval\x00' + public_header + key)


def funding_script(opening):
    # Witness arguments arrive in reverse chunk order. The script consumes
    # each argument with OP_SHA256 PUSH32 <hash> OP_EQUALVERIFY, then OP_TRUE.
    checks = [b'\xa8\x20' + sha(opening[i:i + 80]) + b'\x88'
              for i in range(0, len(opening), 80)]
    return b'\x00\x20' + sha(b''.join(checks) + b'\x51')


def encode(opening, public_header, key, sig_bytes):
    prefix = public_header + key
    if len(opening) != len(prefix) + sig_bytes or not opening.startswith(prefix):
        raise ValueError('opening does not match the transfer profile')
    signature = opening[len(prefix):]
    return {'full': FULL + opening, 'omit_key': OMIT_KEY + public_header + signature,
            'signature_only': SIGNATURE + signature}


def recover(frame, public_header, cached_key, enrolled_key_hash, funding, verifier):
    pk_size = verifier.details['length_public_key']
    sig_size = verifier.details['length_signature']
    header_size = len(public_header)
    mode, body = frame[:1], frame[1:]
    if mode == FULL and len(body) == header_size + pk_size + sig_size:
        opening = body
    elif mode == OMIT_KEY and len(body) == header_size + sig_size and cached_key is not None:
        opening = body[:header_size] + cached_key + body[header_size:]
    elif mode == SIGNATURE and len(body) == sig_size and cached_key is not None:
        opening = public_header + cached_key + body
    else:
        raise ValueError('unsupported mode, wrong frame length, or missing enrollment key')
    key_end = header_size + pk_size
    key, signature = opening[header_size:key_end], opening[key_end:]
    if opening[:header_size] != public_header or sha(key) != enrolled_key_hash:
        raise ValueError('opening differs from reviewed fields or enrollment')
    if funding_script(opening) != funding:
        raise ValueError('reconstructed opening differs from the funding commitment')
    if len(signature) != sig_size or not verifier.verify(signed_message(public_header, key), signature, key):
        raise ValueError('invalid migration approval')
    return opening


def must_reject(label, operation):
    try:
        operation()
    except ValueError:
        return label
    raise AssertionError('accepted ' + label)


def main():
    deposit = sha(b'survey deposit outpoint')
    payment = sha(b'survey reviewed payment')
    public_header = header(deposit, payment)
    with oqs.Signature(ALG) as signer, oqs.Signature(ALG) as verifier:
        key = signer.generate_keypair()
        signature = signer.sign(signed_message(public_header, key))
        opening = public_header + key + signature
        key_hash = sha(key)
        funding = funding_script(opening)
        frames = encode(opening, public_header, key, verifier.details['length_signature'])

        def restore(frame, cached=key, reviewed=public_header, anchor=funding):
            return recover(frame, reviewed, cached, key_hash, anchor, verifier)

        for frame in frames.values():
            assert restore(frame) == opening
        assert restore(frames['full'], cached=None) == opening
        assert len(frames['full']) - len(frames['omit_key']) == len(key)
        assert len(frames['omit_key']) - len(frames['signature_only']) == len(public_header)
        # Price the missing public key when the receiver only has its enrolled hash.
        # SVY01 fixes its width, so this comparison needs no length field.
        transferred_key = key + frames['signature_only']
        pk_size = verifier.details['length_public_key']
        assert restore(transferred_key[pk_size:], cached=transferred_key[:pk_size]) == opening

        controls = []
        for name in ('omit_key', 'signature_only'):
            controls.append(must_reject(name + ' without key', lambda: restore(frames[name], cached=None)))
        other_key = bytes([key[0] ^ 1]) + key[1:]
        controls.append(must_reject('different cached key', lambda: restore(frames['signature_only'], cached=other_key)))
        for name, frame in frames.items():
            controls.append(must_reject(name + ' truncated', lambda: restore(frame[:-1])))
            controls.append(must_reject(name + ' extended', lambda: restore(frame + b'\x00')))
        other_header = header(deposit, sha(b'another reviewed payment'))
        controls.append(must_reject('wrong payment', lambda: restore(frames['signature_only'], reviewed=other_header)))
        controls.append(must_reject('unknown mode', lambda: restore(b'\xff' + signature)))
        # A matching carrier alone cannot authorize a different reviewed payment.
        other_funding = funding_script(other_header + key + signature)
        controls.append(must_reject('matching carrier with unrelated approval', lambda: restore(
            frames['signature_only'], reviewed=other_header, anchor=other_funding)))

    report = {
        'algorithm': ALG, 'liboqs': oqs.oqs_version(), 'profile': PROFILE.decode(),
        'source_sha256': sha(Path(__file__).read_bytes()).hex(),
        'unframed_opening_bytes': len(opening), 'signature_bytes': len(signature),
        'public_key_bytes': len(key), 'derived_header_bytes': len(public_header),
        'framed_transfer_bytes': {name: len(frame) for name, frame in frames.items()},
        'signature_frame_plus_transferred_key_bytes': len(transferred_key),
        'rejected_controls': controls,
        'scope': 'Opening transport only. All modes have authenticated enrollment hash, deposit, reviewed payment, profile and funding script. Omission modes additionally need the exact enrolled public key. Funding authentication, chain inclusion, enrollment priority, and competing openings are outside these byte counts. No Bitcoin Core or hardware-wallet timing is claimed.'
    }
    print(json.dumps(report, sort_keys=True))
    print('PASS exact opening reconstruction, funding commitment, enrollment and ML-DSA approval')


if __name__ == '__main__':
    main()
