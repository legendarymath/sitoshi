"""Exercise wallet reconnects with real liboqs signatures on public test payments.

The receiver persists a reviewed payment digest, enrolled public key and contiguous
signature prefix. The signer has either the original signature or a fresh one for
that job. The receiver sends a two-byte prefix length and a SHA-256 commitment.
The signer replies with a one-byte disposition followed by a suffix or a full
signature. A commitment match saves transport. Only public-key verification can
release the assembled approval. This fixture has no Bitcoin consensus changes.
"""

import hashlib
import json
from importlib.metadata import PackageNotFoundError, version

import oqs


PROFILES = (
    ('ML-DSA-44', ('ML-DSA-44',), 1312, 2420),
    ('SLH-DSA-SHA2-128s', ('SLH-DSA-SHA2-128s', 'SLH_DSA_PURE_SHA2_128S',
                           'SLH-DSA-SHA2-128s-pure', 'SPHINCS+-SHA2-128s-simple'), 32, 7856),
)
FULL = b'F'
SUFFIX = b'S'
DOMAIN = b'Sitoshi/wallet-signature-resume/test-v1\x00'


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def u16(value):
    return value.to_bytes(2, 'big')


def job_id(profile, public_key, payment_digest):
    name = profile.encode('ascii')
    if len(payment_digest) != 32:
        raise ValueError('expected a reviewed 32-byte payment digest')
    return hashlib.sha256(DOMAIN + u16(len(name)) + name + u16(len(public_key))
                          + public_key + payment_digest).digest()


def request(job, prefix):
    offset = u16(len(prefix))
    return offset + hashlib.sha256(DOMAIN + job + offset + prefix).digest()


def respond(job, candidate, packet, width):
    if len(packet) != 34 or len(candidate) != width:
        raise ValueError('invalid request or candidate width')
    offset = int.from_bytes(packet[:2], 'big')
    if offset > width:
        raise ValueError('offset exceeds signature width')
    if request(job, candidate[:offset]) == packet:
        return SUFFIX + candidate[offset:]
    return FULL + candidate


def assemble(prefix, reply, width):
    if len(prefix) > width:
        raise ValueError('stored prefix exceeds signature width')
    mode, payload = reply[:1], reply[1:]
    if mode == FULL and len(payload) == width:
        return payload
    if mode == SUFFIX and len(payload) == width - len(prefix):
        return prefix + payload
    raise ValueError('invalid response disposition or payload width')


def release(verifier, public_key, reviewed_message, prefix, reply, width):
    signature = assemble(prefix, reply, width)
    if not verifier.verify(reviewed_message, signature, public_key):
        raise ValueError('approval failed verification for the reviewed job')
    return signature


def must_reject(function, *args):
    try:
        function(*args)
    except ValueError:
        return
    raise AssertionError(f'{function.__name__} accepted an invalid fixture')


def common_prefix(left, right):
    return next((i for i, pair in enumerate(zip(left, right)) if pair[0] != pair[1]),
                min(len(left), len(right)))


def check_cuts(job, original, candidate, verifier, public_key, message):
    width = len(original)
    same = common_prefix(original, candidate)
    count = 0
    rows = []
    selected = {0, 1, width // 2, width - 1, width, same, min(same + 1, width)}
    for offset in range(width + 1):
        prefix = original[:offset]
        packet = request(job, prefix)
        reply = respond(job, candidate, packet, width)
        expected_mode = SUFFIX if offset <= same else FULL
        require(reply[:1] == expected_mode, f'wrong disposition at offset {offset}')
        assembled = assemble(prefix, reply, width)
        require(assembled == candidate, f'reconstruction changed bytes at offset {offset}')
        count += int(reply[:1] == SUFFIX)
        if offset in selected:
            approved = release(verifier, public_key, message, prefix, reply, width)
            require(approved == candidate, 'released bytes differ from the candidate')
            rows.append({'offset': offset, 'mode': reply[:1].decode('ascii'),
                         'request_bytes': len(packet), 'reply_bytes': len(reply),
                         'net_bytes_saved_vs_bare_full_signature': width - len(packet) - len(reply)})
    return {'tested_offsets': width + 1, 'identical_leading_bytes': same,
            'suffix_replies': count, 'full_replies': width + 1 - count,
            'verified_boundary_examples': rows}


def profile_result(family, choices, pk_size, width, enabled):
    backend = next((name for name in choices if name in enabled), None)
    if backend is None:
        available = sorted(name for name in enabled if '128' in name or 'ML-DSA' in name)
        raise RuntimeError(f'{family} backend unavailable. Related enabled names: {available}')
    legacy = backend.startswith('SPHINCS+')
    # Report the exact mechanism. A legacy result exercises transport on that
    # backend and cannot qualify a FIPS 205 implementation.
    digest = hashlib.sha256(b'public fixture / reviewed payment A').digest()
    other_digest = hashlib.sha256(b'public fixture / reviewed payment B').digest()
    with oqs.Signature(backend) as signer, oqs.Signature(backend) as verifier:
        pk = signer.generate_keypair()
        first = signer.sign(digest)
        fresh = signer.sign(digest)
        wrong_payment = signer.sign(other_digest)
        with oqs.Signature(backend) as other_signer:
            other_pk = other_signer.generate_keypair()
            wrong_key = other_signer.sign(digest)
        require(len(pk) == pk_size and len(first) == len(fresh) == width, 'unexpected profile width')
        require(other_pk != pk and verifier.verify(digest, wrong_key, other_pk), 'other signer setup')
        require(verifier.verify(other_digest, wrong_payment, pk), 'other payment setup')
        require(all(verifier.verify(digest, sig, pk) for sig in (first, fresh)), 'signing setup')
        job = job_id(backend, pk, digest)
        cached = check_cuts(job, first, first, verifier, pk, digest)
        resigned = check_cuts(job, first, fresh, verifier, pk, digest)
        # Force a mismatch even on deterministic signers. A changed saved prefix
        # must trigger a full retransmission of the valid signature.
        damaged = bytes([first[0] ^ 1]) + first[1:width // 2]
        reset = respond(job, fresh, request(job, damaged), width)
        # Compare to the cached signature to guarantee the changed byte differs.
        forced = respond(job, first, request(job, damaged), width)
        require(forced == FULL + first, 'damaged prefix did not trigger restart')
        require(release(verifier, pk, digest, damaged, forced, width) == first, 'restart failed')
        require(release(verifier, pk, digest, damaged, reset, width) == fresh, 'fresh recovery failed')
        prefix = first[:width // 2]
        for other_job in (job_id(backend, pk, other_digest), job_id(backend, other_pk, digest)):
            require(respond(job, first, request(other_job, prefix), width) == FULL + first,
                    'request from another job reused a prefix')
        # A read from a stale session may be well framed and cryptographically
        # valid for a different job. Test the receiver even if the peer sends it.
        must_reject(release, verifier, pk, digest, prefix, FULL + wrong_payment, width)
        must_reject(release, verifier, pk, digest, prefix, FULL + wrong_key, width)
        must_reject(release, verifier, pk, digest, damaged, SUFFIX + first[len(damaged):], width)
        packet = request(job, prefix)
        must_reject(respond, job, first, packet[:-1], width)
        must_reject(respond, job, first, u16(width + 1) + packet[2:], width)
        must_reject(respond, job, first[:-1], packet, width)
        for bad in (b'', b'?' + first, FULL + first[:-1], FULL + first + b'x',
                    SUFFIX + first[len(prefix) + 1:]):
            must_reject(assemble, prefix, bad, width)
    return {'family': family, 'actual_backend': backend,
            'scope': 'legacy SPHINCS+ transport fixture' if legacy else 'named liboqs transport fixture',
            'public_key_bytes': len(pk), 'signature_bytes': width,
            'cached_signature': cached, 'fresh_signature': resigned,
            'negative_controls': 'passed'}


def main():
    enabled = set(oqs.get_enabled_sig_mechanisms())
    try:
        wrapper = version('liboqs-python')
    except PackageNotFoundError:
        wrapper = 'package metadata unavailable'
    print(json.dumps({'liboqs_python': wrapper, 'liboqs': getattr(oqs, 'oqs_version', lambda: 'unknown')()}), flush=True)
    for profile in PROFILES:
        print(json.dumps(profile_result(*profile, enabled)), flush=True)
    print('PASS cached and fresh reconnects, job binding, malformed frames and final verification')


if __name__ == '__main__':
    main()
