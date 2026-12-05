"""Measure same-build wallet key recovery on the Linux RunPod.

Each key generation runs in its own spawned process. The liboqs randombytes
hook exists only in that process. Signing runs in a fresh, unmodified process.
The parent retains fixture secrets in memory and prints only public measurements.
This probes a backend. A sequence of RNG requests is not a wallet seed format.
"""

import ctypes
import hashlib
import hmac
import json
import multiprocessing
import os
import secrets
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path


def isolated(function, *args):
    context = multiprocessing.get_context('spawn')
    with ProcessPoolExecutor(max_workers=1, mp_context=context) as worker:
        return worker.submit(function, *args).result(timeout=90)


def loaded_liboqs():
    # Resolve the object already loaded by the Python signer. A second copy
    # of liboqs could otherwise receive the hook while the signer uses the first.
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and fields[5].startswith('/'):
            path = Path(fields[5])
            if path.name == 'liboqs.so' or path.name.startswith('liboqs.so.'):
                paths.add(path.resolve())
    if len(paths) != 1:
        raise RuntimeError('Expected one loaded liboqs shared object')
    return paths.pop()


def generate(profile, replay=None):
    import oqs

    chunks = []
    mismatch = []
    with oqs.Signature(profile) as signer:
        path = loaded_liboqs()
        library = ctypes.CDLL(os.fspath(path))
        callback_type = ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_size_t)

        @callback_type
        def supply(destination, size):
            try:
                index = len(chunks)
                if replay is None:
                    data = secrets.token_bytes(size)
                elif index < len(replay) and len(replay[index]) == size:
                    data = replay[index]
                else:
                    # Always initialize the native buffer. Discard this keypair
                    # on return if the backend's request sequence has changed.
                    mismatch.append(index)
                    data = secrets.token_bytes(size)
                if size:
                    ctypes.memmove(destination, data, size)
                chunks.append(data)
            except BaseException:
                # ctypes cannot propagate Python exceptions through a void C
                # callback. Terminate this disposable worker on callback failure.
                os._exit(70)

        install = library.OQS_randombytes_custom_algorithm
        install.argtypes = [callback_type]
        install.restype = None
        install(supply)
        public = bytes(signer.generate_keypair())
        secret = bytes(signer.export_secret_key())
        if replay is not None and (mismatch or len(chunks) != len(replay)):
            return None
        return public, secret, chunks


def sign_control(profile, public, secret, challenge):
    import oqs

    with oqs.Signature(profile, secret_key=secret) as device:
        signature = device.sign(challenge)
    with oqs.Signature(profile) as verifier:
        if not verifier.verify(challenge, signature, public):
            raise AssertionError('Restored signer failed verification against enrolled key')
        if verifier.verify(challenge + b'!', signature, public):
            raise AssertionError('Signature also verified a changed challenge')
    return len(signature)


def audit(profile):
    enrolled, exported, captured = isolated(generate, profile)
    challenge = b'Sitoshi wallet enrollment control\x00' + secrets.token_bytes(32)
    full_width = isolated(sign_control, profile, enrolled, exported, challenge)
    report = {
        'mechanism': profile,
        'enrolled_public_key_B': len(enrolled),
        'exported_secret_B': len(exported),
        'full_secret_restore_verified_signature_B': full_width,
        'keygen_rng_request_B': [len(chunk) for chunk in captured],
        'captured_rng_payload_B': sum(map(len, captured)),
    }
    if not any(captured):
        report['replay_result'] = 'no key-generation randomness observed through this hook'
        return report

    restored = isolated(generate, profile, captured)
    if restored is None:
        report['replay_result'] = 'backend requested a different sequence of byte lengths'
        return report
    restored_public, restored_secret, _ = restored
    same_public = hmac.compare_digest(enrolled, restored_public)
    same_secret = hmac.compare_digest(exported, restored_secret)
    report.update(enrolled_public_key_reproduced=same_public,
                  expanded_secret_reproduced=same_secret)
    if not same_public:
        report['replay_result'] = 'enrollment check refused the regenerated public key'
        return report

    # An independent backup of identical shape must not pass enrollment just
    # because the algorithm name and all of its field lengths match.
    other = [secrets.token_bytes(len(chunk)) for chunk in captured]
    alternate = isolated(generate, profile, other)
    if alternate is None:
        report['alternate_backup_result'] = 'request sequence differed'
    elif hmac.compare_digest(enrolled, alternate[0]):
        raise AssertionError('Independent randomness reproduced the enrolled public key')
    else:
        report['alternate_backup_result'] = 'enrollment check refused different public key'

    fresh_challenge = b'Sitoshi restored wallet control\x00' + secrets.token_bytes(32)
    width = isolated(sign_control, profile, enrolled, restored_secret, fresh_challenge)
    if width != full_width:
        raise AssertionError('Fixed-width profile changed signature length after restore')
    report['replayed_key_verified_signature_B'] = width
    report['replay_result'] = ('exact keypair reproduced' if same_secret else
                               'signing authority recovered with different secret encoding')
    return report


def main():
    import oqs

    enabled = set(oqs.get_enabled_sig_mechanisms())
    candidates = [('ML-DSA-44',), ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s')]
    profiles = []
    for names in candidates:
        match = next((name for name in names if name in enabled), None)
        if match is None:
            raise RuntimeError('Required profile unavailable: ' + ' or '.join(names))
        profiles.append(match)
    library = loaded_liboqs()
    results = [audit(profile) for profile in profiles]
    print(json.dumps({
        'liboqs_file': library.name,
        'liboqs_sha256': hashlib.sha256(library.read_bytes()).hexdigest(),
        'profiles': results,
        'scope': 'Same host and shared-library build. Payload sizes exclude profile, framing, enrollment record and backup protection. No cross-version seed format or hardware-wallet qualification is established.'
    }, indent=2))
    print('PASS full-secret signing controls and key-generation replay classification')


if __name__ == '__main__':
    main()
