"""Test whether changing the SLH-DSA parameter set preserves an enrolled key.

Run as a standalone process. All key material comes from public fixture labels.
The RNG hook is active only during key generation. Signing uses the system RNG.
"""
import ctypes
import hashlib
import json
from pathlib import Path

import oqs


VERIFY_CMD = 'python3 implementation/crypto/slh_wallet_parameter_restore.py'
RNG = ctypes.CFUNCTYPE(None, ctypes.POINTER(ctypes.c_uint8), ctypes.c_size_t)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def provider_name(profile):
    aliases = [f'slhdsapuresha2{profile}', f'slhdsasha2{profile}']
    for alias in aliases:
        for name in oqs.get_enabled_sig_mechanisms():
            if ''.join(c for c in name.lower() if c.isalnum()) == alias:
                return name
    raise RuntimeError(f'Pure SHA2-{profile} provider unavailable')


def loaded_library():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and fields[5].startswith('/'):
            path = Path(fields[5])
            if path.name == 'liboqs.so' or path.name.startswith('liboqs.so.'):
                paths.add(path.resolve())
    require(len(paths) == 1, f'Expected one loaded liboqs shared object, found {paths}')
    lib = ctypes.CDLL(str(paths.pop()))
    lib.OQS_randombytes_custom_algorithm.argtypes = [RNG]
    lib.OQS_randombytes_custom_algorithm.restype = None
    lib.OQS_randombytes_switch_algorithm.argtypes = [ctypes.c_char_p]
    lib.OQS_randombytes_switch_algorithm.restype = ctypes.c_int
    return lib


def generate(lib, algorithm, material):
    consumed = 0
    requests = []

    @RNG
    def supply(destination, count):
        nonlocal consumed
        requests.append(count)
        part = material[consumed:consumed + count]
        if count:
            ctypes.memset(destination, 0, count)
        if part:
            ctypes.memmove(destination, part, len(part))
        consumed += count

    with oqs.Signature(algorithm) as signer:
        lib.OQS_randombytes_custom_algorithm(supply)
        try:
            public = bytes(signer.generate_keypair())
            secret = bytes(signer.export_secret_key())
        finally:
            require(lib.OQS_randombytes_switch_algorithm(b'system') == 0,
                    'Failed to restore the system RNG')
    require(consumed == len(material), f'{algorithm} requested {consumed} fixture bytes')
    require(len(public) == 32 and len(secret) == 64, 'Unexpected key encoding')
    require(secret[:48] == material and secret[32:] == public,
            'Exported key does not match the supplied SLH seed fields and public key')
    return public, secret, requests


def run_fixture(lib, providers, index):
    label = f'Sitoshi/public/SLH-wallet-restore/{index}'.encode('ascii')
    material = hashlib.shake_256(label).digest(48)
    message = hashlib.sha256(b'Sitoshi/test-only/spend/' + label).digest()
    enrolled = {}
    restored = {}
    draws = {}
    for profile, algorithm in providers.items():
        public, secret, first_draws = generate(lib, algorithm, material)
        recovered_public, recovered_secret, second_draws = generate(lib, algorithm, material)
        require((recovered_public, recovered_secret) == (public, secret),
                f'{profile} same-profile restore failed for fixture {index}')
        enrolled[profile] = public
        restored[profile] = recovered_secret
        draws[profile] = [first_draws, second_draws]

    same_seed_field = enrolled['128s'][:16] == enrolled['128f'][:16]
    same_root = enrolled['128s'][16:] == enrolled['128f'][16:]
    require(same_seed_field, 'The two enrolled keys have different public seed fields')
    checks = []
    for profile, algorithm in providers.items():
        with oqs.Signature(algorithm, secret_key=restored[profile]) as signer:
            signature = signer.sign(message)
        with oqs.Signature(algorithm) as verifier:
            for enrollment, public in enrolled.items():
                accepted = bool(verifier.verify(message, signature, public))
                expected = public == enrolled[profile]
                require(accepted == expected,
                        f'Unexpected verification for {profile} against {enrollment}')
                checks.append({'sign_and_verify_profile': profile,
                               'enrolled_public_key_from': enrollment,
                               'signature_bytes': len(signature), 'accepted': accepted})
            require(not verifier.verify(message + b'!', signature, enrolled[profile]),
                    'Changed-message control unexpectedly verified')
    return {'fixture': index, 'keygen_rng_request_bytes': draws,
            'same_public_seed_field': same_seed_field, 'same_public_root': same_root,
            'same_complete_public_key': enrolled['128s'] == enrolled['128f'],
            'same_profile_restores': len(enrolled), 'verification': checks}


def main():
    providers = {p: provider_name(p) for p in ('128s', '128f')}
    lib = loaded_library()
    rows = [run_fixture(lib, providers, i) for i in range(3)]
    matches = sum(row['same_complete_public_key'] for row in rows)
    print(json.dumps({'result': 'PASS', 'liboqs': oqs.oqs_version(), 'providers': providers,
                      'cross_profile_key_matches': matches, 'fixtures': rows,
                      'scope': 'Recovery from the same 48 SLH key-generation bytes. Each signature is verified with its own algorithm against each enrolled public key. Wallet seed derivation, Bitcoin script execution and physical devices are outside this measurement.',
                      'verify_cmd': VERIFY_CMD}, sort_keys=True))


if __name__ == '__main__':
    main()
