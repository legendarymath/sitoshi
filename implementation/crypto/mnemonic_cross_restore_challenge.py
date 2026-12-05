"""Cross-process mnemonic recovery for two fresh, public test enrollments.

Only the BIP39 stretching implementation varies between enrollment and recovery.
Both sides use the stated hardened BIP85 raw-entropy paths and the same liboqs
backend. The RNG adapter is confined to key generation in a test subprocess.
"""
import ctypes
import hashlib
import hmac
import json
import os
from pathlib import Path
import secrets
import subprocess
import sys
import tempfile
import time
import unicodedata


WORDS = ' '.join(['abandon'] * 11 + ['about'])
VECTOR = bytes.fromhex(
    'c55257c360c07c72029aebc1b53c05ed0362ada38ead3e3e9efa3708e5349553'
    '1f09a6987599d18264c1e1c92f2cf141630c7a3c4ab7c81b2f001698e7463b04'
)
PROFILES = {'ML-DSA-44': (32, 1312, 2420), 'SLH_DSA_PURE_SHA2_128S': (48, 32, 7856)}
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def normalized(text):
    return unicodedata.normalize('NFKD', text).encode('utf-8')


def stretch(words, passphrase, method):
    password = normalized(words)
    salt = b'mnemonic' + normalized(passphrase)
    if method == 'library':
        return hashlib.pbkdf2_hmac('sha512', password, salt, 2048, dklen=64)
    require(method == 'reference', 'unknown stretching method')
    # A 64-byte SHA-512 PBKDF2 result requires only block number one.
    current = hmac.digest(password, salt + bytes.fromhex('00000001'), 'sha512')
    combined = int.from_bytes(current, 'big')
    for _ in range(1, 2048):
        current = hmac.digest(password, current, 'sha512')
        combined ^= int.from_bytes(current, 'big')
    return combined.to_bytes(64, 'big')


def enrollment_entropy(seed, width):
    root = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    scalar = int.from_bytes(root[:32], 'big')
    chain = root[32:]
    require(0 < scalar < ORDER, 'invalid fixture root')
    for index in (83696968, 128169, width, 0):
        encoded = b'\x00' + scalar.to_bytes(32, 'big') + (index + 2**31).to_bytes(4, 'big')
        child = hmac.digest(chain, encoded, 'sha512')
        delta = int.from_bytes(child[:32], 'big')
        require(delta < ORDER, 'invalid child at the specified fixture path')
        scalar = (scalar + delta) % ORDER
        require(scalar != 0, 'zero child at the specified fixture path')
        chain = child[32:]
    return hmac.digest(b'bip-entropy-from-k', scalar.to_bytes(32, 'big'), 'sha512')[:width]


def loaded_oqs_library():
    # Use the mapped library that owns the Python signer's RNG state.
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(None, 5)
        if len(fields) == 6:
            name = Path(fields[5]).name
            if name == 'liboqs.so' or name.startswith('liboqs.so.'):
                paths.add(fields[5])
    require(len(paths) == 1, f'expected one mapped liboqs shared object, found {paths}')
    return ctypes.CDLL(paths.pop())


def fixture_keypair(signer, entropy):
    lib = loaded_oqs_library()
    callback_type = ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_size_t)
    lib.OQS_randombytes_custom_algorithm.argtypes = [callback_type]
    lib.OQS_randombytes_custom_algorithm.restype = None
    lib.OQS_randombytes_switch_algorithm.argtypes = [ctypes.c_char_p]
    lib.OQS_randombytes_switch_algorithm.restype = ctypes.c_int
    consumed = 0
    requests = []

    @callback_type
    def provide(dest, count):
        nonlocal consumed
        end = consumed + count
        if end > len(entropy):
            os.write(2, b'Key generation exceeded the fixture entropy budget\n')
            os._exit(73)
        if count:
            ctypes.memmove(dest, entropy[consumed:end], count)
        requests.append(count)
        consumed = end

    lib.OQS_randombytes_custom_algorithm(provide)
    try:
        public_key = signer.generate_keypair()
    finally:
        require(lib.OQS_randombytes_switch_algorithm(b'system') == 0, 'system RNG restore failed')
    require(consumed == len(entropy), f'backend consumed {consumed} of {len(entropy)} fixture bytes')
    return public_key, requests


def run_wallet(role, output, challenge):
    import oqs
    roles = {
        'enroll': ('library', 'Caf\u00e9'),
        'restore': ('reference', 'Cafe\u0301'),
        'wrong': ('reference', 'Cafe'),
    }
    method, passphrase = roles[role]
    require(stretch(WORDS, 'TREZOR', method) == VECTOR, f'{method} failed the BIP39 seed vector')
    start = time.perf_counter_ns()
    seed = stretch(WORDS, passphrase, method)
    result = {'stretch_ns': time.perf_counter_ns() - start, 'profiles': {}}
    for name, (width, public_size, signature_size) in PROFILES.items():
        entropy = enrollment_entropy(seed, width)
        with oqs.Signature(name) as signer:
            start = time.perf_counter_ns()
            public_key, requests = fixture_keypair(signer, entropy)
            keygen_ns = time.perf_counter_ns() - start
            require(len(public_key) == public_size, f'{name} public key length')
            record = {'pk': public_key.hex(), 'entropy_requests_B': requests, 'keygen_ns': keygen_ns}
            if role != 'enroll':
                start = time.perf_counter_ns()
                signature = signer.sign(challenge)
                record['sign_ns'] = time.perf_counter_ns() - start
                require(len(signature) == signature_size, f'{name} signature length')
                record['signature'] = signature.hex()
            result['profiles'][name] = record
    output.write_text(json.dumps(result), encoding='ascii')


def child(role, directory, challenge=b''):
    output = directory / (role + '.json')
    subprocess.run([sys.executable, str(Path(__file__).resolve()), role, str(output), challenge.hex()], check=True, timeout=240)
    return json.loads(output.read_text(encoding='ascii'))


def main():
    import oqs
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        enrolled = child('enroll', directory)
        challenge = hashlib.sha256(b'Sitoshi/mnemonic-restore/test\x00' + secrets.token_bytes(32)).digest()
        restored = child('restore', directory, challenge)
        wrong = child('wrong', directory, challenge)
    changed = bytes([challenge[0] ^ 1]) + challenge[1:]
    receipt = {
        'liboqs': oqs.oqs_version(), 'challenge_hex': challenge.hex(), 'profiles': {},
        'stretch_ns_single_sample': {'enroll': enrolled['stretch_ns'], 'restore': restored['stretch_ns']},
        'scope': 'Fresh public fixtures. Independent PBKDF2 control flow, shared SHA-512, normalization, child derivation and PQ backend. Linux host timings. These enrollments do not establish compatibility with a previous wallet profile or a hardware signer.'
    }
    for name, (width, _, _) in PROFILES.items():
        original = enrolled['profiles'][name]
        recovered = restored['profiles'][name]
        other = wrong['profiles'][name]
        pk = bytes.fromhex(original['pk'])
        other_pk = bytes.fromhex(other['pk'])
        signature = bytes.fromhex(recovered['signature'])
        other_signature = bytes.fromhex(other['signature'])
        require(recovered['pk'] == original['pk'] and other_pk != pk, f'{name} enrollment identity')
        with oqs.Signature(name) as verifier:
            start = time.perf_counter_ns()
            valid = verifier.verify(challenge, signature, pk)
            verify_ns = time.perf_counter_ns() - start
            require(valid, f'{name} restored authorization failed')
            require(verifier.verify(challenge, other_signature, other_pk), f'{name} wrong-passphrase control is unusable')
            require(not verifier.verify(challenge, other_signature, pk), f'{name} wrong passphrase authorized enrolled key')
            require(not verifier.verify(changed, signature, pk), f'{name} modified challenge authorized')
        receipt['profiles'][name] = {
            'fixture_path': f"m/83696968'/128169'/{width}'/0'", 'enrollment_pk_sha256': hashlib.sha256(pk).hexdigest(),
            'public_key_B': len(pk), 'signature_B': len(signature), 'enroll_rng_requests_B': original['entropy_requests_B'],
            'restored_key_matches': True, 'wrong_passphrase_signature_valid_for_own_key': True,
            'wrong_passphrase_authorized_enrollment': False, 'modified_challenge_accepted': False,
            'restored_keygen_ns_single_sample': recovered['keygen_ns'], 'sign_ns_single_sample': recovered['sign_ns'],
            'verify_ns_single_sample': verify_ns,
        }
    print(json.dumps(receipt, indent=2, sort_keys=True))
    print('PASS mnemonic vector, fresh enrollment recovery, wrong passphrase and challenge mutation')


if __name__ == '__main__':
    if len(sys.argv) == 1:
        main()
    elif len(sys.argv) == 4:
        run_wallet(sys.argv[1], Path(sys.argv[2]), bytes.fromhex(sys.argv[3]))
    else:
        raise SystemExit('Run without arguments for the full test')
