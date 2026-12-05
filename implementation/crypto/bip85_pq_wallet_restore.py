"""Wallet recovery experiment using public test secrets only. Run without arguments.

The two BIP85 HEX paths are experiment parameters. A wallet that also exports
HEX entropy at either path would export the corresponding PQ signing seed.
"""
import ctypes
import hashlib
import hmac
import json
from pathlib import Path
import struct
import subprocess
import sys
import unicodedata


WORDS = ' '.join(['abandon'] * 11 + ['about'])
PASSPHRASE = 'TREZOR'
SEED_VECTOR = ('c55257c360c07c72029aebc1b53c05ed0362ada38ead3e3e9efa3708e5349553'
               '1f09a6987599d18264c1e1c92f2cf141630c7a3c4ab7c81b2f001698e7463b04')
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
HARDENED = 1 << 31
PROFILES = {
    'ML-DSA-44': (32, 1312, 2560, 2420, ('mldsa44',)),
    'SLH-DSA-SHA2-128s': (48, 32, 64, 7856, ('slhdsapuresha2128s', 'slhdsasha2128s')),
}
CALLBACK = ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_size_t)
PREFIX = 'SITOSHI_PUBLIC_FIXTURE='


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def mac(key, data):
    return hmac.digest(key, data, 'sha512')


def wallet_seed(passphrase):
    def normalized(text):
        return unicodedata.normalize('NFKD', text).encode('utf-8')
    return hashlib.pbkdf2_hmac('sha512', normalized(WORDS), normalized('mnemonic' + passphrase), 2048)


def master(seed):
    material = mac(b'Bitcoin seed', seed)
    scalar = int.from_bytes(material[:32], 'big')
    require(0 < scalar < ORDER, 'invalid BIP32 fixture master')
    return scalar, material[32:]


def child(node, index):
    require(0 <= index < HARDENED, 'child index outside hardened fixture range')
    scalar, chain = node
    data = b'\x00' + scalar.to_bytes(32, 'big') + struct.pack('>I', index | HARDENED)
    material = mac(chain, data)
    tweak = int.from_bytes(material[:32], 'big')
    result = (scalar + tweak) % ORDER
    require(tweak < ORDER and result != 0, 'invalid BIP32 child at requested fixture path')
    return result, material[32:]


def hex_entropy(seed, width, index):
    require(16 <= width <= 64, 'invalid BIP85 HEX width')
    node = master(seed)
    for component in (83696968, 128169, width, index):
        node = child(node, component)
    return mac(b'bip-entropy-from-k', node[0].to_bytes(32, 'big'))[:width]


def check_vectors():
    require(wallet_seed(PASSPHRASE).hex() == SEED_VECTOR, 'BIP39 English fixture mismatch')
    node = master(bytes(range(16)))
    require(node[1].hex() == '873dff81c02f525623fd1fe5167eac3a55a049de3d314bb42ee227ffed37d508', 'BIP32 master chain code mismatch')
    require(child(node, 0)[1].hex() == '47fdacbd0f1097043b78c63c20c34ef4ed9a111d980047ad16282c7ae6236141', 'BIP32 hardened child chain code mismatch')


def load_rng_api():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and Path(fields[5]).name.split('.so')[0] == 'liboqs':
            paths.add(fields[5])
    require(len(paths) == 1, 'expected one mapped liboqs shared library, found ' + repr(sorted(paths)))
    lib = ctypes.CDLL(paths.pop())
    lib.OQS_randombytes_custom_algorithm.argtypes = [CALLBACK]
    lib.OQS_randombytes_custom_algorithm.restype = None
    lib.OQS_randombytes_switch_algorithm.argtypes = [ctypes.c_char_p]
    lib.OQS_randombytes_switch_algorithm.restype = ctypes.c_int
    return lib


def fixture_keypair(signer, lib, entropy):
    # Each worker is single-threaded. The callback is installed only for keygen.
    consumed = 0
    requests = []

    @CALLBACK
    def fill(output, length):
        nonlocal consumed
        requests.append(length)
        part = entropy[consumed:consumed + length]
        if length:
            ctypes.memset(output, 0, length)
        if part:
            ctypes.memmove(output, part, len(part))
        consumed += length

    lib.OQS_randombytes_custom_algorithm(fill)
    try:
        pk = signer.generate_keypair()
    finally:
        require(lib.OQS_randombytes_switch_algorithm(b'system') == 0, 'could not restore system randomness')
    require(consumed == len(entropy), 'keygen consumed unexpected entropy: ' + repr(requests))
    return pk, signer.export_secret_key(), requests


def mechanism(oqs, aliases):
    names = oqs.get_enabled_sig_mechanisms()
    for alias in aliases:
        for name in names:
            if ''.join(ch for ch in name.lower() if ch.isalnum()) == alias:
                return name
    raise RuntimeError('required pure signature profile missing: ' + repr(aliases))


def challenge(case, profile):
    return hashlib.sha256(('Sitoshi wallet recovery fixture/' + case + '/' + profile).encode('ascii')).digest()


def worker(case):
    import oqs
    require(case in ('enroll', 'restore', 'passphrase', 'index'), 'unknown worker case')
    seed = wallet_seed('TREZ0R' if case == 'passphrase' else PASSPHRASE)
    index = int(case == 'index')
    rows = {}
    for profile, (width, pk_size, sk_size, sig_size, aliases) in PROFILES.items():
        name = mechanism(oqs, aliases)
        entropy = hex_entropy(seed, width, index)
        with oqs.Signature(name) as signer:
            pk, sk, requests = fixture_keypair(signer, load_rng_api(), entropy)
            signature = signer.sign(challenge(case, profile))
            require((len(pk), len(sk), len(signature)) == (pk_size, sk_size, sig_size), 'profile width mismatch for ' + name)
            require(signer.verify(challenge(case, profile), signature, pk), 'worker signature failed for ' + name)
        rows[profile] = {'mechanism': name, 'pk': pk.hex(), 'fixture_sk_digest': hashlib.sha256(sk).hexdigest(),
                         'sig': signature.hex(), 'rng_requests_B': requests}
    print(PREFIX + json.dumps(rows))


def run_worker(case):
    result = subprocess.run([sys.executable, str(Path(__file__).resolve()), '--fixture', case],
                            text=True, capture_output=True, timeout=180)
    require(result.returncode == 0, case + ' worker failed: ' + result.stderr[-2500:])
    records = [line[len(PREFIX):] for line in result.stdout.splitlines() if line.startswith(PREFIX)]
    require(len(records) == 1, 'missing or duplicate worker record for ' + case)
    return json.loads(records[0])


def main():
    import oqs
    check_vectors()
    cases = {case: run_worker(case) for case in ('enroll', 'restore', 'passphrase', 'index')}
    receipt = {}
    for profile, (width, _, sk_size, _, _) in PROFILES.items():
        enrolled = cases['enroll'][profile]
        pk = bytes.fromhex(enrolled['pk'])
        checks = {}
        with oqs.Signature(enrolled['mechanism']) as verifier:
            for case, rows in cases.items():
                row = rows[profile]
                require(row['mechanism'] == enrolled['mechanism'], 'backend changed between processes')
                same_pk = row['pk'] == enrolled['pk']
                same_sk = hmac.compare_digest(row['fixture_sk_digest'], enrolled['fixture_sk_digest'])
                verified = bool(verifier.verify(challenge(case, profile), bytes.fromhex(row['sig']), pk))
                expected = case in ('enroll', 'restore')
                require((same_pk, same_sk, verified) == (expected,) * 3, profile + ' enrollment mismatch in ' + case)
                checks[case] = {'same_public_key': same_pk, 'same_expanded_secret_digest': same_sk,
                                'signature_verified_against_enrollment': verified}
        receipt[profile] = {'mechanism': enrolled['mechanism'], 'enrollment_path': f"m/83696968'/128169'/{width}'/0'",
                            'alternate_child_index': 1, 'expanded_secret_hashed_B': sk_size,
                            'enrolled_pk_sha256': hashlib.sha256(pk).hexdigest(),
                            'keygen_rng_request_B': enrolled['rng_requests_B'],
                            'restored_signature_B': len(bytes.fromhex(cases['restore'][profile]['sig'])), 'checks': checks}
    print(json.dumps({'profiles': receipt, 'root_and_child_vectors': 'BIP39 seed and BIP32 vector 1 chain codes',
                      'scope': 'Same installed liboqs build and wallet derivation code across fresh processes. The two BIP85 HEX paths are public fixture choices. Independent wallet interoperability, path reservation, and device signing remain open.'}, indent=2))
    print('PASS mnemonic recovery for both enrolled keypairs and both wrong-wallet controls')


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == '--fixture':
        worker(sys.argv[2])
    elif len(sys.argv) == 1:
        main()
    else:
        raise SystemExit('run without arguments')
