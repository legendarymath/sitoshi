"""Replay NIST key-generation vectors through the Core pod's native wallet providers.

Each provider runs in a separate child process. The deterministic random source
serves only public fixture bytes and never falls back to system randomness.
"""
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from urllib.request import urlopen

REVISION = '975de31eb83d87039ec88934fdc47d8c312b892d'
BASE = f'https://raw.githubusercontent.com/usnistgov/ACVP-Server/{REVISION}/gen-val/json-files'
PROFILES = {
    'ML-DSA-44': ('ML-DSA-keyGen-FIPS204', 'ML-DSA-44', ('seed',)),
    'SLH-DSA-SHA2-128s': ('SLH-DSA-keyGen-FIPS205', 'SLH_DSA_PURE_SHA2_128S', ('skSeed', 'skPrf', 'pkSeed')),
}
RANDOM = ct.CFUNCTYPE(None, ct.c_void_p, ct.c_size_t)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def fixture(directory, filename):
    url = f'{BASE}/{directory}/{filename}'
    with urlopen(url, timeout=30) as response:
        raw = response.read()
    value = json.loads(raw)
    objects = value if isinstance(value, list) else [value]
    vector_sets = [item for item in objects if isinstance(item, dict) and 'testGroups' in item]
    if len(vector_sets) != 1:
        raise ValueError(f'Expected one vector set in {url}')
    return vector_sets[0], sha(raw)


def index(rows, field):
    by_id = {row[field]: row for row in rows}
    if not rows or len(by_id) != len(rows):
        raise ValueError(f'Empty list or duplicate {field}')
    return by_id


def hex_bytes(row, name):
    matches = [value for key, value in row.items() if key.casefold() == name.casefold()]
    if len(matches) != 1:
        raise ValueError(f'Expected exactly one {name} field')
    result = bytes.fromhex(matches[0])
    if not result:
        raise ValueError(f'Empty {name}')
    return result


def loaded_oqs():
    # Use the same loaded shared object as the Python binding for the RNG hook.
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and Path(fields[5]).name.split('.so')[0] == 'liboqs':
            paths.add(Path(fields[5]).resolve())
    if len(paths) != 1:
        raise RuntimeError(f'Expected one loaded liboqs shared library, found {sorted(map(str, paths))}')
    library = ct.CDLL(str(paths.pop()))
    library.OQS_randombytes_custom_algorithm.argtypes = [RANDOM]
    library.OQS_randombytes_custom_algorithm.restype = None
    return library


class SeedTape:
    def __init__(self):
        self.callback = RANDOM(self.draw)
        self.reset(b'')

    def reset(self, seed):
        self.seed = seed
        self.used = 0
        self.requests = []

    def draw(self, destination, size):
        # ctypes cannot propagate a Python exception through this native call.
        # Terminate the isolated worker on any callback error or excess draw.
        try:
            end = self.used + size
            if end > len(self.seed):
                os.write(2, b'Native keygen exceeded the public fixture seed\n')
                os._exit(70)
            if size:
                ct.memmove(destination, self.seed[self.used:end], size)
            self.used = end
            self.requests.append(size)
        except BaseException:
            os._exit(71)


def generate(oqs, provider, tape, seed):
    tape.reset(seed)
    with oqs.Signature(provider) as signer:
        public_key = bytes(signer.generate_keypair())
        secret_key = bytes(signer.export_secret_key())
    if tape.used != len(seed):
        raise RuntimeError(f'{provider} consumed {tape.used} of {len(seed)} fixture bytes')
    return public_key, secret_key, list(tape.requests)


def worker(algorithm):
    import oqs
    directory, provider, seed_fields = PROFILES[algorithm]
    prompt, prompt_hash = fixture(directory, 'prompt.json')
    expected, expected_hash = fixture(directory, 'expectedResults.json')
    if prompt['vsId'] != expected['vsId'] or prompt.get('mode', '').casefold() != 'keygen':
        raise ValueError('Prompt and expected results must identify the same key-generation vector set')
    groups = index(prompt['testGroups'], 'tgId')
    answers = index(expected['testGroups'], 'tgId')
    selected = [g for g in groups.values() if g['parameterSet'].casefold() == algorithm.casefold()]
    if not selected:
        raise ValueError(f'No NIST groups for {algorithm}')
    # Initialize the binding before locating the library and installing the hook.
    with oqs.Signature(provider):
        pass
    library = loaded_oqs()
    tape = SeedTape()
    library.OQS_randombytes_custom_algorithm(tape.callback)
    rows = []
    changed_seed = None
    for group in selected:
        gid = group['tgId']
        cases = index(group['tests'], 'tcId')
        references = index(answers[gid]['tests'], 'tcId')
        if cases.keys() != references.keys():
            raise ValueError(f'Case IDs differ for group {gid}')
        for cid, case in cases.items():
            seed = b''.join(hex_bytes(case, field) for field in seed_fields)
            pk, sk, requests = generate(oqs, provider, tape, seed)
            reference = references[cid]
            pk_match = pk == hex_bytes(reference, 'pk')
            sk_match = sk == hex_bytes(reference, 'sk')
            if not (pk_match and sk_match):
                raise ValueError(f'{algorithm} group {gid} case {cid}: public_match={pk_match}, secret_match={sk_match}')
            rows.append({'tgId': gid, 'tcId': cid, 'pk_sha256': sha(pk), 'sk_sha256': sha(sk),
                         'pk_bytes': len(pk), 'sk_bytes': len(sk), 'rng_requests_bytes': requests})
            if changed_seed is None:
                alternate = bytes([seed[0] ^ 1]) + seed[1:]
                other_pk, other_sk, _ = generate(oqs, provider, tape, alternate)
                if other_pk == pk or other_sk == sk:
                    raise ValueError('Changed-seed control reproduced a reference key')
                changed_seed = {'tgId': gid, 'tcId': cid, 'changed_pk_sha256': sha(other_pk)}
    return {'algorithm': algorithm, 'provider': provider, 'liboqs': oqs.oqs_version(),
            'nist_revision': REVISION, 'prompt_sha256': prompt_hash, 'expected_sha256': expected_hash,
            'seed_fields_in_draw_order': seed_fields, 'exact_keypairs': len(rows),
            'changed_seed_control': changed_seed, 'cases': rows}


if __name__ == '__main__':
    if len(sys.argv) == 2 and sys.argv[1] in PROFILES:
        result = worker(sys.argv[1])
        print(json.dumps(result, sort_keys=True), flush=True)
        # The fixture-only hook is process-global. Exit while its callback is live.
        os._exit(0)
    if len(sys.argv) != 1:
        raise SystemExit('Usage: python3 acvp_wallet_keygen_replay.py')
    results = {}
    for name in PROFILES:
        child = subprocess.run([sys.executable, __file__, name], stdout=subprocess.PIPE,
                               text=True, check=True, timeout=100)
        receipt = json.loads(child.stdout.strip().splitlines()[-1])
        if receipt['algorithm'] != name or receipt['exact_keypairs'] < 1 or not receipt['changed_seed_control']:
            raise RuntimeError(f'Incomplete child receipt for {name}')
        print(json.dumps(receipt, sort_keys=True))
        results[name] = receipt['exact_keypairs']
    print(json.dumps({'exact_keypairs': results, 'source_sha256': sha(Path(__file__).read_bytes()),
                      'scope': 'Published primitive seed inputs and native software key generation. Mnemonic derivation and physical device restore require separate evidence.'}, sort_keys=True))
