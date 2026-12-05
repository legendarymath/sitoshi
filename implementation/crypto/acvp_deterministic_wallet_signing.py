"""Replay public NIST deterministic, external, pure sigGen cases on liboqs.

Run as a standalone test process. The randombytes hook adapts the randomized
provider entry point to a known-answer test. It takes only public fixture keys.
It measures provider requests, not physical entropy availability or leakage.
"""
import ctypes as c
import ctypes.util
import hashlib
import json
import os
from pathlib import Path
import sys
import urllib.request

REVISION = '975de31eb83d87039ec88934fdc47d8c312b892d'
ROOT = f'https://raw.githubusercontent.com/usnistgov/ACVP-Server/{REVISION}/gen-val/json-files'
PROFILES = (
    ('ML-DSA-44', 'ML-DSA-sigGen-FIPS204', ('ML-DSA-44',), 2560, 2420),
    ('SLH-DSA-SHA2-128s', 'SLH-DSA-sigGen-FIPS205',
     ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s'), 64, 7856),
)
RANDOMBYTES = c.CFUNCTYPE(None, c.c_void_p, c.c_size_t)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def vector_file(directory, name):
    url = f'{ROOT}/{directory}/{name}.json'
    with urllib.request.urlopen(url, timeout=35) as response:
        raw = response.read()
    obj = json.loads(raw)
    if isinstance(obj, list):
        candidates = [v for v in obj if isinstance(v, dict) and 'testGroups' in v]
        require(len(candidates) == 1, f'ambiguous vector set in {url}')
        obj = candidates[0]
    return obj['testGroups'], sha(raw)


def library():
    lib = c.CDLL(ctypes.util.find_library('oqs') or 'liboqs.so')
    bindings = (
        ('OQS_init', None, []),
        ('OQS_version', c.c_char_p, []),
        ('OQS_SIG_new', c.c_void_p, [c.c_char_p]),
        ('OQS_SIG_free', None, [c.c_void_p]),
        ('OQS_randombytes_custom_algorithm', None, [RANDOMBYTES]),
        ('OQS_randombytes_switch_algorithm', c.c_int, [c.c_char_p]),
        ('OQS_SIG_sign_with_ctx_str', c.c_int,
         [c.c_void_p, c.c_void_p, c.POINTER(c.c_size_t), c.c_void_p, c.c_size_t,
          c.c_void_p, c.c_size_t, c.c_void_p]),
    )
    for name, result, arguments in bindings:
        fn = getattr(lib, name)
        fn.restype = result
        fn.argtypes = arguments
    lib.OQS_init()
    return lib


def sign_fixture(lib, signer, secret, message, context, tape, width):
    requests = []
    served = 0

    @RANDOMBYTES
    def supply(destination, size):
        nonlocal served
        requests.append(size)
        if size > len(tape) - served:
            # The native callback has no error return. Stop before releasing bytes.
            os.write(2, f'unexpected fixture RNG request: {requests}\n'.encode())
            os._exit(3)
        if size:
            c.memmove(destination, tape[served:served + size], size)
        served += size

    output = c.create_string_buffer(width)
    used = c.c_size_t()
    lib.OQS_randombytes_custom_algorithm(supply)
    try:
        status = lib.OQS_SIG_sign_with_ctx_str(
            signer, output, c.byref(used), message, len(message),
            context or None, len(context), secret)
    finally:
        if lib.OQS_randombytes_switch_algorithm(b'system') != 0:
            os.write(2, b'could not restore system randombytes\n')
            os._exit(4)
    require(status == 0 and used.value == width, 'provider signing or width check failed')
    require(served == len(tape), f'provider consumed {served} of {len(tape)} fixture bytes')
    return output.raw, requests


def signing_input(algorithm, secret):
    if algorithm == 'ML-DSA-44':
        return bytes(32)  # FIPS 204 deterministic rnd.
    # FIPS 205 deterministic opt_rand = PK.seed. The SHA2-128s secret key
    # encodes SK.seed || SK.prf || PK.seed || PK.root in four 16-byte fields.
    return secret[32:48]


def selected_cases(groups, algorithm):
    cases = []
    for group in groups:
        if (group['parameterSet'].lower() != algorithm.lower()
                or group.get('deterministic') is not True
                or group.get('signatureInterface', '').lower() != 'external'
                or group.get('preHash', '').lower() != 'pure'):
            continue
        for test in group['tests']:
            cases.append(((group['tgId'], test['tcId']), test))
    require(cases, f'no explicitly deterministic external pure cases for {algorithm}')
    require(len({key for key, _ in cases}) == len(cases), 'duplicate prompt case')
    return sorted(cases, key=lambda entry: entry[0])


def replay(lib, profile):
    algorithm, directory, aliases, sk_bytes, sig_bytes = profile
    prompts, prompt_hash = vector_file(directory, 'prompt')
    cases = selected_cases(prompts, algorithm)
    del prompts
    results, results_hash = vector_file(directory, 'expectedResults')
    wanted = {key for key, _ in cases}
    answers = {}
    for group in results:
        for test in group['tests']:
            key = (group['tgId'], test['tcId'])
            if key in wanted:
                require(key not in answers, f'duplicate answer {key}')
                answers[key] = bytes.fromhex(test['signature'])
    del results
    require(set(answers) == wanted, 'missing NIST answers')
    for name in aliases:
        signer = lib.OQS_SIG_new(name.encode('ascii'))
        if signer:
            break
    else:
        raise RuntimeError(f'provider unavailable for {algorithm}')

    rows = []
    control = None
    try:
        for key, test in cases:
            secret = bytes.fromhex(test['sk'])
            message = bytes.fromhex(test['message'])
            context = bytes.fromhex(test['context'])
            require(len(secret) == sk_bytes and len(context) <= 255, f'bad fixture {key}')
            expected = answers[key]
            require(len(expected) == sig_bytes, f'bad answer width {key}')
            tape = signing_input(algorithm, secret)
            signature, requests = sign_fixture(lib, signer, secret, message, context, tape, sig_bytes)
            require(signature == expected,
                    f'{algorithm} {key}: expected {sha(expected)}, obtained {sha(signature)}')
            rows.append({'tgId': key[0], 'tcId': key[1], 'context_bytes': len(context),
                         'rng_requests': requests, 'signature_sha256': sha(signature)})
            if control is None:
                alternate = bytes([tape[0] ^ 1]) + tape[1:]
                changed, draws = sign_fixture(lib, signer, secret, message, context,
                                              alternate, sig_bytes)
                require(changed != expected, f'{algorithm} {key}: insensitive input control')
                control = {'tgId': key[0], 'tcId': key[1], 'rng_requests': draws,
                           'changed_signature_sha256': sha(changed)}
    finally:
        lib.OQS_SIG_free(signer)
    return {'algorithm': algorithm, 'provider': name, 'prompt_sha256': prompt_hash,
            'expected_results_sha256': results_hash, 'exact_matches': len(rows),
            'signature_bytes': sig_bytes, 'changed_input_control': control, 'cases': rows}


def main():
    lib = library()
    counts = {}
    for profile in PROFILES:
        receipt = replay(lib, profile)
        counts[receipt['algorithm']] = receipt['exact_matches']
        print(json.dumps(receipt, sort_keys=True), flush=True)
    print(json.dumps({'nist_revision': REVISION, 'liboqs': lib.OQS_version().decode(),
                      'source_sha256': sha(Path(__file__).read_bytes()),
                      'deterministic_exact_matches': counts,
                      'scope': 'public fixture keys, software provider, explicit deterministic input'},
                     sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
