"""Replay NIST external, pure, randomized sigGen fixtures in a standalone process.

The test RNG serves only the selected public vector's signing randomness. This
entry point generates no keys and reads no wallet data. Run each provider in
its own process because liboqs selects its randomness callback process-wide.
"""
import ctypes as ct
import ctypes.util
import hashlib
import json
import subprocess
import sys
from pathlib import Path
from urllib.request import urlopen

REV = '975de31eb83d87039ec88934fdc47d8c312b892d'
ROOT = f'https://raw.githubusercontent.com/usnistgov/ACVP-Server/{REV}/gen-val/json-files'
# ACVP directory, native mechanism, entropy field, entropy/key/signature widths.
PROFILES = {
    'ML-DSA-44': ('ML-DSA-sigGen-FIPS204', 'ML-DSA-44', 'rnd', 32, 2560, 2420),
    'SLH-DSA-SHA2-128s': ('SLH-DSA-sigGen-FIPS205', 'SLH_DSA_PURE_SHA2_128S', 'additionalRandomness', 16, 64, 7856),
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def corpus(directory, filename):
    url = f'{ROOT}/{directory}/{filename}'
    with urlopen(url, timeout=90) as stream:
        raw = stream.read()
    doc = json.loads(raw)
    items = doc if isinstance(doc, list) else [doc]
    sets = [item for item in items if 'testGroups' in item]
    if len(sets) != 1:
        raise ValueError(f'expected one vector set at {url}')
    return sets[0], sha(raw)


def read_cases(profile):
    directory, _, entropy_field, entropy_size, key_size, sig_size = PROFILES[profile]
    prompt, prompt_hash = corpus(directory, 'prompt.json')
    answers, answer_hash = corpus(directory, 'expectedResults.json')
    answer_index = {}
    for group in answers['testGroups']:
        for case in group['tests']:
            key = group['tgId'], case['tcId']
            if key in answer_index:
                raise ValueError(f'duplicate NIST answer {key}')
            answer_index[key] = case['signature']
    selected = {}
    for group in prompt['testGroups']:
        if group['parameterSet'].lower() != profile.lower():
            continue
        if (group['testType'], group.get('signatureInterface'), group.get('preHash'), group.get('deterministic')) != ('AFT', 'external', 'pure', False):
            continue
        for case in group['tests']:
            key = group['tgId'], case['tcId']
            if key in selected:
                raise ValueError(f'duplicate NIST prompt {key}')
            sk = bytes.fromhex(case['sk'])
            message = bytes.fromhex(case['message'])
            context = bytes.fromhex(case['context'])
            entropy = bytes.fromhex(case[entropy_field])
            answer = bytes.fromhex(answer_index[key])
            if (len(entropy), len(sk), len(answer)) != (entropy_size, key_size, sig_size) or len(context) > 255:
                raise ValueError(f'wrong fixture width for {profile} {key}')
            selected[key] = sk, message, context, entropy, answer
    if not selected:
        raise ValueError(f'no external pure randomized cases for {profile}')
    return selected, {'prompt_sha256': prompt_hash, 'answers_sha256': answer_hash}


RandomFill = ct.CFUNCTYPE(None, ct.c_void_p, ct.c_size_t)


def load_library():
    candidate = ctypes.util.find_library('oqs') or 'liboqs.so'
    try:
        lib = ct.CDLL(candidate)
    except OSError:
        from oqs.oqs import native
        lib = native()
    ptr, size = ct.c_void_p, ct.c_size_t
    signatures = {
        'OQS_init': (None, []),
        'OQS_version': (ct.c_char_p, []),
        'OQS_SIG_new': (ptr, [ct.c_char_p]),
        'OQS_SIG_free': (None, [ptr]),
        'OQS_randombytes_custom_algorithm': (None, [RandomFill]),
        'OQS_randombytes_switch_algorithm': (ct.c_int, [ct.c_char_p]),
        'OQS_SIG_sign_with_ctx_str': (ct.c_int, [ptr, ptr, ct.POINTER(size), ct.c_char_p, size, ct.c_char_p, size, ct.c_char_p]),
    }
    for name, (result, args) in signatures.items():
        function = getattr(lib, name)
        function.restype = result
        function.argtypes = args
    lib.OQS_init()
    return lib


def sign_fixture(lib, mechanism, sk, message, context, entropy, sig_size):
    consumed = 0
    requests = []

    @RandomFill
    def supply(destination, count):
        nonlocal consumed
        requests.append(count)
        end = consumed + count
        if end <= len(entropy):
            ct.memmove(destination, entropy[consumed:end], count)
        else:
            # A callback cannot return a Python exception across the C ABI.
            # Initialize the buffer and fail the test immediately after signing.
            ct.memset(destination, 0, count)
        consumed = end

    output = ct.create_string_buffer(sig_size)
    written = ct.c_size_t(sig_size)
    lib.OQS_randombytes_custom_algorithm(supply)
    try:
        status = lib.OQS_SIG_sign_with_ctx_str(mechanism, output, ct.byref(written), message, len(message), context or None, len(context), sk)
    finally:
        if lib.OQS_randombytes_switch_algorithm(b'system') != 0:
            raise RuntimeError('could not restore system RNG in test worker')
    if consumed != len(entropy):
        raise RuntimeError(f'provider RNG requests {requests} do not consume the {len(entropy)} fixture bytes')
    if status != 0 or written.value != sig_size:
        raise RuntimeError(f'signer returned status {status}, length {written.value}')
    return output.raw, requests


def run_profile(profile):
    cases, hashes = read_cases(profile)
    _, provider, _, _, _, sig_size = PROFILES[profile]
    lib = load_library()
    mechanism = lib.OQS_SIG_new(provider.encode('ascii'))
    if not mechanism:
        raise RuntimeError(f'native provider unavailable: {provider}')
    rows = []
    control = None
    try:
        for (group_id, case_id), (sk, message, context, entropy, answer) in sorted(cases.items()):
            got, requests = sign_fixture(lib, mechanism, sk, message, context, entropy, sig_size)
            rows.append({'tgId': group_id, 'tcId': case_id, 'context_bytes': len(context), 'message_bytes': len(message), 'rng_requests': requests, 'match': got == answer, 'actual_sha256': sha(got), 'expected_sha256': sha(answer)})
            if control is None:
                changed = bytes([entropy[0] ^ 1]) + entropy[1:]
                other, _ = sign_fixture(lib, mechanism, sk, message, context, changed, sig_size)
                control = {'tgId': group_id, 'tcId': case_id, 'changed_randomness_changed_bytes': other != got}
    finally:
        lib.OQS_SIG_free(mechanism)
    passed = sum(row['match'] for row in rows)
    result = {'provider': provider, 'liboqs': lib.OQS_version().decode(), 'revision': REV, **hashes, 'selected_cases': len(rows), 'exact_matches': passed, 'signature_bytes': sig_size, 'control': control, 'cases': rows}
    print(json.dumps(result, sort_keys=True), flush=True)
    return passed == len(rows) and control['changed_randomness_changed_bytes']


def main():
    if len(sys.argv) == 3 and sys.argv[1] == '--profile' and sys.argv[2] in PROFILES:
        return 0 if run_profile(sys.argv[2]) else 1
    if len(sys.argv) != 1:
        raise SystemExit('usage: python3 acvp_randomized_signer_replay.py')
    results = {}
    for profile in PROFILES:
        worker = subprocess.run([sys.executable, str(Path(__file__).resolve()), '--profile', profile], check=False)
        results[profile] = worker.returncode
    print(json.dumps({'nist_revision': REV, 'worker_exit_codes': results}, sort_keys=True), flush=True)
    return int(any(results.values()))


if __name__ == '__main__':
    sys.exit(main())
