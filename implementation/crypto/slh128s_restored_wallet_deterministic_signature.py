"""Check deterministic SLH-DSA-SHA2-128s signing through the installed liboqs.

FIPS 205 uses PK.seed as opt_rand for deterministic signing. For the pure
SHA2-128s instance with empty context, PRF_msg is the first 16 bytes of
HMAC-SHA256(SK.prf, opt_rand || 00 || 00 || message). The driver checks this
independently of liboqs and compares complete signatures across fresh processes.
The process-wide callback is test instrumentation confined to one signing call.
All private keys are generated for this test and passed through anonymous pipes.
"""

import ctypes
import hashlib
import hmac
import json
import os
from pathlib import Path
import subprocess
import sys


N = 16
SIG_BYTES = 7856
KEY_COUNT = 4
CALLBACK = ctypes.CFUNCTYPE(None, ctypes.POINTER(ctypes.c_uint8), ctypes.c_size_t)


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def pure_scheme(oqs):
    for name in oqs.get_enabled_sig_mechanisms():
        normalized = name.upper().replace('-', '_')
        if normalized in {'SLH_DSA_PURE_SHA2_128S', 'SLH_DSA_SHA2_128S'}:
            return name
    raise RuntimeError('Pure FIPS 205 SLH-DSA-SHA2-128s is unavailable')


def loaded_library():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and fields[5].startswith('/'):
            path = Path(fields[5])
            if path.name == 'liboqs.so' or path.name.startswith('liboqs.so.'):
                paths.add(path.resolve(strict=True))
    require(len(paths) == 1, 'Expected exactly one mapped liboqs shared object')
    return paths.pop()


def sign_once(oqs):
    fixture = json.load(sys.stdin)
    scheme = pure_scheme(oqs)
    require(scheme == fixture['scheme'], 'Parent and worker selected different schemes')
    secret = bytes.fromhex(fixture['secret'])
    message = bytes.fromhex(fixture['message'])
    optional_input = bytes.fromhex(fixture['optional_input'])
    require(len(secret) == 4 * N and len(message) == 32 and len(optional_input) == N,
            'Malformed test fixture')
    calls = []

    @CALLBACK
    def supply(destination, count):
        if calls or count != N:
            os._exit(73)
        ctypes.memmove(destination, optional_input, N)
        calls.append(count)

    with oqs.Signature(scheme, secret_key=secret) as signer:
        library = ctypes.CDLL(str(loaded_library()))
        install = library.OQS_randombytes_custom_algorithm
        install.argtypes = [CALLBACK]
        install.restype = None
        install(supply)
        signature = signer.sign(message)
    require(calls == [N], 'The signing call did not consume the supplied input exactly once')
    return {'signature': signature.hex(), 'request_bytes': calls}


def fresh_process(scheme, secret, message, optional_input):
    fixture = {'scheme': scheme, 'secret': secret.hex(), 'message': message.hex(),
               'optional_input': optional_input.hex()}
    run = subprocess.run([sys.executable, str(Path(__file__).resolve()), '--sign-once'],
                         input=json.dumps(fixture), text=True, capture_output=True, timeout=25)
    require(run.returncode == 0, f'Signing worker exited {run.returncode}: {run.stderr[-600:]}')
    result = json.loads(run.stdout)
    require(result['request_bytes'] == [N], 'Callback accounting mismatch')
    signature = bytes.fromhex(result['signature'])
    require(len(signature) == SIG_BYTES, 'Unexpected detached signature length')
    return signature


def check_signature(verifier, public, secret, message, optional_input, signature):
    framed_message = b'\x00\x00' + message
    expected_r = hmac.digest(secret[N:2*N], optional_input + framed_message, 'sha256')[:N]
    require(hmac.compare_digest(signature[:N], expected_r), 'Independent PRF_msg mismatch')
    require(verifier.verify(message, signature, public), 'Stock verifier rejected the signature')
    changed_message = bytes([message[0] ^ 1]) + message[1:]
    require(not verifier.verify(changed_message, signature, public), 'Changed digest accepted')


def run_panel(oqs):
    scheme = pure_scheme(oqs)
    rows = []
    seen_keys = set()
    with oqs.Signature(scheme) as verifier:
        for key_index in range(KEY_COUNT):
            with oqs.Signature(scheme) as keygen:
                public = keygen.generate_keypair()
                secret = keygen.export_secret_key()
            require(len(public) == 2*N and len(secret) == 4*N and secret[2*N:] == public,
                    'Unexpected FIPS 205 key layout')
            require(public not in seen_keys, 'Duplicate test key')
            seen_keys.add(public)
            public_seed = public[:N]
            flipped_seed = bytes([public_seed[0] ^ 1]) + public_seed[1:]
            for payment in range(2):
                message = hashlib.sha256(b'Sitoshi/SLH-restore/v1' + public + bytes([payment])).digest()
                first = fresh_process(scheme, secret, message, public_seed)
                restored = fresh_process(scheme, secret, message, public_seed)
                control = fresh_process(scheme, secret, message, flipped_seed)
                require(first == restored, 'Restored signer produced different signature bytes')
                require(first[:N] != control[:N], 'One-bit control did not change R on this fixture')
                check_signature(verifier, public, secret, message, public_seed, first)
                check_signature(verifier, public, secret, message, flipped_seed, control)
                rows.append({'key_index': key_index, 'payment_index': payment,
                             'public_key': public.hex(), 'digest': message.hex(),
                             'restored_signature_sha256': hashlib.sha256(restored).hexdigest(),
                             'deterministic_r': first[:N].hex(), 'control_r': control[:N].hex()})
    path = loaded_library()
    with path.open('rb') as binary:
        library_hash = hashlib.file_digest(binary, 'sha256').hexdigest()
    return {'status': 'PASS', 'scheme': scheme, 'liboqs_sha256': library_hash,
            'restore_pairs': len(rows), 'single_call_signing_processes': len(rows)*3,
            'signature_bytes': SIG_BYTES, 'callback_bytes_per_sign': N, 'rows': rows,
            'scope': 'Fresh synthetic keys, empty context and precomputed payment digests. '
                     'The callback supplies the public seed to emulate deterministic signing. '
                     'The test measures signature reproducibility and stock verification. '
                     'Physical entropy sources, firmware integration, key generation entropy, '
                     'side-channel resistance and full FIPS conformance are outside its scope.'}


def main():
    # Reserve the original stdout for the JSON document. Keep fd 1 pointed at
    # stderr through shutdown so buffered native diagnostics also go there.
    with os.fdopen(os.dup(1), 'w', encoding='utf-8') as response:
        os.dup2(2, 1)
        import oqs

        if sys.argv[1:] == ['--sign-once']:
            result = sign_once(oqs)
        elif not sys.argv[1:]:
            result = run_panel(oqs)
        else:
            raise SystemExit('Unexpected arguments')
        print(json.dumps(result, sort_keys=True), file=response)


if __name__ == '__main__':
    main()
