"""Measure exact signature recovery after restarting a software signer with its test key."""
import json
import re
import shutil
import subprocess
import sys
import tempfile
from contextlib import ExitStack
from hashlib import sha256
from pathlib import Path


SLH = 'SLH-DSA-SHA2-128s'
PROFILES = ('ML-DSA-44', 'Falcon-512', 'Falcon-padded-512', SLH)
FIXED_WIDTH = {'ML-DSA-44': 2420, 'Falcon-padded-512': 666, SLH: 7856}
MESSAGES = tuple(sha256(f'Sitoshi/archive-restart/v1/payment/{i}'.encode()).digest() for i in range(4))
RETRIES = 3
MARKER = 'SITOSHI_SIGNATURE_BATCH '
VERIFY_CMD = 'python3 implementation/crypto/pq_wallet_restart_exact_signature.py'


def native(args, *, check=True):
    proc = subprocess.run(args, capture_output=True)
    if check and proc.returncode:
        raise RuntimeError(f'{args[0]} failed ({proc.returncode}): {proc.stderr.decode(errors="replace").strip()}')
    return proc


def select_provider(profile, enabled):
    if profile in enabled:
        return 'liboqs', profile
    if profile == SLH:
        # Match only the pure FIPS 205 name, allowing provider spelling differences.
        pure = ('slhdsasha2128s', 'slhdsapuresha2128s', 'slhdsasha2128spure')
        for name in sorted(enabled):
            if re.sub('[^a-z0-9]', '', name.lower()) in pure:
                return 'liboqs', name
        if shutil.which('openssl'):
            return 'openssl', SLH
    candidates = sorted(name for name in enabled if 'slh' in name.lower() or 'falcon' in name.lower() or 'ml-dsa' in name.lower())
    raise RuntimeError(f'No provider for {profile}. Relevant enabled liboqs mechanisms: {candidates}')


def openssl_sign(key, message_file):
    return native(['openssl', 'pkeyutl', '-sign', '-rawin', '-inkey', str(key), '-in', str(message_file)]).stdout


def sign_batch(backend, mechanism, directory):
    key = directory / 'signing.key'
    if backend == 'liboqs':
        import oqs
        with oqs.Signature(mechanism, secret_key=key.read_bytes()) as signer:
            return [signer.sign(message) for message in MESSAGES]
    return [openssl_sign(key, directory / f'message-{i}') for i in range(len(MESSAGES))]


def worker_batch(backend, mechanism, directory):
    proc = native([sys.executable, str(Path(__file__).resolve()), '--sign', backend, mechanism, str(directory)])
    lines = [line[len(MARKER):] for line in proc.stdout.decode().splitlines() if line.startswith(MARKER)]
    if len(lines) != 1:
        raise RuntimeError('Signer did not return one framed batch')
    rows = [bytes.fromhex(row) for row in json.loads(lines[0])]
    if len(rows) != len(MESSAGES) or any(not row for row in rows):
        raise RuntimeError('Incomplete signature batch')
    return rows


def setup_verifier(backend, mechanism, directory, stack):
    if backend == 'liboqs':
        import oqs
        with oqs.Signature(mechanism) as signer, oqs.Signature(mechanism) as other:
            enrolled = signer.generate_keypair()
            other_pub = other.generate_keypair()
            (directory / 'signing.key').write_bytes(signer.export_secret_key())
        if enrolled == other_pub:
            raise RuntimeError('Control key equals enrolled key')
        verifier = stack.enter_context(oqs.Signature(mechanism))

        def verify(i, signature, wrong_key=False):
            return verifier.verify(MESSAGES[i], signature, other_pub if wrong_key else enrolled)
        return verify

    for stem in ('signing', 'other'):
        key = directory / f'{stem}.key'
        native(['openssl', 'genpkey', '-algorithm', mechanism, '-out', str(key)])
        native(['openssl', 'pkey', '-in', str(key), '-pubout', '-out', str(directory / f'{stem}.pub')])
    if (directory / 'signing.pub').read_bytes() == (directory / 'other.pub').read_bytes():
        raise RuntimeError('Control key equals enrolled key')
    for i, message in enumerate(MESSAGES):
        (directory / f'message-{i}').write_bytes(message)

    def verify(i, signature, wrong_key=False):
        public = directory / ('other.pub' if wrong_key else 'signing.pub')
        with tempfile.NamedTemporaryFile(dir=directory) as buf:
            buf.write(signature)
            buf.flush()
            result = native(['openssl', 'pkeyutl', '-verify', '-rawin', '-pubin', '-inkey', str(public), '-in', str(directory / f'message-{i}'), '-sigfile', buf.name], check=False)
        if result.returncode == 0:
            return True
        if result.returncode == 1 and b'signature verification failure' in (result.stdout + result.stderr).lower():
            return False
        raise RuntimeError(f'OpenSSL verification error: {result.stderr.decode(errors="replace")}')
    return verify


def run_profile(profile, enabled):
    backend, mechanism = select_provider(profile, enabled)
    with tempfile.TemporaryDirectory(prefix='sitoshi-restart-') as tmp, ExitStack() as stack:
        directory = Path(tmp)
        verify = setup_verifier(backend, mechanism, directory, stack)
        originals = []
        exact = [0] * len(MESSAGES)
        distinct = [set() for _ in MESSAGES]
        widths = set()
        verified = wrong_key_rejected = wrong_message_rejected = 0
        for attempt in range(RETRIES + 1):
            batch = worker_batch(backend, mechanism, directory)
            for i, signature in enumerate(batch):
                if profile in FIXED_WIDTH and len(signature) != FIXED_WIDTH[profile]:
                    raise ValueError(f'{profile} returned unexpected width {len(signature)}')
                if not verify(i, signature):
                    raise ValueError(f'{profile} failed enrolled-key verification at batch {attempt}, message {i}')
                verified += 1
                if verify(i, signature, wrong_key=True):
                    raise ValueError(f'{profile} accepted the wrong key')
                wrong_key_rejected += 1
                if verify((i + 1) % len(MESSAGES), signature):
                    raise ValueError(f'{profile} accepted the wrong message')
                wrong_message_rejected += 1
                if attempt:
                    exact[i] += int(signature == originals[i])
                distinct[i].add(signature)
                widths.add(len(signature))
            if attempt == 0:
                originals = batch
        return {'profile': profile, 'backend': backend, 'mechanism': mechanism,
                'batches_including_original': RETRIES + 1, 'messages': len(MESSAGES),
                'enrolled_key_verified_including_originals': verified,
                'wrong_key_rejections': wrong_key_rejected, 'wrong_message_rejections': wrong_message_rejected,
                'restart_comparisons': RETRIES * len(MESSAGES), 'exact_matches': sum(exact),
                'exact_matches_by_message': exact, 'distinct_signatures_by_message': [len(s) for s in distinct],
                'signature_widths_bytes': sorted(widths)}


def main():
    import oqs
    enabled = tuple(oqs.get_enabled_sig_mechanisms())
    versions = {'liboqs': oqs.oqs_version() if callable(getattr(oqs, 'oqs_version', None)) else 'unreported'}
    if shutil.which('openssl'):
        versions['openssl'] = native(['openssl', 'version']).stdout.decode().strip()
    results = []
    errors = {}
    for profile in PROFILES:
        try:
            results.append(run_profile(profile, enabled))
            print(json.dumps(results[-1], sort_keys=True), flush=True)
        except Exception as exc:
            errors[profile] = f'{type(exc).__name__}: {exc}'
    print(json.dumps({'schema': 'sitoshi/pq-wallet-restart-exact-signature/1', 'verify_cmd': VERIFY_CMD,
                      'result': 'INCOMPLETE' if errors else 'PASS', 'provider_versions': versions,
                      'profiles': results, 'errors': errors,
                      'scope': 'Fresh software keys and provider-default randomness. Each baseline and retry starts a new Python interpreter. An exact match compares the complete signature bytes for that key and message. Observed matches describe these trials only.'}, sort_keys=True))
    return int(bool(errors))


if __name__ == '__main__':
    if len(sys.argv) == 5 and sys.argv[1] == '--sign':
        signatures = sign_batch(sys.argv[2], sys.argv[3], Path(sys.argv[4]))
        print(MARKER + json.dumps([signature.hex() for signature in signatures]))
    else:
        raise SystemExit(main())
