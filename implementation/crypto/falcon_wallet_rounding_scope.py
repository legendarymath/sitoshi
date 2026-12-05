"""Check the rounding-mode contract at the liboqs-python wallet boundary."""
import ctypes
import hashlib
import json
import os
import platform
import shlex
import subprocess
import sys
import tempfile
from pathlib import Path

ALGORITHMS = ('Falcon-512', 'Falcon-padded-512')
MODES = ('nearest', 'downward', 'upward', 'toward_zero')
MESSAGES = tuple(hashlib.sha256(b'Sitoshi/Falcon/wallet-rounding/' + bytes([i])).digest() for i in range(2))
VERIFY_CMD = 'python3 implementation/crypto/falcon_wallet_rounding_scope.py'
# Obtain the platform's constants from fenv.h. The Python-visible indices are ours.
SHIM = '''#include <fenv.h>
static const int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
int wallet_get_round(void) {
    int current = fegetround();
    for (int i = 0; i < 4; ++i) if (current == modes[i]) return i;
    return -1;
}
int wallet_set_round(int index) {
    if (index < 0 || index >= 4) return -1;
    return fesetround(modes[index]);
}
'''


def load_shim(path):
    env = ctypes.CDLL(str(path))
    env.wallet_get_round.argtypes = []
    env.wallet_get_round.restype = ctypes.c_int
    env.wallet_set_round.argtypes = [ctypes.c_int]
    env.wallet_set_round.restype = ctypes.c_int
    return env


def set_mode(env, mode):
    if env.wallet_set_round(mode) != 0 or env.wallet_get_round() != mode:
        raise RuntimeError(f'Could not establish rounding mode {mode}')


def in_nearest(env, operation):
    caller = env.wallet_get_round()
    if caller not in range(len(MODES)):
        raise RuntimeError('Unknown caller rounding mode')
    try:
        set_mode(env, 0)
        return operation()
    finally:
        set_mode(env, caller)


def worker(shim_path, algorithm, mode, guarded, output=None):
    import oqs

    env = load_shim(shim_path)
    set_mode(env, 0)
    secrets = json.load(sys.stdin)
    records = []
    cleanup_checked = False
    if guarded:
        class FixtureException(Exception):
            pass

        def interrupt_signing():
            if env.wallet_get_round() != 0:
                raise RuntimeError('Exception fixture entered in wrong mode')
            raise FixtureException()

        set_mode(env, mode)
        try:
            in_nearest(env, interrupt_signing)
        except FixtureException:
            cleanup_checked = env.wallet_get_round() == mode
        set_mode(env, 0)
        if not cleanup_checked:
            raise RuntimeError('Exception path lost caller mode')

    for key_index, secret in enumerate(secrets):
        with oqs.Signature(algorithm, secret_key=bytes.fromhex(secret)) as signer:
            for message_index, message in enumerate(MESSAGES):
                record = {'key': key_index, 'message': message_index}

                def sign():
                    record['entry'] = env.wallet_get_round()
                    try:
                        return signer.sign(message)
                    finally:
                        record['provider_return'] = env.wallet_get_round()

                set_mode(env, mode)
                try:
                    signature = in_nearest(env, sign) if guarded else sign()
                    record['signature'] = signature.hex()
                except RuntimeError as exc:
                    record['error'] = str(exc)
                finally:
                    record['wallet_return'] = env.wallet_get_round()
                    set_mode(env, 0)
                records.append(record)
    print(json.dumps({'records': records, 'exception_cleanup_checked': cleanup_checked}), file=output)


def check_group(shim, algorithm, mode, guarded, public_keys, secret_keys):
    import oqs

    group = {'algorithm': algorithm, 'caller_mode': MODES[mode], 'path': 'scoped_nearest' if guarded else 'direct'}
    command = [sys.executable, str(Path(__file__).resolve()), '--worker', str(shim), algorithm, str(mode), str(int(guarded))]
    try:
        child = subprocess.run(command, input=json.dumps(secret_keys), text=True, capture_output=True, timeout=15)
    except subprocess.TimeoutExpired:
        return dict(group, outcome='inconclusive_worker_deadline', deadline_seconds=15)
    if child.returncode:
        return dict(group, outcome='inconclusive_worker_exit', exit_code=child.returncode, diagnostic=child.stderr[-1200:])
    try:
        result = json.loads(child.stdout)
    except json.JSONDecodeError as exc:
        raise RuntimeError(
            f'Invalid worker JSON for {group} ({len(child.stdout)} characters). '
            f'Worker stderr: {child.stderr[-1200:]}'
        ) from exc
    records = result['records']
    expected = {(k, m) for k in range(len(public_keys)) for m in range(len(MESSAGES))}
    if len(records) != len(expected) or {(r['key'], r['message']) for r in records} != expected:
        raise RuntimeError('Worker returned an incomplete or duplicated fixture')
    if result['exception_cleanup_checked'] != guarded:
        raise RuntimeError('Missing or unexpected exception cleanup control')
    with oqs.Signature(algorithm) as verifier:
        size_limit = verifier.details['length_signature']
        for record in records:
            if record['entry'] != (0 if guarded else mode):
                raise RuntimeError('Wrong rounding mode at signing entry')
            record['caller_mode_preserved'] = record['wallet_return'] == mode
            encoded = record.pop('signature', None)
            if encoded is None:
                record['valid'] = False
                continue
            signature = bytes.fromhex(encoded)
            index = record['message']
            public = public_keys[record['key']]
            record['signature_B'] = len(signature)
            record['framing_ok'] = len(signature) == size_limit if algorithm == 'Falcon-padded-512' else 0 < len(signature) <= size_limit
            record['intended_message_accepted'] = bool(verifier.verify(MESSAGES[index], signature, public))
            record['other_message_rejected'] = not verifier.verify(MESSAGES[1 - index], signature, public)
            record['valid'] = all(record[k] for k in ('framing_ok', 'intended_message_accepted', 'other_message_rejected'))
    return dict(group, outcome='observed', exception_cleanup_checked=guarded, records=records)


def run(output=None):
    import oqs

    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        source = directory / 'rounding.c'
        shim = directory / 'rounding.so'
        source.write_text(SHIM, encoding='ascii')
        compiler = shlex.split(os.environ.get('CC') or 'cc')
        subprocess.run([*compiler, '-std=c11', '-O2', '-fPIC', '-shared', str(source), '-o', str(shim), '-lm'], check=True)
        env = load_shim(shim)
        set_mode(env, 0)
        public_keys, secret_keys = [], []
        for _ in range(2):
            with oqs.Signature('Falcon-padded-512') as generator:
                public_keys.append(generator.generate_keypair())
                secret_keys.append(generator.export_secret_key().hex())
        groups = []
        for algorithm in ALGORITHMS:
            for mode in range(len(MODES)):
                for guarded in (False, True):
                    set_mode(env, 0)
                    groups.append(check_group(shim, algorithm, mode, guarded, public_keys, secret_keys))
                    if env.wallet_get_round() != 0:
                        raise RuntimeError('Parent verifier lost its reference rounding mode')
    observed = [g for g in groups if g['outcome'] == 'observed']
    controls = [g for g in groups if g['caller_mode'] == 'nearest' or g['path'] == 'scoped_nearest']
    controls_pass = all(g['outcome'] == 'observed' and all(r['valid'] and r['caller_mode_preserved'] for r in g['records']) for g in controls)
    complete = len(observed) == len(groups)
    report = {
        'schema': 'sitoshi/falcon-wallet-rounding/1',
        'machine': platform.machine(),
        'liboqs': getattr(oqs, 'oqs_version', lambda: 'unknown')(),
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'verify_cmd': VERIFY_CMD,
        'controls_pass': controls_pass,
        'complete': complete,
        'groups': groups,
        'scope': 'Fresh host keys shared across both encodings. Verification runs in a separate process from signing with round-to-nearest. Direct non-nearest outcomes are observations. The wrapper preserves rounding direction on this thread. Exception masks, accrued flags, internal arithmetic, timing leakage, device firmware and FN-DSA conformance require separate evidence.'
    }
    print(json.dumps(report, sort_keys=True), file=output)
    return 0 if controls_pass and complete else 1


def main():
    # Keep the original stdout exclusively for JSON. Redirect the descriptor
    # before importing oqs and through shutdown to catch buffered native output.
    stdout_fd = sys.stdout.fileno()
    with os.fdopen(os.dup(stdout_fd), 'w', encoding='utf-8') as output:
        os.dup2(sys.stderr.fileno(), stdout_fd)
        if sys.argv[1:2] == ['--worker']:
            worker(sys.argv[2], sys.argv[3], int(sys.argv[4]), bool(int(sys.argv[5])), output)
            return 0
        return run(output)


if __name__ == '__main__':
    raise SystemExit(main())
