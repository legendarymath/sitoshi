"""Measure Python liboqs signing and verification through the existing sweep fixtures.

Each replay starts in a fresh interpreter. A match means that the fixture passed
exactly the returned signature, message and context to a monitored verifier.
The report distinguishes the provider's decision from the fixture's exit status.
"""

import contextlib
import hashlib
import inspect
import io
import json
from pathlib import Path
import runpy
import subprocess
import sys
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[2]
TARGETS = (
    'implementation/crypto/tree_opened_mldsa_sweep.py',
    'specs/drafts/sit_bip_0102_r5_frozen_gate.py',
    'implementation/crypto/distinct_schnorr_shared_mldsa.py',
    'specs/drafts/sit_bip_0103_r2_sealed_ledger.py',
)
MODES = ('baseline', 'refused', 'damaged')


class SigningRefused(RuntimeError):
    pass


def algorithm(provider):
    value = getattr(provider, 'alg_name', None) or provider.details['name']
    return value.decode() if isinstance(value, bytes) else str(value)


def callsite():
    frame = sys._getframe(1)
    while frame is not None:
        path = Path(frame.f_code.co_filename)
        if path.is_absolute() and path.is_relative_to(ROOT) and path != Path(__file__).resolve():
            return f'{path.relative_to(ROOT).as_posix()}:{frame.f_lineno}'
        frame = frame.f_back
    return 'outside repository fixture'


def identity(message, context, signature):
    # Fixed-width digests keep the three byte strings unambiguous.
    return tuple(hashlib.sha256(bytes(part)).digest() for part in (message, context, signature))


class Trace:
    def __init__(self, mode):
        self.mode = mode
        self.returned = set()
        self.calls = {}
        self.depth = 0

    def count(self, event, site):
        key = (event, site)
        self.calls[key] = self.calls.get(key, 0) + 1

    def wrap(self, original, signing):
        parameters = inspect.signature(original)

        def observed(provider, *args, **kwargs):
            if self.depth or algorithm(provider) != 'ML-DSA-44':
                return original(provider, *args, **kwargs)
            bound = parameters.bind(provider, *args, **kwargs)
            bound.apply_defaults()
            fields = bound.arguments
            message = fields['message']
            context = fields.get('context', fields.get('context_string', fields.get('ctx_str', b''))) or b''
            # Fail visibly if a future wrapper adds a parameter we do not decode.
            known = {'self', 'message', 'signature', 'public_key', 'context', 'context_string', 'ctx_str'}
            if set(fields) - known:
                raise RuntimeError(f'Unrecognized liboqs parameters: {tuple(fields)}')
            site = callsite()
            if signing and self.mode == 'refused':
                self.count('sign_refused', site)
                raise SigningRefused('test provider declined ML-DSA-44 signing')
            self.depth += 1
            try:
                if signing:
                    signature = bytes(original(provider, *args, **kwargs))
                    if self.mode == 'damaged':
                        signature = bytes([signature[0] ^ 1]) + signature[1:]
                    self.returned.add(identity(message, context, signature))
                    self.count('sign_returned', site)
                    return signature
                matched = identity(message, context, fields['signature']) in self.returned
                label = 'returned_bytes' if matched else 'other_bytes'
                try:
                    valid = original(provider, *args, **kwargs)
                except Exception:
                    self.count(label + '_verify_exception', site)
                    raise
                self.count(label + ('_accepted' if valid else '_rejected'), site)
                return valid
            finally:
                self.depth -= 1

        return observed

    def install(self, stack, signature_type):
        for name in ('sign', 'verify', 'sign_with_ctx_str', 'verify_with_ctx_str'):
            original = getattr(signature_type, name, None)
            if original is not None:
                stack.enter_context(patch.object(signature_type, name, self.wrap(original, name.startswith('sign'))))

    def events(self):
        return [{'event': event, 'site': site, 'count': count}
                for (event, site), count in sorted(self.calls.items())]


def self_check(signature_type, mode):
    trace = Trace(mode)
    message = b'Sitoshi sweep signature coverage control'
    with contextlib.ExitStack() as stack:
        trace.install(stack, signature_type)
        with signature_type('ML-DSA-44') as signer, signature_type('ML-DSA-44') as verifier:
            public = signer.generate_keypair()
            try:
                signature = signer.sign(message)
            except SigningRefused:
                assert mode == 'refused'
            else:
                assert mode != 'refused'
                assert bool(verifier.verify(message, signature, public)) == (mode == 'baseline')
    actual = {event for event, _ in trace.calls}
    expected = {'refused': {'sign_refused'}, 'baseline': {'sign_returned', 'returned_bytes_accepted'},
                'damaged': {'sign_returned', 'returned_bytes_rejected'}}
    assert actual == expected[mode], (actual, mode)


def worker(relative, mode):
    import oqs

    self_check(oqs.Signature, mode)
    path = ROOT / relative
    trace = Trace(mode)
    outcome = 'completed'
    detail = ''
    sys.argv = [str(path)]
    sys.path[:0] = [str(path.parent), str(ROOT)]
    captured = io.StringIO()
    with contextlib.ExitStack() as stack:
        trace.install(stack, oqs.Signature)
        stack.enter_context(contextlib.redirect_stdout(captured))
        try:
            runpy.run_path(str(path), run_name='__main__')
        except SystemExit as exc:
            if exc.code not in (None, 0):
                outcome, detail = 'nonzero_exit', str(exc.code)[:200]
        except Exception as exc:
            outcome, detail = type(exc).__name__, str(exc)[:200]
    return {'target': relative, 'mode': mode, 'outcome': outcome, 'detail': detail,
            'source_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
            'events': trace.events()}


def main():
    if not __debug__:
        raise RuntimeError('Replay requires Python assertions enabled')
    if len(sys.argv) == 4 and sys.argv[1] == '--worker':
        relative, mode = sys.argv[2:]
        if relative not in TARGETS or mode not in MODES:
            raise ValueError('unknown target or condition')
        print('SWEEP_RESULT ' + json.dumps(worker(relative, mode), sort_keys=True))
        return
    rows = []
    for relative in TARGETS:
        for mode in MODES:
            command = [sys.executable, str(Path(__file__).resolve()), '--worker', relative, mode]
            proc = subprocess.run(command, cwd=ROOT, text=True, capture_output=True, timeout=90)
            records = [line.removeprefix('SWEEP_RESULT ') for line in proc.stdout.splitlines()
                       if line.startswith('SWEEP_RESULT ')]
            if proc.returncode or len(records) != 1:
                raise RuntimeError(f'{relative} {mode}: worker failed: {proc.stderr[-1500:]}')
            row = json.loads(records[0])
            rows.append(row)
            if mode == 'baseline' and row['outcome'] != 'completed':
                raise RuntimeError(f'Baseline failed before comparison: {row}')
            if mode != 'baseline':
                baseline = next(r for r in rows if r['target'] == relative and r['mode'] == 'baseline')
                if row['source_sha256'] != baseline['source_sha256']:
                    raise RuntimeError(f'Fixture changed during replay: {relative}')
    print(json.dumps({'schema': 'sitoshi/sweep-spend-signature-coverage/1', 'rows': rows,
                      'scope': 'Python oqs.Signature ML-DSA-44 calls in the fixture process. A zero count leaves native providers and subprocesses unobserved. Matching bytes do not identify a checkpoint or spend without inspecting the reported call site. Fixture completion does not establish authorization of a transaction or ordering of fee review.'}, sort_keys=True))


if __name__ == '__main__':
    main()
