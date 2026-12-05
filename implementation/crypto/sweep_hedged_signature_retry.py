"""Exercise a compact retry receipt for pure ML-DSA-44 on disposable host keys.

One worker handles exactly one approval. Its liboqs randomness hook is process-wide.
The approved digest is a fixture. The frozen R5 transaction and fee rules are upstream.
"""
import ctypes as C
import ctypes.util
import hashlib
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile


ALGORITHM = b'ML-DSA-44'
PK_BYTES, SK_BYTES, SIG_BYTES = 1312, 2560, 2420
RANDOM = C.CFUNCTYPE(None, C.c_void_p, C.c_size_t)
MESSAGE = hashlib.sha256(b'Sitoshi R5 hedged retry fixture').digest()
CRASH = {'before_commit': 81, 'after_commit': 82, 'after_release': 83}


def digest(data):
    return hashlib.sha256(data).digest()


class Native:
    def __init__(self):
        self.lib = C.CDLL(ctypes.util.find_library('oqs') or 'liboqs.so')
        ptr, size = C.c_void_p, C.c_size_t
        bindings = {
            'OQS_init': ([], None),
            'OQS_version': ([], C.c_char_p),
            'OQS_SIG_new': ([C.c_char_p], ptr),
            'OQS_SIG_free': ([ptr], None),
            'OQS_SIG_keypair': ([ptr, ptr, ptr], C.c_int),
            'OQS_SIG_sign': ([ptr, ptr, C.POINTER(size), ptr, size, ptr], C.c_int),
            'OQS_SIG_verify': ([ptr, ptr, size, ptr, size, ptr], C.c_int),
            'OQS_randombytes_custom_algorithm': ([RANDOM], None),
        }
        for name, (args, result) in bindings.items():
            function = getattr(self.lib, name)
            function.argtypes, function.restype = args, result
        self.lib.OQS_init()
        self.handle = self.lib.OQS_SIG_new(ALGORITHM)
        if not self.handle:
            raise RuntimeError('ML-DSA-44 unavailable')

    def close(self):
        self.lib.OQS_SIG_free(self.handle)

    def keypair(self):
        pk, sk = C.create_string_buffer(PK_BYTES), C.create_string_buffer(SK_BYTES)
        if self.lib.OQS_SIG_keypair(self.handle, pk, sk) != 0:
            raise RuntimeError('key generation failed')
        return pk.raw, sk.raw

    def sign(self, sk, message, coins):
        if len(sk) != SK_BYTES or len(coins) != 32:
            raise ValueError('invalid signing material')
        calls = []

        @RANDOM
        def provide(output, count):
            if count != len(coins) or calls:
                os._exit(74)
            calls.append(count)
            C.memmove(output, coins, count)

        self.random_hook = provide
        self.lib.OQS_randombytes_custom_algorithm(self.random_hook)
        signature = C.create_string_buffer(SIG_BYTES)
        length = C.c_size_t()
        result = self.lib.OQS_SIG_sign(self.handle, signature, C.byref(length), message, len(message), sk)
        if result != 0 or length.value != SIG_BYTES or calls != [32]:
            raise RuntimeError('provider failed the single-randomizer signing contract')
        return signature.raw

    def valid(self, pk, message, signature):
        return (len(pk) == PK_BYTES and len(signature) == SIG_BYTES and
                self.lib.OQS_SIG_verify(self.handle, message, len(message), signature, len(signature), pk) == 0)


def worker(root, slot, mode, message):
    pk = (root / 'public').read_bytes()
    sk = (root / 'secret').read_bytes()
    if len(message) != 32 or len(pk) != PK_BYTES:
        raise ValueError('bad approval fixture')
    intent = digest(b'Sitoshi/R5/retry/v1\x00pure-ML-DSA-44\x00' + pk + message)
    native = Native()
    db = sqlite3.connect(root / 'receipts.db', isolation_level=None, timeout=30)
    try:
        db.execute('PRAGMA synchronous=FULL')
        db.execute('BEGIN IMMEDIATE')
        row = db.execute('SELECT intent, coins, fingerprint FROM receipts WHERE slot=?', (slot,)).fetchone()
        if row is not None and row[0] != intent:
            return 71
        coins = os.urandom(32) if row is None else row[1]
        signature = native.sign(sk, message, coins)
        if not native.valid(pk, message, signature):
            raise RuntimeError('signature failed native verification')
        fingerprint = digest(signature)
        if row is None:
            db.execute('INSERT INTO receipts VALUES (?,?,?,?)', (slot, intent, coins, fingerprint))
        elif fingerprint != row[2]:
            return 72
        if mode == 'before_commit':
            os._exit(CRASH[mode])
        db.commit()
        if mode == 'after_commit':
            os._exit(CRASH[mode])
        sys.stdout.buffer.write(signature)
        sys.stdout.buffer.flush()
        if mode == 'after_release':
            os._exit(CRASH[mode])
        return 0
    finally:
        db.close()
        native.close()


def command(root, slot, mode='normal', message=MESSAGE):
    return [sys.executable, str(Path(__file__).resolve()), 'worker', str(root), slot, mode, message.hex()]


def result(process, expected):
    output, error = process.communicate(timeout=45)
    if process.returncode != expected:
        raise RuntimeError(f'worker exit {process.returncode}, expected {expected}: {error.decode(errors="replace")}')
    return output


def run(root, slot, mode='normal', message=MESSAGE, expected=0):
    process = subprocess.Popen(command(root, slot, mode, message), stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    return result(process, expected)


def trial(root):
    native = Native()
    try:
        pk, sk = native.keypair()
        (root / 'public').write_bytes(pk)
        (root / 'secret').write_bytes(sk)
        db = sqlite3.connect(root / 'receipts.db', isolation_level=None)
        try:
            db.execute('CREATE TABLE receipts(slot TEXT PRIMARY KEY, intent BLOB NOT NULL, coins BLOB NOT NULL, fingerprint BLOB NOT NULL)')
            outcomes = {}
            for point, exit_code in CRASH.items():
                first = run(root, point, point, expected=exit_code)
                row = db.execute('SELECT fingerprint FROM receipts WHERE slot=?', (point,)).fetchone()
                assert (row is None) == (point == 'before_commit')
                assert bool(first) == (point == 'after_release')
                retry = run(root, point)
                assert native.valid(pk, MESSAGE, retry) and not native.valid(pk, digest(MESSAGE), retry)
                if row is not None:
                    assert digest(retry) == row[0]
                if first:
                    assert retry == first
                assert run(root, point) == retry
                outcomes[point] = {'bytes_seen_before_restart': len(first), 'receipt_survived': row is not None,
                                   'retry_verified': True, 'second_retry_identical': True}

            processes = [subprocess.Popen(command(root, 'concurrent'), stdout=subprocess.PIPE, stderr=subprocess.PIPE) for _ in range(2)]
            left, right = [result(process, 0) for process in processes]
            assert left == right and native.valid(pk, MESSAGE, left)
            assert db.execute('SELECT count(*) FROM receipts WHERE slot=?', ('concurrent',)).fetchone() == (1,)
            assert run(root, 'concurrent', message=digest(MESSAGE), expected=71) == b''
            coins, fingerprint = db.execute('SELECT coins, fingerprint FROM receipts WHERE slot=?', ('concurrent',)).fetchone()
            changed_coins = bytes([coins[0] ^ 1]) + coins[1:]
            db.execute('UPDATE receipts SET coins=? WHERE slot=?', (changed_coins, 'concurrent'))
            assert run(root, 'concurrent', expected=72) == b''
            changed_hash = bytes([fingerprint[0] ^ 1]) + fingerprint[1:]
            db.execute('UPDATE receipts SET coins=?, fingerprint=? WHERE slot=?', (coins, changed_hash, 'concurrent'))
            assert run(root, 'concurrent', expected=72) == b''
            return {'schema': 'sitoshi/r5-hedged-retry/1', 'liboqs': native.lib.OQS_version().decode(),
                    'crash_points': outcomes, 'concurrent_replies_identical': True,
                    'zero_output_refusals': ['changed approved digest', 'changed coins', 'changed signature hash'],
                    'signature_bytes': len(left), 'retry_material_bytes': len(coins) + len(fingerprint),
                    'intent_commitment_bytes': len(digest(MESSAGE)),
                    'scope': 'One host provider, synthetic approved digest, trusted local receipt store and abrupt process exit. Field lengths exclude database overhead. Whole-store rollback, device power loss, firmware upgrades and fee authorization require separate evidence.'}
        finally:
            db.close()
    finally:
        native.close()


if __name__ == '__main__':
    if sys.argv[1:2] == ['worker']:
        raise SystemExit(worker(Path(sys.argv[2]), sys.argv[3], sys.argv[4], bytes.fromhex(sys.argv[5])))
    with tempfile.TemporaryDirectory(prefix='sitoshi-r5-retry-') as directory:
        print(json.dumps(trial(Path(directory)), sort_keys=True))
