"""Recover released ML-DSA signature bytes using a trusted public receipt.

The signing child creates disposable test keys and exits. The recovery child
receives public keys, approved digests, independently retained signature hashes
and SQLite backups. Only the parent test oracle retains the original signatures.
This exercises signature transport, not the R5 transaction builder, device flash,
fee approval, or authentication of the external receipt channel.
"""

import hashlib
import json
from pathlib import Path
import sqlite3
import statistics
import subprocess
import sys
import tempfile
import time


ALG = 'ML-DSA-44'
COUNT = 16


def sha(data):
    return hashlib.sha256(data).digest()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def child(mode, request=None):
    result = subprocess.run(
        [sys.executable, str(Path(__file__).resolve()), mode],
        input=json.dumps(request), text=True, capture_output=True, check=False,
    )
    if result.returncode:
        raise RuntimeError(f'{mode} failed: {result.stderr[-2000:]}')
    return json.loads(result.stdout.strip().splitlines()[-1])


def sign_fixture():
    import oqs
    with oqs.Signature(ALG) as signer:
        key = signer.generate_keypair()
        messages = [sha(b'sitoshi/watch-only-backup/fixture/' + i.to_bytes(4, 'big'))
                    for i in range(COUNT)]
        signatures = [signer.sign(message) for message in messages]
        alternate = signer.sign(messages[-1])
        require(all(len(sig) == 2420 for sig in signatures + [alternate]), 'signature size')
        require(alternate != signatures[-1], 'fresh hedged signature control unavailable')
        require(signer.verify(messages[-1], alternate, key), 'invalid alternate control')
        return {'key': key.hex(), 'messages': [m.hex() for m in messages],
                'signatures': [s.hex() for s in signatures], 'alternate': alternate.hex()}


def snapshot(source, path):
    target = sqlite3.connect(path)
    try:
        source.backup(target)
    finally:
        target.close()


def recover(db, verifier, key, message, pinned_signature_hash):
    row = db.execute('SELECT signature FROM releases WHERE digest = ?', (message,)).fetchone()
    if row is None:
        return 'missing', None
    signature = row[0]
    if len(signature) != 2420 or sha(signature) != pinned_signature_hash:
        return 'release identity mismatch', None
    if not verifier.verify(message, signature, key):
        return 'signature invalid for approval', None
    return 'released', signature


def open_backup(path):
    return sqlite3.connect(Path(path).resolve().as_uri() + '?mode=ro', uri=True)


def read_fixture(request):
    import oqs
    key = bytes.fromhex(request['key'])
    messages = list(map(bytes.fromhex, request['messages']))
    pins = list(map(bytes.fromhex, request['pins']))
    results, elapsed = [], []
    with oqs.Signature(ALG) as verifier:
        db = open_backup(request['current'])
        try:
            for message, pin in zip(messages, pins, strict=True):
                start = time.perf_counter_ns()
                status, value = recover(db, verifier, key, message, pin)
                elapsed.append(time.perf_counter_ns() - start)
                require(status == 'released', status)
                results.append(value.hex())
        finally:
            db.close()
        refusals = {}
        for label, expected in [('stale', 'missing'), ('alternate', 'release identity mismatch'),
                                ('misfiled', 'signature invalid for approval')]:
            db = open_backup(request[label])
            try:
                # Give the misfiled control its matching byte hash. Only the
                # independent verification against the approved digest can stop it.
                pin = pins[0] if label == 'misfiled' else pins[-1]
                status, value = recover(db, verifier, key, messages[-1], pin)
                require((status, value) == (expected, None), label)
                refusals[label] = status
            finally:
                db.close()
    return {'signatures': results, 'refusals': refusals, 'elapsed_ns': elapsed}


def run():
    fixture = child('sign')
    messages = list(map(bytes.fromhex, fixture['messages']))
    signatures = list(map(bytes.fromhex, fixture['signatures']))
    with tempfile.TemporaryDirectory() as folder:
        paths = {name: str(Path(folder, name + '.sqlite'))
                 for name in ('current', 'stale', 'alternate', 'misfiled')}
        db = sqlite3.connect(Path(folder, 'writer.sqlite'))
        try:
            require(db.execute('PRAGMA journal_mode=WAL').fetchone()[0] == 'wal', 'WAL unavailable')
            db.execute('PRAGMA synchronous=FULL')
            db.execute('CREATE TABLE releases (digest BLOB PRIMARY KEY, signature BLOB NOT NULL) WITHOUT ROWID')
            with db:
                db.executemany('INSERT INTO releases VALUES (?, ?)', zip(messages[:-1], signatures[:-1]))
            snapshot(db, paths['stale'])
            with db:
                db.execute('INSERT INTO releases VALUES (?, ?)', (messages[-1], signatures[-1]))
            snapshot(db, paths['current'])
            for label, different_bytes in [('alternate', bytes.fromhex(fixture['alternate'])),
                                           ('misfiled', signatures[0])]:
                with db:
                    db.execute('UPDATE releases SET signature=? WHERE digest=?', (different_bytes, messages[-1]))
                snapshot(db, paths[label])
        finally:
            db.close()
        # Neither the signing process nor the writer connection is alive here.
        request = dict(paths, key=fixture['key'], messages=fixture['messages'],
                       pins=[sha(sig).hex() for sig in signatures])
        report = child('read', request)
        require(report['signatures'] == fixture['signatures'], 'restored bytes differ')
        return {'schema': 'sitoshi/watch-only-signature-backup/1', 'algorithm': ALG,
                'identical_recoveries': len(signatures), 'signature_bytes': len(signatures[0]),
                'current_backup_file_bytes': Path(paths['current']).stat().st_size,
                'stale_backup_file_bytes': Path(paths['stale']).stat().st_size,
                'approved_digest_bytes': len(messages[0]), 'external_signature_hash_bytes': 32,
                'recovery_ns': report['elapsed_ns'],
                'median_recovery_ns': statistics.median(report['elapsed_ns']),
                'refusals': report['refusals'], 'sqlite_version': sqlite3.sqlite_version,
                'scope': 'Host SQLite backup, public ML-DSA verification, synthetic approved digests. Timing includes lookup, hash and verification in an open connection. A separately trusted receipt selects the exact release. Fee review, full witness reconstruction and physical power loss are outside this trial.'}


if __name__ == '__main__':
    if sys.argv[1:] == ['sign']:
        output = sign_fixture()
    elif sys.argv[1:] == ['read']:
        output = read_fixture(json.load(sys.stdin))
    elif not sys.argv[1:]:
        output = run()
    else:
        raise SystemExit('usage: python3 sweep_watch_only_signature_backup.py')
    print(json.dumps(output, sort_keys=True))
