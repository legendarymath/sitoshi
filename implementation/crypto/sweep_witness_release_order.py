"""Test the order of durable writes and public delivery for a signed sweep.

The signer supplies an approval ID and complete, already validated transaction
bytes. Its ID must bind the wallet, network, reviewed spend and allowed witness
layout. The receipt database belongs to the trusted signer. It must survive
restart without rollback. The archive can lose or substitute rows. Both stores
use SQLite FULL synchronization. The tests terminate Linux processes, with no
claim about flash power loss, independent physical storage or R5 validation.
"""
import argparse
from contextlib import closing
import hashlib
import json
import os
from pathlib import Path
import sqlite3
import struct
import subprocess
import sys
import tempfile


class RecoveryError(Exception):
    pass


def hash256(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def initialize(root):
    root.mkdir()
    for filename, schema in (
        ('receipts.db', 'CREATE TABLE receipts(approval BLOB PRIMARY KEY, identity BLOB NOT NULL)'),
        ('archive.db', 'CREATE TABLE archive(identity BLOB PRIMARY KEY, raw BLOB NOT NULL)'),
    ):
        with closing(sqlite3.connect(root / filename)) as db:
            db.execute(schema)
            db.commit()


def connect(root, filename):
    uri = (root / filename).resolve().as_uri() + '?mode=rw'
    db = sqlite3.connect(uri, uri=True, timeout=20, isolation_level=None)
    db.execute('PRAGMA synchronous=FULL')
    return db


def stop_at(requested, point):
    if requested == point:
        os._exit(73)


def archived_bytes(db, identity):
    row = db.execute('SELECT raw FROM archive WHERE identity=?', (identity,)).fetchone()
    if row is None:
        raise RecoveryError('pinned witness missing')
    if hash256(row[0]) != identity:
        raise RecoveryError('pinned witness identity mismatch')
    return row[0]


def release(root, approval, validated_candidate=None, stop=None):
    if len(approval) != 32:
        raise ValueError('expected a 32-byte approval ID')
    with closing(connect(root, 'receipts.db')) as receipts, closing(connect(root, 'archive.db')) as archive:
        # Serialize first release and retries for this store. A crash releases
        # the SQLite lock. No transaction bytes have crossed the host boundary.
        receipts.execute('BEGIN IMMEDIATE')
        pin = receipts.execute('SELECT identity FROM receipts WHERE approval=?', (approval,)).fetchone()
        if pin is not None:
            raw = archived_bytes(archive, pin[0])
        else:
            if validated_candidate is None:
                raise RecoveryError('no committed release')
            identity = hash256(validated_candidate)
            archive.execute('BEGIN IMMEDIATE')
            archive.execute('INSERT OR IGNORE INTO archive VALUES (?,?)', (identity, validated_candidate))
            raw = archived_bytes(archive, identity)
            if raw != validated_candidate:
                raise RecoveryError('candidate bytes differ')
            stop_at(stop, 'before_archive_commit')
            archive.commit()
            stop_at(stop, 'after_archive_commit')
            receipts.execute('INSERT INTO receipts VALUES (?,?)', (approval, identity))
            stop_at(stop, 'before_receipt_commit')
        receipts.commit()
        stop_at(stop, 'after_receipt_commit')
        return raw


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    raise ValueError('fixture item too long')


def fixture():
    import oqs
    version = struct.pack('<I', 2)
    inputs = b'\x01' + b'\x31' * 32 + struct.pack('<I', 0) + b'\x00' + b'\xfd\xff\xff\xff'
    script = b'\x00\x14' + b'\x47' * 20
    outputs = b'\x01' + struct.pack('<Q', 70000) + compact(len(script)) + script
    locktime = bytes(4)
    stripped = version + inputs + outputs + locktime
    with oqs.Signature('ML-DSA-44') as signer:
        pk = signer.generate_keypair()
        approval = hashlib.sha256(b'Sitoshi/release-order/fixture/v1\x00' + pk + stripped).digest()
        signatures = [signer.sign(approval) for _ in range(2)]
        with oqs.Signature('ML-DSA-44') as verifier:
            for sig in signatures:
                assert verifier.verify(approval, sig, pk)
        assert signatures[0] != signatures[1], 'trial requires distinct valid signatures'
    raws = []
    for sig in signatures:
        witness = b'\x02' + compact(len(pk)) + pk + compact(len(sig)) + sig
        raws.append(version + b'\x00\x01' + inputs + outputs + witness + locktime)
    return approval, raws, hash256(stripped)[::-1].hex(), len(signatures[0])


def worker_command(root, approval, path=None, stop='none'):
    return [sys.executable, str(Path(__file__).resolve()), 'worker', str(root), approval.hex(), str(path) if path is not None else '-', stop]


def checked_run(root, approval, path=None, stop='none', expected=0):
    result = subprocess.run(worker_command(root, approval, path, stop), capture_output=True, timeout=30)
    assert result.returncode == expected, (stop, result.returncode, result.stderr.decode(errors='replace'))
    return result


def test_release_order(base, approval, raws):
    first, alternate = raws
    paths = [base / name for name in ('first.tx', 'alternate.tx')]
    for path, raw in zip(paths, raws):
        path.write_bytes(raw)
    cases = {}
    for stop, pinned, delivered in (
        ('before_archive_commit', False, False), ('after_archive_commit', False, False),
        ('before_receipt_commit', False, False), ('after_receipt_commit', True, False),
        ('after_delivery', True, True),
    ):
        root = base / stop
        initialize(root)
        crash = checked_run(root, approval, paths[0], stop, 73)
        assert crash.stdout == (first if delivered else b'')
        recovery = checked_run(root, approval, expected=0 if pinned else 4)
        if pinned:
            assert recovery.stdout == first
        else:
            assert recovery.stdout == b'' and recovery.stderr.strip() == b'no committed release'
        retry = checked_run(root, approval, paths[1]).stdout
        assert retry == (first if pinned else alternate)
        assert checked_run(root, approval).stdout == retry
        cases[stop] = {'bytes_delivered_before_exit': len(crash.stdout), 'receipt_recovered': pinned, 'retry_identity': hash256(retry)[::-1].hex()}

    root = base / 'competing_writers'
    initialize(root)
    workers = [subprocess.Popen(worker_command(root, approval, p), stdout=subprocess.PIPE, stderr=subprocess.PIPE) for p in paths]
    results = [w.communicate(timeout=30) for w in workers]
    assert all(w.returncode == 0 for w in workers), [err for _, err in results]
    winner = results[0][0]
    assert winner in raws and results[1][0] == winner and checked_run(root, approval).stdout == winner
    identity = hash256(winner)
    other = alternate if winner == first else first
    with closing(connect(root, 'archive.db')) as archive:
        archive.execute('UPDATE archive SET raw=? WHERE identity=?', (other, identity))
    for reason in ('pinned witness identity mismatch', 'pinned witness missing'):
        result = checked_run(root, approval, paths[0], expected=4)
        assert result.stdout == b'' and result.stderr.decode().strip() == reason
        if reason == 'pinned witness identity mismatch':
            with closing(connect(root, 'archive.db')) as archive:
                archive.execute('DELETE FROM archive WHERE identity=?', (identity,))
    return {'crash_points': cases, 'competing_writers_returned_same_bytes': True, 'archive_refusals': ['substituted', 'missing']}


def main():
    if sys.argv[1:2] == ['worker']:
        root, approval, path, stop = sys.argv[2:]
        try:
            raw = release(Path(root), bytes.fromhex(approval), None if path == '-' else Path(path).read_bytes(), stop)
        except RecoveryError as exc:
            print(str(exc), file=sys.stderr)
            return 4
        sys.stdout.buffer.write(raw)
        sys.stdout.buffer.flush()
        stop_at(stop, 'after_delivery')
        return 0
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--validated-pair', nargs=2, type=Path, metavar=('FIRST_TX', 'ALTERNATE_TX'), help='binary full transactions already approved and validated for the same R5 intent by the caller')
    parser.add_argument('--approval-id', help='hex receipt key issued by the upstream signer for that intent')
    args = parser.parse_args()
    if bool(args.validated_pair) != bool(args.approval_id):
        parser.error('--validated-pair and --approval-id must be supplied together')
    if args.validated_pair:
        approval = bytes.fromhex(args.approval_id)
        raws = [p.read_bytes() for p in args.validated_pair]
        if len(approval) != 32 or not all(raws) or raws[0] == raws[1]:
            parser.error('expected a 32-byte approval ID and two distinct nonempty binary transactions')
        info = {'fixture': 'caller-supplied bytes; upstream validation assumed'}
    else:
        approval, raws, txid, siglen = fixture()
        info = {'fixture': 'synthetic SegWit serialization, genuine liboqs signatures, fixture approval digest', 'stripped_txid': txid, 'signature_bytes': siglen}
    with tempfile.TemporaryDirectory() as temporary:
        info.update(test_release_order(Path(temporary), approval, raws))
    info.update({'schema': 'sitoshi/sweep-witness-release-order/1', 'raw_bytes': list(map(len, raws)), 'wtxids': [hash256(r)[::-1].hex() for r in raws], 'scope': 'Process exits on the RunPod filesystem. Trusted receipt continuity is assumed. Frozen R5 integration and physical power cuts require separate evidence.'})
    print(json.dumps(info, sort_keys=True))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
