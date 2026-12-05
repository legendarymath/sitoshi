"""Verify reversible approval archiving for one active block receipt and one txid.

A wallet may hold several detached approvals for the same witness. Each approval
has an immutable record ID. Its serialized payload is opaque. This fixture moves
records between live and undo tables. Both tables count toward retained storage.
"""
import hashlib
import json
import sqlite3
import subprocess
import sys
import tempfile
from pathlib import Path

from z3 import Array, If, Int, IntSort, Select, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
VERIFY = 'python3 implementation/formal/release_witness_archive_disconnect_z3.py'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def formal_checks():
    # Zero denotes absence. Positive integers identify arbitrary exact payloads
    # under an injective encoding. The query chooses an arbitrary record ID.
    key, mined, later = (Int(n) for n in ('record', 'mined', 'later'))
    records = Array('before', IntSort(), IntSort())
    witnesses = Array('witness_by_record', IntSort(), IntSort())
    original = Select(records, key)
    same = Select(witnesses, key) == mined
    live = If(same, original, 0)
    undo = If(same, 0, original)
    restored = If(undo != 0, undo, live)
    results = {}

    def check(label, expected, *constraints):
        solver = Solver()
        solver.add(*constraints)
        result = solver.check()
        require(result == expected, f'{label}: expected {expected}, got {result}')
        results[label] = str(result)

    check('mined_only_can_lose_an_approval', sat, original > 0, live == 0)
    check('undo_can_change_an_original_record', unsat, original >= 0, restored != original)
    # The later insert uses an unused immutable ID. It can refer to an already
    # observed witness. Undo restores only IDs present at confirmation time.
    later_payload = Int('later_payload')
    with_insert = If(key == later, later_payload, live)
    after_disconnect = If(undo != 0, undo, with_insert)
    expected = If(key == later, later_payload, original)
    check('disconnect_can_erase_a_later_insert', unsat, original >= 0,
          Select(records, later) == 0, later_payload > 0, after_disconnect != expected)
    return results


def open_wallet(path):
    db = sqlite3.connect(path)
    db.execute('PRAGMA foreign_keys = ON')
    return db


def snapshot(db):
    return db.execute('SELECT id, witness, payload FROM live ORDER BY id').fetchall()


def confirm(db, block, mined):
    db.execute('INSERT INTO receipt VALUES (?, ?)', (block, mined))
    db.execute('INSERT INTO undo SELECT ?, id, witness, payload FROM live WHERE witness <> ?', (block, mined))
    db.execute('DELETE FROM live WHERE witness <> ?', (mined,))


def disconnect(db, block):
    # A stale callback must not consume another block's undo records. A plain
    # INSERT also makes a record-ID collision fail the transaction atomically.
    db.execute('INSERT INTO live SELECT id, witness, payload FROM undo WHERE block = ?', (block,))
    db.execute('DELETE FROM receipt WHERE block = ?', (block,))


def wallet_fixture(path):
    db = open_wallet(path)
    fixtures = [('approval-1', 'wallet-A', b'\x00signed-A\xff'),
                ('approval-2', 'wallet-A', b'\xffsecond approval\x00'),
                ('approval-3', 'wallet-B', b'\x00signed-B\x00')]
    later = ('approval-4', 'wallet-A', b'later\x00approval\xff')
    try:
        db.executescript('''
            CREATE TABLE live(id TEXT PRIMARY KEY, witness TEXT NOT NULL, payload BLOB NOT NULL);
            CREATE TABLE receipt(block TEXT PRIMARY KEY, mined TEXT NOT NULL);
            CREATE TABLE undo(block TEXT REFERENCES receipt(block) ON DELETE CASCADE,
                              id TEXT NOT NULL, witness TEXT NOT NULL, payload BLOB NOT NULL,
                              PRIMARY KEY(block, id));
        ''')
        with db:
            db.executemany('INSERT INTO live VALUES (?, ?, ?)', fixtures)
        # Simulate an interrupted, uncommitted move. Reopening must recover the
        # complete prior state even when the mined witness was never approved.
        confirm(db, 'interrupted-block', 'unseen')
        db.close()
        db = open_wallet(path)
        require(snapshot(db) == fixtures, 'interrupted write changed live records')
        require(db.execute('SELECT COUNT(*) FROM receipt').fetchone() == (0,), 'interrupted receipt survived')
        require(db.execute('SELECT COUNT(*) FROM undo').fetchone() == (0,), 'interrupted undo survived')
        with db:
            confirm(db, 'first-block', 'unseen')
        require(snapshot(db) == [], 'unseen witness acquired an approval')
        require(db.execute('SELECT id, witness, payload FROM undo ORDER BY id').fetchall() == fixtures, 'archived bytes differ')
        with db:
            db.execute('INSERT INTO live VALUES (?, ?, ?)', later)
        db.close()
        db = open_wallet(path)
        with db:
            disconnect(db, 'first-block')
        full = fixtures + [later]
        require(snapshot(db) == full, 'first disconnect lost or replaced a record')
        with db:
            confirm(db, 'second-block', 'wallet-A')
            disconnect(db, 'first-block')
        require(snapshot(db) == [row for row in full if row[1] == 'wallet-A'], 'stale disconnect changed live records')
        require(db.execute('SELECT block, mined FROM receipt').fetchall() == [('second-block', 'wallet-A')], 'wrong active receipt')
        with db:
            disconnect(db, 'second-block')
        db.close()
        db = open_wallet(path)
        require(snapshot(db) == full, 'restored records differ after reopen')
        require(db.execute('SELECT COUNT(*) FROM undo').fetchone() == (0,), 'consumed undo survived')
        require(db.execute('SELECT COUNT(*) FROM receipt').fetchone() == (0,), 'consumed receipt survived')
        return {'original_records': len(fixtures), 'records_after_later_insert': len(full),
                'exact_bytes_after_reopen': True, 'uncommitted_move_rolled_back': True,
                'stale_disconnect_preserved_second_receipt': True}
    finally:
        db.close()


def replay(relative):
    path = ROOT / relative
    run = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True,
                         text=True, timeout=120)
    require(run.returncode == 0, f'{relative} failed: {(run.stdout + run.stderr)[-2000:]}')
    return {'file': relative, 'sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
            'exit': run.returncode, 'output_tail': run.stdout.strip()[-700:]}


if __name__ == '__main__':
    formal = formal_checks()
    with tempfile.TemporaryDirectory() as directory:
        wallet = wallet_fixture(Path(directory) / 'wallet.sqlite')
    replays = [replay(path) for path in (
        'implementation/formal/release_mined_approval_evidence_z3.py',
        'specs/drafts/sit_bip_v06_architect_handoff_r2.py')]
    print(json.dumps({'result': 'PASS', 'verify_cmd': VERIFY, 'z3': formal,
                      'wallet': wallet, 'repository_replays': replays,
                      'scope': 'One txid, one active block receipt at a time, distinct immutable approval IDs. Tests exact archive recovery. A pruning horizon and physical storage savings remain unmeasured.'}, sort_keys=True))
