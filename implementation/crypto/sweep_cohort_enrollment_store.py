"""Durable host reference for the S15 one-enrollment-per-outpoint rule.

The caller supplies an authenticated pin digest and its complete set of genesis
outpoints. This index preserves their association. The signer still owns pin
construction, outpoint authentication, fee review and approval release.
"""

import hashlib
import json
import os
import sqlite3
import subprocess
import sys
import tempfile
import threading
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from pathlib import Path


class EnrollmentConflict(ValueError):
    pass


def connect(path):
    # Enrollment may open an existing store. Only provisioning creates one.
    uri = Path(path).resolve().as_uri() + '?mode=rw'
    db = sqlite3.connect(uri, uri=True, isolation_level=None, timeout=15)
    try:
        db.execute('PRAGMA synchronous=FULL')
        if db.execute('PRAGMA journal_mode').fetchone()[0] != 'delete':
            raise RuntimeError('expected a rollback-journal store')
        return db
    except BaseException:
        db.close()
        raise


def provision(path):
    Path(path).touch(exist_ok=False)
    with closing(connect(path)) as db, db:
        db.execute('BEGIN IMMEDIATE')
        db.execute('CREATE TABLE claims (root BLOB PRIMARY KEY CHECK(length(root)=36), pin BLOB NOT NULL CHECK(length(pin)=32)) WITHOUT ROWID')
        db.execute('CREATE INDEX claims_by_pin ON claims(pin)')


def enroll(path, pin, roots, *, observe=None):
    roots = tuple(roots)
    if type(pin) is not bytes or len(pin) != 32:
        raise ValueError('pin digest must be 32 bytes')
    if not roots or any(type(root) is not bytes or len(root) != 36 for root in roots):
        raise ValueError('expected complete 36-byte outpoints')
    if len(set(roots)) != len(roots):
        raise ValueError('duplicate outpoint in request')
    with closing(connect(path)) as db:
        db.execute('BEGIN IMMEDIATE')
        try:
            prior = {row[0] for row in db.execute('SELECT root FROM claims WHERE pin=?', (pin,))}
            if prior:
                if prior != set(roots):
                    raise EnrollmentConflict('pin already binds a different root set')
                result = 'already committed'
            else:
                for count, root in enumerate(roots, 1):
                    if db.execute('SELECT 1 FROM claims WHERE root=?', (root,)).fetchone():
                        raise EnrollmentConflict('root already enrolled')
                    db.execute('INSERT INTO claims(root,pin) VALUES (?,?)', (root, pin))
                    if observe is not None:
                        observe(count)
                result = 'committed'
            db.commit()
        except BaseException:
            db.rollback()
            raise
        if observe is not None:
            observe('committed')
        return result


def snapshot(path):
    with closing(connect(path)) as db:
        if db.execute('PRAGMA integrity_check').fetchall() != [('ok',)]:
            raise RuntimeError('SQLite integrity check failed')
        return dict(db.execute('SELECT root,pin FROM claims'))


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


# Sibling outputs deliberately share a txid so txid-only indexing fails.
TXID = hashlib.sha256(b'S15 storage fixture transaction').digest()
ROOTS = tuple(TXID + i.to_bytes(4, 'little') for i in range(16))
PIN_A = hashlib.sha256(b'S15 fixture enrollment A').digest()
PIN_B = hashlib.sha256(b'S15 fixture enrollment B').digest()
COHORT = ROOTS[:8]


def crash_child(path, stop):
    def interrupt(stage):
        if str(stage) == stop:
            os._exit(73)
    enroll(path, PIN_A, COHORT, observe=interrupt)
    raise AssertionError('requested interruption was never reached')


def crash_trials(directory):
    rows = []
    expected = dict.fromkeys(COHORT, PIN_A)
    for stop in (*range(1, len(COHORT) + 1), 'committed'):
        path = directory / f'cut-{stop}.db'
        provision(path)
        completed = subprocess.run([sys.executable, __file__, 'cut', str(path), str(stop)], timeout=30, check=False)
        check(completed.returncode == 73, f'unexpected child exit at {stop}')
        before = snapshot(path)
        durable = stop == 'committed'
        check(before == (expected if durable else {}), f'partial or missing enrollment at {stop}')
        retry = enroll(path, PIN_A, COHORT)
        check(retry == ('already committed' if durable else 'committed'), f'wrong retry receipt at {stop}')
        check(snapshot(path) == expected, f'wrong owners after retry at {stop}')
        rows.append({'cut_after': stop, 'durable_roots_before_retry': len(before), 'retry': retry})
    return rows


def concurrent_trial(directory, identical):
    path = directory / ('identical.db' if identical else 'overlap.db')
    provision(path)
    # Each competing enrollment has private roots followed by one common root.
    other = COHORT if identical else ROOTS[8:15] + (COHORT[-1],)
    requests = [(PIN_A, COHORT), (PIN_A if identical else PIN_B, other)]
    start = threading.Barrier(2)

    def submit(request):
        start.wait(timeout=10)
        try:
            return enroll(path, *request)
        except EnrollmentConflict as exc:
            return str(exc)

    with ThreadPoolExecutor(max_workers=2) as pool:
        outcomes = list(pool.map(submit, requests))
    expected_reply = 'already committed' if identical else 'root already enrolled'
    check(sorted(outcomes) == sorted(['committed', expected_reply]), f'unexpected concurrent replies {outcomes}')
    winner_pin, winner_roots = requests[outcomes.index('committed')]
    check(snapshot(path) == dict.fromkeys(winner_roots, winner_pin), 'losing enrollment left claims')
    return outcomes


def binding_trials(directory):
    path = directory / 'binding.db'
    try:
        enroll(path, PIN_A, COHORT)
    except sqlite3.OperationalError:
        check(not path.exists(), 'opening a missing store created a new enrollment index')
    else:
        raise AssertionError('missing store accepted enrollment')
    provision(path)
    enroll(path, PIN_A, COHORT)
    original = snapshot(path)
    for label, roots in [('subset', COHORT[:-1]), ('superset', COHORT + (ROOTS[8],)), ('substitution', COHORT[:-1] + (ROOTS[8],))]:
        try:
            enroll(path, PIN_A, roots)
        except EnrollmentConflict:
            check(snapshot(path) == original, f'{label} changed existing enrollment')
        else:
            raise AssertionError(f'{label} accepted as a retry')
    check(enroll(path, PIN_B, ROOTS[8:]) == 'committed', 'disjoint sibling outputs refused')
    check(snapshot(path) == original | dict.fromkeys(ROOTS[8:], PIN_B), 'wrong disjoint owners')
    return ['missing store refused', 'subset refused', 'superset refused', 'substitution refused', 'disjoint sibling outputs enrolled']


def main():
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        report = {'schema': 'sitoshi/s15-enrollment-durability/1', 'sqlite_version': sqlite3.sqlite_version,
                  'crash_trials': crash_trials(directory), 'identical_concurrent': concurrent_trial(directory, True),
                  'overlapping_concurrent': concurrent_trial(directory, False), 'binding_trials': binding_trials(directory),
                  'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  'scope': 'Independent S15 host storage fixture. Concurrent writers use separate SQLite connections. Process exits occur at insert and commit boundaries. Device power cuts during storage I/O, stale backups, cloned devices and integration with the R5 signing path require separate evidence.'}
        print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    if len(sys.argv) == 4 and sys.argv[1] == 'cut':
        crash_child(sys.argv[2], sys.argv[3])
    elif len(sys.argv) == 1:
        main()
    else:
        raise SystemExit('unexpected arguments')
