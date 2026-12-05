"""Measure durable exclusion of reviewed sweep txids from future enrollment.

The boundary accepts a trusted reviewer's candidate txid, exact signing digest,
and complete set of reviewed sweep parents. Terminal deposit funding proofs are
outside that set. The fixture supplies synthetic identities. It does not parse
transactions, authenticate ancestry, or implement the R6 reviewer.
"""
import hashlib
import json
import platform
import sqlite3
import statistics
import tempfile
import time
from contextlib import closing, contextmanager
from pathlib import Path

import oqs


MAX_PARENTS = 1024
ENROLLED = 1
REVIEWED = 2


class Refused(ValueError):
    pass


class Interrupted(Exception):
    pass


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def fixture_id(label):
    return hashlib.sha256(('Sitoshi ancestry fixture/' + label).encode()).digest()


def require_hash(value):
    if type(value) is not bytes or len(value) != 32:
        raise Refused('invalid hash')


def open_store(path):
    db = sqlite3.connect(path, isolation_level=None, timeout=15)
    db.execute('PRAGMA synchronous = FULL')
    return db


def initialize(path):
    with closing(open_store(path)) as db:
        db.executescript('''
            CREATE TABLE role(txid BLOB PRIMARY KEY, kind INTEGER NOT NULL
                CHECK(kind IN (1, 2))) WITHOUT ROWID;
            CREATE TABLE grant_record(txid BLOB PRIMARY KEY, digest BLOB NOT NULL,
                parent_commitment BLOB NOT NULL) WITHOUT ROWID;
        ''')


@contextmanager
def writer(path):
    with closing(open_store(path)) as db:
        db.execute('BEGIN IMMEDIATE')
        with db:
            yield db


def claim(db, txid, kind):
    row = db.execute('SELECT kind FROM role WHERE txid = ?', (txid,)).fetchone()
    if row is None:
        db.execute('INSERT INTO role VALUES (?, ?)', (txid, kind))
        return 1
    if row[0] != kind:
        raise Refused('funding and review roles conflict')
    return 0


def enroll(path, txid):
    require_hash(txid)
    with writer(path) as db:
        claim(db, txid, ENROLLED)


def reserve(path, candidate, digest, parents):
    require_hash(candidate)
    require_hash(digest)
    if type(parents) is not tuple or len(parents) > MAX_PARENTS:
        raise Refused('review work limit')
    for parent in parents:
        require_hash(parent)
    if candidate in parents or len(set(parents)) != len(parents):
        raise Refused('repeated review identity')
    ordered = sorted(parents)
    h = hashlib.sha256(b'Sitoshi/reviewed-parent-set/v1\x00')
    h.update(len(ordered).to_bytes(4, 'big'))
    for parent in ordered:
        h.update(parent)
    commitment = h.digest()
    with writer(path) as db:
        previous = db.execute('SELECT digest, parent_commitment FROM grant_record WHERE txid = ?', (candidate,)).fetchone()
        if previous is not None and previous != (digest, commitment):
            raise Refused('different review for reserved candidate')
        inserted = claim(db, candidate, REVIEWED)
        for parent in ordered:
            inserted += claim(db, parent, REVIEWED)
        if previous is None:
            db.execute('INSERT INTO grant_record VALUES (?, ?, ?)', (candidate, digest, commitment))
    return inserted


def release(path, candidate, digest, parents, sign, after_commit=None):
    started = time.perf_counter_ns()
    inserted = reserve(path, candidate, digest, parents)
    committed = time.perf_counter_ns()
    if after_commit is not None:
        after_commit()
    signature = sign(digest)
    finished = time.perf_counter_ns()
    return signature, inserted, committed - started, finished - started


def refused(action, expected):
    try:
        action()
    except Refused as exc:
        check(str(exc) == expected, str(exc))
        return
    raise AssertionError('expected refusal: ' + expected)


def counts(path):
    with closing(open_store(path)) as db:
        return tuple(db.execute(sql).fetchone()[0] for sql in (
            'SELECT count(*) FROM role WHERE kind = 1',
            'SELECT count(*) FROM role WHERE kind = 2',
            'SELECT count(*) FROM grant_record'))


def check_boundary(path, signer, public):
    initialize(path)
    parents = tuple(fixture_id('parent/' + str(i)) for i in range(MAX_PARENTS))
    candidate = fixture_id('candidate')
    digest = fixture_id('reviewed signing message')
    calls = []

    def sign(message):
        calls.append(message)
        return signer.sign(message)

    # Choose the last identity in database insertion order so rollback must
    # undo all earlier inserts, including the candidate's own reservation.
    terminal_conflict = max(parents)
    enroll(path, terminal_conflict)
    refused(lambda: release(path, candidate, digest, parents, sign), 'funding and review roles conflict')
    refused(lambda: release(path, terminal_conflict, digest, (), sign), 'funding and review roles conflict')
    refused(lambda: release(path, candidate, digest, parents + (fixture_id('extra'),), sign), 'review work limit')
    check(counts(path) == (1, 0, 0) and not calls, 'partial grant or early provider call')

    permitted = tuple(p for p in parents if p != terminal_conflict) + (fixture_id('replacement parent'),)

    def interrupt():
        # Fresh connections examine durable state after commit and before signing.
        refused(lambda: enroll(path, candidate), 'funding and review roles conflict')
        refused(lambda: enroll(path, permitted[-1]), 'funding and review roles conflict')
        enroll(path, fixture_id('unrelated funding'))
        raise Interrupted()

    try:
        release(path, candidate, digest, permitted, sign, interrupt)
    except Interrupted:
        pass
    else:
        raise AssertionError('commit interruption missing')
    check(counts(path) == (2, MAX_PARENTS + 1, 1) and not calls, 'commit boundary')
    refused(lambda: release(path, candidate, fixture_id('different message'), permitted, sign), 'different review for reserved candidate')
    refused(lambda: release(path, candidate, digest, permitted[:-1], sign), 'different review for reserved candidate')
    check(not calls, 'changed retry reached provider')
    signature, added, _, _ = release(path, candidate, digest, permitted[::-1], sign)
    check(added == 0 and calls == [digest] and signer.verify(digest, signature, public), 'exact retry')
    return {'provider_calls_before_exact_retry': len(calls) - 1, 'verified_retry_signature_bytes': len(signature), 'new_role_rows_on_retry': added, 'final_counts_enrolled_reviewed_grants': counts(path)}


def measure(directory, parent_count, signer, public):
    parents = tuple(fixture_id(f'measure/{parent_count}/{i}') for i in range(parent_count))
    results = []
    for trial in range(7):
        path = directory / f'bench-{parent_count}-{trial}.sqlite'
        initialize(path)
        initial_bytes = path.stat().st_size
        row = {}
        for label, expected_added in [('first', parent_count + 1), ('shared', 1)]:
            candidate = fixture_id(f'{parent_count}/{trial}/{label}')
            digest = fixture_id(candidate.hex() + '/message')
            signature, added, reserve_ns, release_ns = release(path, candidate, digest, parents, signer.sign)
            check(added == expected_added and signer.verify(digest, signature, public), 'benchmark verification')
            row[label] = {'reservation_ns': reserve_ns, 'release_ns': release_ns, 'new_role_rows': added, 'db_growth_from_empty_bytes': path.stat().st_size - initial_bytes}
        check(counts(path) == (0, parent_count + 2, 2), 'shared ancestry duplicated')
        results.append(row)
    return {'parents': parent_count, 'trials': results, 'median_reservation_ns': {label: statistics.median(r[label]['reservation_ns'] for r in results) for label in ('first', 'shared')}}


def main():
    with tempfile.TemporaryDirectory() as tmp, oqs.Signature('ML-DSA-44') as signer:
        directory = Path(tmp)
        public = signer.generate_keypair()
        boundary = check_boundary(directory / 'boundary.sqlite', signer, public)
        rows = [measure(directory, n, signer, public) for n in (0, 1, 32, 1024)]
        print(json.dumps({'schema': 'sitoshi/reviewed-ancestry-reservation/1', 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'machine': platform.machine(), 'sqlite': sqlite3.sqlite_version, 'boundary': boundary, 'benchmarks': rows, 'scope': 'One host SQLite store and a real ML-DSA-44 provider. The fixture supplies complete trusted review sets and test digests. Database growth measures the closed main file. The interruption occurs after commit on connection reopen. Integration with the R6 reviewer, stale database recovery, independent signer replicas and physical power loss remain unverified.'}, sort_keys=True))


if __name__ == '__main__':
    main()
