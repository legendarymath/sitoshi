"""Test the local storage boundary between R5 enrollment and signature release.

Inputs stand in for a canonical txid and the exact message returned by a trusted
reviewer. One database represents one signer with a fixed ML-DSA key. The test
uses synthetic identifiers and real ML-DSA-44 signatures. It does not implement
0102 transaction review, the S12 ancestry check, or a hardware rollback anchor.
"""
import hashlib
import json
import multiprocessing
import os
import platform
import sqlite3
import statistics
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from pathlib import Path

import oqs


ALG = 'ML-DSA-44'


def digest(data):
    return hashlib.sha256(data).digest()


def label(text):
    return digest(text.encode('ascii'))


def noop(stage):
    pass


class Refused(ValueError):
    pass


def connect(path):
    db = sqlite3.connect(path, timeout=15, isolation_level=None)
    db.execute('PRAGMA synchronous=FULL')
    return db


def initialize(path):
    with closing(connect(path)) as db:
        mode = db.execute('PRAGMA journal_mode=WAL').fetchone()[0]
        assert mode == 'wal'
        db.execute('CREATE TABLE roots(txid BLOB NOT NULL, vout INTEGER NOT NULL, pin BLOB NOT NULL, PRIMARY KEY(txid,vout)) WITHOUT ROWID')
        db.execute('CREATE TABLE grants(txid BLOB PRIMARY KEY, message_hash BLOB NOT NULL) WITHOUT ROWID')


def write(path, action, hook):
    with closing(connect(path)) as db:
        hook('before_begin')
        db.execute('BEGIN IMMEDIATE')
        try:
            action(db)
            hook('before_commit')
            db.commit()
        except BaseException:
            db.rollback()
            raise
    hook('after_commit')


def enroll(path, txid, vout, pin, hook=noop):
    if len(txid) != 32 or len(pin) != 32 or not 0 <= vout <= 0xffffffff:
        raise ValueError('invalid enrollment')

    def record(db):
        if db.execute('SELECT 1 FROM grants WHERE txid=?', (txid,)).fetchone():
            raise Refused('funding transaction already authorized')
        prior = db.execute('SELECT pin FROM roots WHERE txid=? AND vout=?', (txid, vout)).fetchone()
        if prior is None:
            db.execute('INSERT INTO roots VALUES(?,?,?)', (txid, vout, pin))
        elif prior[0] != pin:
            raise Refused('outpoint already enrolled')

    write(path, record, hook)
    return 'enrolled'


def release(path, txid, message, sign, hook=noop):
    if len(txid) != 32:
        raise ValueError('invalid txid')
    fingerprint = digest(message)

    def reserve(db):
        if db.execute('SELECT 1 FROM roots WHERE txid=? LIMIT 1', (txid,)).fetchone():
            raise Refused('transaction funds enrolled output')
        prior = db.execute('SELECT message_hash FROM grants WHERE txid=?', (txid,)).fetchone()
        if prior is None:
            db.execute('INSERT INTO grants VALUES(?,?)', (txid, fingerprint))
        elif prior[0] != fingerprint:
            raise Refused('reviewed message changed')

    write(path, reserve, hook)
    signature = sign(message)
    hook('after_provider')
    return signature


def result(fn):
    try:
        return fn()
    except Refused as exc:
        return str(exc)


def race(path, enrollment_first, signer, public_key):
    txid = label('race ' + str(enrollment_first))
    pin = label('owner')
    message = b'fixture review/' + txid
    first_has_written = threading.Event()
    second_is_entering = threading.Event()
    calls = []

    def first(stage):
        if stage == 'before_commit':
            first_has_written.set()
            if not second_is_entering.wait(10):
                raise TimeoutError('second writer did not start')

    def second(stage):
        if stage == 'before_begin':
            second_is_entering.set()

    def sign(data):
        calls.append(1)
        return signer.sign(data)

    def register(hook):
        return enroll(path, txid, 7, pin, hook)

    def authorize(hook):
        return release(path, txid, message, sign, hook)

    lead, follow = (register, authorize) if enrollment_first else (authorize, register)
    with ThreadPoolExecutor(max_workers=2) as pool:
        a = pool.submit(result, lambda: lead(first))
        if not first_has_written.wait(10):
            raise TimeoutError('first writer did not reserve')
        b = pool.submit(result, lambda: follow(second))
        first_value, second_value = a.result(timeout=20), b.result(timeout=20)
    if enrollment_first:
        assert (first_value, second_value) == ('enrolled', 'transaction funds enrolled output')
        assert not calls
        assert enroll(path, txid, 8, label('sibling')) == 'enrolled'
        assert result(lambda: enroll(path, txid, 7, label('other owner'))) == 'outpoint already enrolled'
    else:
        assert signer.verify(message, first_value, public_key)
        assert len(calls) == 1 and second_value == 'funding transaction already authorized'
    return {'first': 'enrollment' if enrollment_first else 'signing reservation', 'second': second_value, 'provider_calls': len(calls)}


def interrupt_release(path, txid, message, secret, cut):
    def stop(stage):
        if stage == cut:
            os._exit(73)
    with oqs.Signature(ALG, secret_key=secret) as signer:
        release(path, txid, message, signer.sign, stop)
    raise AssertionError('interruption point was never reached')


def restart(path, cut, signer, public_key, secret):
    txid = label('restart ' + cut)
    message = b'fixture review/' + txid
    proc = multiprocessing.get_context('spawn').Process(target=interrupt_release, args=(path, txid, message, secret, cut))
    proc.start()
    proc.join(30)
    if proc.is_alive():
        proc.terminate()
        proc.join()
        raise TimeoutError('child failed to exit')
    assert proc.exitcode == 73, proc.exitcode
    with closing(connect(path)) as db:
        stored = db.execute('SELECT message_hash FROM grants WHERE txid=?', (txid,)).fetchone()
    pin = label('after restart')
    if cut == 'before_commit':
        assert stored is None
        assert enroll(path, txid, 19, pin) == 'enrolled'
        assert result(lambda: release(path, txid, message, forbidden_sign)) == 'transaction funds enrolled output'
        return {'cut': cut, 'reservation_recovered': False, 'retry': 'enrollment won'}
    assert stored == (digest(message),)
    assert result(lambda: enroll(path, txid, 19, pin)) == 'funding transaction already authorized'
    assert result(lambda: release(path, txid, message + b'x', forbidden_sign)) == 'reviewed message changed'
    signature = release(path, txid, message, signer.sign)
    assert signer.verify(message, signature, public_key)
    return {'cut': cut, 'reservation_recovered': True, 'retry': 'exact message signed and verified'}


def forbidden_sign(_):
    raise AssertionError('refused request reached ML-DSA provider')


def main():
    with tempfile.TemporaryDirectory() as tmp, oqs.Signature(ALG) as signer:
        path = Path(tmp) / 'state.sqlite'
        initialize(path)
        public_key = signer.generate_keypair()
        secret = signer.export_secret_key()
        races = [race(path, order, signer, public_key) for order in (True, False)]
        interruptions = [restart(path, cut, signer, public_key, secret) for cut in ('before_commit', 'after_commit', 'after_provider')]
        # Exercise the unlocked interval after commit and before calling liboqs.
        txid = label('provider interval')
        def enroll_during_release(stage):
            if stage == 'after_commit':
                assert result(lambda: enroll(path, txid, 0, label('late'))) == 'funding transaction already authorized'
        sig = release(path, txid, txid, signer.sign, enroll_during_release)
        assert signer.verify(txid, sig, public_key)
        times = []
        for i in range(31):
            txid = label('timing ' + str(i))
            message = b'fixture review/' + txid
            start = time.perf_counter_ns()
            signature = release(path, txid, message, signer.sign)
            times.append(time.perf_counter_ns() - start)
            assert signer.verify(message, signature, public_key)
        with closing(connect(path)) as db:
            count, payload = db.execute('SELECT count(*),sum(length(txid)+length(message_hash)) FROM grants').fetchone()
            overlap = db.execute('SELECT count(*) FROM roots JOIN grants USING(txid)').fetchone()[0]
            assert overlap == 0 and db.execute('PRAGMA integrity_check').fetchone() == ('ok',)
        print(json.dumps({'schema': 'sitoshi/sweep-signature-release-reservation/1', 'machine': platform.machine(), 'sqlite': sqlite3.sqlite_version, 'source_sha256': digest(Path(__file__).read_bytes()).hex(), 'races': races, 'process_interruptions': interruptions, 'enrollment_between_commit_and_sign': 'refused', 'grant_rows': count, 'grant_key_and_digest_bytes_total': payload, 'funding_txids_in_both_tables': overlap, 'signature_bytes': len(signature), 'release_wall_ns_samples': times, 'release_wall_ns_median': statistics.median(times), 'scope': 'Host SQLite and liboqs with one fixed signer key. Timing includes connection, durable reservation and signing. Payload excludes database overhead. Retaining every grant precludes fresh allowances on all outputs of these transactions. Stale database restoration, physical power loss, multiple devices, full R5 review and Core settlement require separate evidence.'}, sort_keys=True))


if __name__ == '__main__':
    main()
