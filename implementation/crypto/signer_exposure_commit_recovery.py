"""Exercise the R6.13 reservation boundary with SQLite and real ML-DSA signatures.

One enrolled software signer owns one existing database. The caller supplies
an already-reviewed outpoint and exposure. Messages are domain-separated test
fixtures. No Bitcoin transaction parsing or signature-hash calculation occurs.
Tests cover process death and concurrent access to the same database. Device
flash power loss, snapshot rollback, seed-only restore, separate devices and
retirement after confirmation require different tests.
"""
import hashlib
import json
import multiprocessing as mp
import os
import signal
import sqlite3
import tempfile
from contextlib import closing
from pathlib import Path

import oqs


ALG = 'ML-DSA-44'
CAP = 10_000
CTX = mp.get_context('spawn')


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def coin(index):
    txid = hashlib.sha256(b'Sitoshi/test/outpoint/' + bytes([index])).digest()
    return txid + bytes(4)


def message(outpoint, exposure, serial):
    body = outpoint + exposure.to_bytes(8, 'little') + serial.to_bytes(4, 'little')
    return hashlib.sha256(b'Sitoshi/test/exposure-commit/v1\x00' + body).digest()


def connect(path):
    # A signing process may reopen an enrolled ledger. Only the test setup
    # creates one. In particular, a missing database cannot give a fresh cap.
    return sqlite3.connect(path.as_uri() + '?mode=rw', uri=True,
                           timeout=10, isolation_level=None)


def enroll(path):
    path.touch(mode=0o600, exist_ok=False)
    with closing(connect(path)) as db:
        check(db.execute('PRAGMA journal_mode=DELETE').fetchone() == ('delete',), 'journal mode')
        db.execute('PRAGMA synchronous=FULL')
        db.execute('BEGIN IMMEDIATE')
        db.execute('CREATE TABLE device (id INTEGER PRIMARY KEY CHECK(id=1), cap INTEGER NOT NULL CHECK(cap>=0))')
        db.execute('INSERT INTO device VALUES (1, ?)', (CAP,))
        db.execute('CREATE TABLE reserved (coin BLOB PRIMARY KEY NOT NULL CHECK(length(coin)=36), exposure INTEGER NOT NULL CHECK(exposure>=0))')
        db.commit()


def snapshot(path):
    with closing(connect(path)) as db:
        check(db.execute('PRAGMA integrity_check').fetchone() == ('ok',), 'integrity check')
        return dict(db.execute('SELECT coin, exposure FROM reserved'))


def checkpoint(selected, current):
    if selected == current:
        os.kill(os.getpid(), signal.SIGKILL)


def reserve(path, outpoint, exposure, fault):
    if len(outpoint) != 36 or type(exposure) is not int or not 0 <= exposure < 2**63:
        raise ValueError('invalid reviewed exposure')
    with closing(connect(path)) as db:
        db.execute('PRAGMA synchronous=FULL')
        db.execute('BEGIN IMMEDIATE')
        checkpoint(fault, 'after_begin')
        cap, = db.execute('SELECT cap FROM device WHERE id=1').fetchone()
        total, = db.execute('SELECT COALESCE(SUM(exposure),0) FROM reserved').fetchone()
        row = db.execute('SELECT exposure FROM reserved WHERE coin=?', (outpoint,)).fetchone()
        previous = row[0] if row else 0
        increase = max(0, exposure - previous)
        if total + increase > cap:
            db.rollback()
            return False
        if increase:
            db.execute('INSERT INTO reserved VALUES (?, ?) ON CONFLICT(coin) DO UPDATE SET exposure=excluded.exposure', (outpoint, exposure))
        checkpoint(fault, 'after_write')
        db.commit()
        checkpoint(fault, 'after_commit')
    return True


def signer(path, secret, request, ready, start, delivery):
    outpoint, exposure, serial, fault = request
    ready.set()
    if not start.wait(30):
        raise TimeoutError('parent did not start the signing round')
    with closing(delivery):
        if not reserve(path, outpoint, exposure, fault):
            delivery.send(('REFUSE', b''))
            return
        with oqs.Signature(ALG, secret_key=secret) as provider:
            signature = provider.sign(message(outpoint, exposure, serial))
        checkpoint(fault, 'after_sign')
        delivery.send(('SIGN', signature))
        checkpoint(fault, 'after_delivery')


def run_group(path, keys, requests):
    public, secret = keys
    start = CTX.Event()
    workers = []
    results = []
    try:
        for request in requests:
            receiver, sender = CTX.Pipe(duplex=False)
            ready = CTX.Event()
            process = CTX.Process(target=signer, args=(path, secret, request, ready, start, sender))
            process.start()
            sender.close()
            workers.append((process, ready, receiver, request))
        for _, ready, _, _ in workers:
            check(ready.wait(30), 'signer startup timed out')
        start.set()
        with oqs.Signature(ALG) as verifier:
            for process, _, receiver, request in workers:
                check(receiver.poll(30), 'signer delivery timed out')
                try:
                    record = receiver.recv()
                except EOFError:
                    record = None
                process.join(10)
                expected_exit = -signal.SIGKILL if request[3] else 0
                check(process.exitcode == expected_exit, ('worker exit', process.exitcode, request[3]))
                if record is None:
                    results.append('NO_DELIVERY')
                    continue
                status, signature = record
                if status == 'SIGN':
                    check(len(signature) == 2420, 'ML-DSA-44 wire length')
                    check(verifier.verify(message(*request[:3]), signature, public), 'delivered signature failed verification')
                else:
                    check(record == ('REFUSE', b''), 'invalid refusal record')
                results.append(status)
        return results
    finally:
        start.set()
        for process, _, receiver, _ in workers:
            if process.is_alive():
                process.kill()
            process.join()
            receiver.close()
            process.close()


def crash_matrix(root, keys):
    report = []
    for fault in ('after_begin', 'after_write', 'after_commit', 'after_sign', 'after_delivery'):
        path = root / (fault + '.db')
        enroll(path)
        first, = run_group(path, keys, [(coin(1), CAP, 1, fault)])
        # Read the recovered journal before the replacement process can write.
        durable = snapshot(path)
        committed = fault in ('after_commit', 'after_sign', 'after_delivery')
        check(durable == ({coin(1): CAP} if committed else {}), ('recovered reservation', fault))
        check(first == ('SIGN' if fault == 'after_delivery' else 'NO_DELIVERY'), ('host receipt', fault))
        replacement, = run_group(path, keys, [(coin(2), CAP, 2, None)])
        check(replacement == ('REFUSE' if committed else 'SIGN'), ('replacement', fault))
        check(snapshot(path) == {(coin(1) if committed else coin(2)): CAP}, ('final ledger', fault))
        report.append({'crash_point': fault, 'first_delivery': first, 'recovered_sat': sum(durable.values()), 'different_outpoint_after_restart': replacement})
    return report


def concurrent_requests(root, keys):
    report = {}
    for same in (False, True):
        label = 'same_outpoint' if same else 'distinct_outpoints'
        path = root / (label + '.db')
        enroll(path)
        second = coin(1) if same else coin(2)
        requests = [(coin(1), CAP, 3, None), (second, CAP, 4, None)]
        decisions = run_group(path, keys, requests)
        expected = ['SIGN', 'SIGN'] if same else ['REFUSE', 'SIGN']
        check(sorted(decisions) == expected, (label, decisions))
        winner = requests[decisions.index('SIGN')][0]
        check(snapshot(path) == {winner: CAP}, (label, 'winner ledger'))
        report[label] = sorted(decisions)
    return report


def retry_limits(root, keys):
    path = root / 'retry.db'
    enroll(path)
    steps = [(1, 7000, 'SIGN'), (1, 3000, 'SIGN'), (1, 9000, 'SIGN'), (2, 1000, 'SIGN'), (1, 9001, 'REFUSE')]
    expected = {}
    observations = []
    for serial, (index, exposure, decision) in enumerate(steps):
        outpoint = coin(index)
        actual, = run_group(path, keys, [(outpoint, exposure, serial, None)])
        check(actual == decision, ('retry', serial, actual))
        if decision == 'SIGN':
            expected[outpoint] = max(expected.get(outpoint, 0), exposure)
        check(snapshot(path) == expected, ('retry ledger', serial))
        observations.append({'request_sat': exposure, 'decision': actual, 'total_reserved_sat': sum(expected.values())})
    return observations


def main():
    with oqs.Signature(ALG) as provider:
        keys = (provider.generate_keypair(), provider.export_secret_key())
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp).resolve()
        report = {'crashes': crash_matrix(root, keys), 'concurrency': concurrent_requests(root, keys), 'retries': retry_limits(root, keys)}
    report.update({'algorithm': ALG, 'cap_sat': CAP, 'sqlite_version': sqlite3.sqlite_version, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'scope': 'One software signer ledger on the RunPod filesystem, SIGKILL process death, verified signature delivery through a pipe.'})
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
