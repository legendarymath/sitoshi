"""Measure storage for SIT-BIP-0102 own-signature width evidence.

A credit is one witness byte for a required own input for which every possible
release in this signer's complete history used a non-DEFAULT signature. Model
DEFAULT and ALL only. Both stores record possible release before handoff. A
committed record can therefore conservatively include an undelivered signature.
The workload uses synthetic signing decisions. It exercises real SQLite I/O.
"""
import hashlib
import json
import os
from pathlib import Path
import platform
import sqlite3
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sweep_signature_width_journal.json'
VERIFY = 'python3 implementation/consensus/sweep_signature_width_journal.py'
STORES = ('append', 'summary')
SCHEMA = ('CREATE TABLE journal (tx BLOB NOT NULL, seq INTEGER NOT NULL, '
          'inputs INTEGER NOT NULL, evidence BLOB NOT NULL, '
          'PRIMARY KEY(tx, seq)) WITHOUT ROWID')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def txkey(name):
    return hashlib.sha256(name.encode('ascii')).digest()


def connect(path):
    db = sqlite3.connect(path, isolation_level=None)
    db.execute('PRAGMA synchronous=FULL')
    return db


def init(path):
    db = connect(path)
    try:
        require(db.execute('PRAGMA journal_mode=WAL').fetchone() == ('wal',), 'WAL unavailable')
        db.execute(SCHEMA)
    finally:
        db.close()


def planes(n, modes):
    width = (n + 7) // 8
    masks = [0, 0]
    for vin, mode in modes.items():
        require(0 <= vin < n and mode in (0, 1), 'invalid signing decision')
        masks[mode] |= 1 << vin
    return b''.join(mask.to_bytes(width, 'little') for mask in masks)


def merge(left, right):
    require(len(left) == len(right), 'evidence length changed')
    return bytes(a | b for a, b in zip(left, right))


def record(db, store, key, seq, n, modes, stop=None):
    data = planes(n, modes)
    db.execute('BEGIN IMMEDIATE')
    if store == 'summary':
        prior = db.execute('SELECT inputs,evidence FROM journal WHERE tx=? AND seq=0', (key,)).fetchone()
        if prior is not None:
            require(prior[0] == n, 'input layout changed')
            data = merge(prior[1], data)
        db.execute('INSERT OR REPLACE INTO journal VALUES (?,0,?,?)', (key, n, data))
    else:
        require(store == 'append', 'unknown store')
        db.execute('INSERT INTO journal VALUES (?,?,?,?)', (key, seq, n, data))
    if stop == 'before':
        os._exit(41)
    db.commit()
    if stop == 'after':
        os._exit(42)


def recover(db):
    seen = {}
    rows = payload = 0
    for key, n, data in db.execute('SELECT tx,inputs,evidence FROM journal ORDER BY tx,seq'):
        width = (n + 7) // 8
        require(n > 0 and len(data) == 2 * width, 'invalid evidence width')
        prior_n, prior = seen.get(key, (n, bytes(len(data))))
        require(prior_n == n, 'inconsistent layout')
        seen[key] = n, merge(prior, data)
        rows += 1
        payload += len(data)
    result = {}
    for key, (n, data) in seen.items():
        width = len(data) // 2
        short = int.from_bytes(data[:width], 'little')
        wide = int.from_bytes(data[width:], 'little')
        require((short | wide) >> n == 0, 'nonzero padding')
        result[key] = {i for i in range(n) if ((wide & ~short) >> i) & 1}
    return result, rows, payload


def workload(n, group, epoch):
    modes = {}
    for vin in range(n):
        j = vin + group
        if j % 6 == 5 or (j + epoch) % 4 == 0:
            continue  # Co-signer slot or own input omitted in this signing round.
        style = j % 5
        if style < 2:
            modes[vin] = style
        elif style == 4:
            modes[vin] = int(epoch != 7)
        else:
            modes[vin] = (epoch + style) % 2
    return modes


def measure(path, store):
    init(path)
    histories = {}
    observations = []
    for epoch in range(1, 17):
        db = connect(path)
        try:
            for n in (13, 64, 253):
                for group in range(4):
                    key = txkey(f'fixture/{n}/{group}')
                    modes = workload(n, group, epoch)
                    record(db, store, key, epoch, n, modes)
                    if key not in histories:
                        histories[key] = [set() for _ in range(n)]
                    for vin, mode in modes.items():
                        histories[key][vin].add(mode)
        finally:
            db.close()
        if epoch not in (1, 4, 16):
            continue
        db = connect(path)
        try:
            require(db.execute('PRAGMA wal_checkpoint(TRUNCATE)').fetchone() == (0, 0, 0), 'checkpoint failed')
            require(db.execute('PRAGMA quick_check').fetchone() == ('ok',), 'database integrity')
            actual, rows, payload = recover(db)
            expected = {k: {i for i, modes in enumerate(slots) if modes == {1}}
                        for k, slots in histories.items()}
            require(actual == expected, f'{store} input credit mismatch at round {epoch}')
            classes = {tuple(sorted(modes)) for slots in histories.values() for modes in slots}
            if epoch == 16:
                require(classes == {(), (0,), (1,), (0, 1)}, 'missing history class')
            expected_rows = len(histories) * (epoch if store == 'append' else 1)
            require(rows == expected_rows, 'unexpected replay row count')
            observations.append({'round': epoch, 'txids': len(actual), 'records_read': rows,
                                 'evidence_blob_bytes_read': payload, 'checkpointed_main_db_bytes': path.stat().st_size,
                                 'sqlite_page_bytes': db.execute('PRAGMA page_size').fetchone()[0],
                                 'eligible_input_credits': sum(map(len, actual.values()))})
        finally:
            db.close()
    return observations


def exit_controls(path, store):
    init(path)
    key = txkey('exit-control')
    db = connect(path)
    try:
        record(db, store, key, 1, 13, {0: 1})
    finally:
        db.close()
    observations = {}
    for phase, code, eligible in [('before', 41, {0}), ('after', 42, {1})]:
        child = subprocess.run([sys.executable, __file__, '--child', str(path), store, phase], timeout=30)
        require(child.returncode == code, f'child failed at {phase}')
        db = connect(path)
        try:
            actual, _, _ = recover(db)
            require(actual == {key: eligible}, f'{phase}-commit recovery mismatch')
            observations[phase + '_commit_exit'] = sorted(actual[key])
        finally:
            db.close()
    return observations


def main():
    DATASET.parent.mkdir(exist_ok=True)
    results = {}
    with tempfile.TemporaryDirectory(prefix='width-journal-', dir=DATASET.parent) as scratch:
        work = Path(scratch)
        for store in STORES:
            results[store] = {'checkpoints': measure(work / (store + '.db'), store),
                              'eligible_vins_after_exit': exit_controls(work / (store + '-exit.db'), store)}
        report = {'schema': 'sitoshi/sweep-signature-width-journal/1', 'result': 'PASS',
                  'verify_cmd': VERIFY, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  'sqlite': sqlite3.sqlite_version, 'platform': platform.platform(), 'python': platform.python_version(),
                  'durability_settings': 'WAL, synchronous=FULL', 'stores': results,
                  'scope': 'Complete local history of one signing authority. Storage is checkpointed SQLite main-file length. Exit tests cover process termination. Stale backups, physical power loss, Bitcoin admission and signing latency are outside this measurement.'}
        tmp = work / 'report.json'
        tmp.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
        os.replace(tmp, DATASET)
    print(json.dumps(report))


if __name__ == '__main__':
    if len(sys.argv) == 5 and sys.argv[1] == '--child':
        require(sys.argv[4] in ('before', 'after'), 'unknown exit phase')
        record(connect(sys.argv[2]), sys.argv[3], txkey('exit-control'), 2, 13, {0: 0, 1: 1}, sys.argv[4])
        raise RuntimeError('child missed exit point')
    main()
