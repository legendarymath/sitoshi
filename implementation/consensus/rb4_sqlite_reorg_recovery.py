"""SIT-BIP-0412 R3 process-crash recovery for a SQLite reserve-height index."""
import hashlib
import json
import os
import platform
import sqlite3
import statistics
import subprocess
import sys
import tempfile
import time
from contextlib import closing
from dataclasses import dataclass
from pathlib import Path


MIN_AGE = 144
MAX_AGE = 2016
GENESIS = bytes(32)
CRASH_EXIT = 73
CONNECT = ('begin', 'save_expired', 'prune_live', 'add_live', 'push_tip', 'commit')
DISCONNECT = ('begin', 'remove_live', 'restore_expired', 'drop_undo', 'pop_tip', 'commit')
SCHEMA = '''
CREATE TABLE chain(height INTEGER PRIMARY KEY, id BLOB NOT NULL UNIQUE);
CREATE TABLE live(height INTEGER NOT NULL, digest BLOB NOT NULL,
                  PRIMARY KEY(height,digest)) WITHOUT ROWID;
CREATE INDEX lookup_digest ON live(digest,height);
CREATE TABLE undo(block_id BLOB NOT NULL, digest BLOB NOT NULL,
                  PRIMARY KEY(block_id,digest)) WITHOUT ROWID;
'''


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(label):
    return hashlib.sha256(label.encode('ascii')).digest()


@dataclass(frozen=True)
class Block:
    height: int
    parent: bytes
    id: bytes
    markers: tuple


def block(height, parent, branch, markers):
    markers = tuple(markers)
    body = parent + height.to_bytes(4, 'little') + branch.encode('ascii') + b''.join(markers)
    return Block(height, parent, hashlib.sha256(body).digest(), markers)


def fixture():
    prefix = []
    parent = GENESIS
    for height in range(1, MAX_AGE + 1):
        markers = []
        if height in (1, 2, 3, 1873, 1874, 2016):
            markers = [digest(f'only-{height}'), digest('repeated'), digest('repeated')]
        if height in (1, 2, 3):
            markers.extend(digest(f'bucket-{height}-{i}') for i in range(128))
        current = block(height, parent, 'P', markers)
        prefix.append(current)
        parent = current.id

    def fork(label, count):
        result = []
        previous = parent
        for offset in range(1, count + 1):
            markers = [digest(label + str(offset)), digest('repeated')]
            current = block(MAX_AGE + offset, previous, label, markers)
            result.append(current)
            previous = current.id
        return result

    a1, a2 = fork('A', 2)
    b1, b2, b3 = fork('B', 3)
    plan = [('connect', a1), ('connect', a2), ('disconnect', a2),
            ('disconnect', a1), ('connect', b1), ('connect', b2), ('connect', b3)]
    return prefix, plan


def database(path):
    db = sqlite3.connect(path, isolation_level=None)
    try:
        mode = db.execute('PRAGMA journal_mode=WAL').fetchone()[0]
        check(mode == 'wal', 'WAL unavailable')
        db.execute('PRAGMA synchronous=FULL')
        check(db.execute('PRAGMA synchronous').fetchone()[0] == 2, 'FULL unavailable')
        db.execute('PRAGMA wal_autocheckpoint=0')
        return db
    except BaseException:
        db.close()
        raise


def seed(path, prefix):
    # This checkpoint ends before the first expiry. Crash injection starts at its tip.
    with closing(database(path)) as db:
        db.executescript(SCHEMA)
        db.execute('BEGIN')
        db.execute('INSERT INTO chain VALUES(0,?)', (GENESIS,))
        db.executemany('INSERT INTO chain VALUES(?,?)', ((b.height, b.id) for b in prefix))
        db.executemany('INSERT INTO live VALUES(?,?)',
                       ((b.height, d) for b in prefix for d in set(b.markers)))
        db.commit()


def tip(db):
    return db.execute('SELECT height,id FROM chain ORDER BY height DESC LIMIT 1').fetchone()


def update(db, direction, b, crash_at=None):
    def reached(point):
        if point == crash_at:
            os._exit(CRASH_EXIT)

    db.execute('BEGIN IMMEDIATE')
    try:
        reached('begin')
        current = tip(db)
        parent = (b.height - 1, b.parent)
        child = (b.height, b.id)
        connecting = direction == 'connect'
        check(connecting or direction == 'disconnect', 'unknown operation')
        source, target = (parent, child) if connecting else (child, parent)
        if current == target:
            db.rollback()
            return 'already_applied'
        check(current == source, 'source tip mismatch')
        expired = b.height - MAX_AGE
        if connecting:
            db.execute('INSERT INTO undo SELECT ?,digest FROM live WHERE height=?', (b.id, expired))
            reached('save_expired')
            db.execute('DELETE FROM live WHERE height=?', (expired,))
            reached('prune_live')
            db.executemany('INSERT INTO live VALUES(?,?)', ((b.height, d) for d in set(b.markers)))
            reached('add_live')
            db.execute('INSERT INTO chain VALUES(?,?)', child)
            reached('push_tip')
        else:
            db.execute('DELETE FROM live WHERE height=?', (b.height,))
            reached('remove_live')
            db.execute('INSERT INTO live SELECT ?,digest FROM undo WHERE block_id=?', (expired, b.id))
            reached('restore_expired')
            db.execute('DELETE FROM undo WHERE block_id=?', (b.id,))
            reached('drop_undo')
            db.execute('DELETE FROM chain WHERE id=?', (b.id,))
            reached('pop_tip')
        db.commit()
        reached('commit')
        return 'applied'
    except BaseException:
        db.rollback()
        raise


def archive(chain):
    # Rebuild directly from every marker on the supplied active branch.
    next_height = len(chain) + 1
    headers = {(0, GENESIS)} | {(b.height, b.id) for b in chain}
    live, undo, eligible = set(), set(), set()
    for b in chain:
        age = next_height - b.height
        for d in b.markers:
            if age <= MAX_AGE:
                live.add((b.height, d))
                if age >= MIN_AGE:
                    eligible.add(d)
            else:
                expiry_block = chain[b.height + MAX_AGE - 1]
                undo.add((expiry_block.id, d))
    return headers, live, undo, eligible


def verify(db, chain, expected):
    next_height = len(chain) + 1
    eligible = db.execute('SELECT DISTINCT digest FROM live WHERE height BETWEEN ? AND ?',
                          (next_height - MAX_AGE, next_height - MIN_AGE))
    actual = (set(db.execute('SELECT height,id FROM chain')),
              set(db.execute('SELECT height,digest FROM live')),
              set(db.execute('SELECT block_id,digest FROM undo')),
              {row[0] for row in eligible})
    for label, got, want in zip(('chain', 'live', 'undo', 'eligible'), actual, expected):
        check(got == want, f'{label} differs at tip {len(chain)}: {len(got ^ want)} differences')
    check(db.execute('PRAGMA integrity_check').fetchone() == ('ok',), 'integrity check failed')


def clone(source, target):
    with closing(sqlite3.connect(source)) as src, closing(sqlite3.connect(target)) as dst:
        src.backup(dst)


def run(directory):
    chain, plan = fixture()
    primary = directory / 'canonical.sqlite'
    seed(primary, chain)
    initial = archive(chain)
    check({digest('only-1'), digest('only-1873')} <= initial[3], 'inclusive age boundary fixture')
    check(digest('only-1874') not in initial[3], 'immature boundary fixture')
    with closing(database(primary)) as db:
        verify(db, chain, initial)
    rows = []
    for index, (direction, b) in enumerate(plan):
        after = chain + [b] if direction == 'connect' else chain[:-1]
        before_state, after_state = archive(chain), archive(after)
        if index == 0:
            check(digest('only-1') not in after_state[3], 'expired boundary fixture')
            check(digest('only-1874') in after_state[3], 'newly mature boundary fixture')
        if index == 3:
            check(after_state == initial, 'fork rewind fixture')
        points = CONNECT if direction == 'connect' else DISCONNECT
        for point in points:
            with tempfile.TemporaryDirectory(dir=directory) as case_dir:
                case = Path(case_dir) / 'index.sqlite'
                clone(primary, case)
                proc = subprocess.run([sys.executable, str(Path(__file__).resolve()), '--worker',
                                       str(case), str(index), point], capture_output=True, text=True, timeout=30)
                check(proc.returncode == CRASH_EXIT, f'{index}/{point}: {proc.returncode} {proc.stderr}')
                wal = Path(str(case) + '-wal')
                wal_bytes = wal.stat().st_size if wal.exists() else 0
                committed = point == 'commit'
                recovered = after if committed else chain
                started = time.perf_counter_ns()
                with closing(database(case)) as db:
                    recovered_tip = tip(db)
                    open_ns = time.perf_counter_ns() - started
                    check(recovered_tip == (len(recovered), recovered[-1].id), 'recovered tip mismatch')
                    verify(db, recovered, after_state if committed else before_state)
                    retry = update(db, direction, b)
                    check(retry == ('already_applied' if committed else 'applied'), 'retry mismatch')
                with closing(database(case)) as db:
                    verify(db, after, after_state)
                rows.append({'step': index, 'operation': direction, 'block_id': b.id.hex(),
                             'height': b.height, 'exit_after': point, 'retry': retry,
                             'observed_tip_id': recovered_tip[1].hex(), 'tip_height': recovered_tip[0],
                             'wal_bytes_before_reopen': wal_bytes, 'open_configure_and_tip_ns': open_ns,
                             'eligible_digests_after_retry': len(after_state[3]),
                             'undo_rows_after_retry': len(after_state[2])})
        with closing(database(primary)) as db:
            check(update(db, direction, b) == 'applied', 'canonical replay mismatch')
            verify(db, after, after_state)
        chain = after
    check(len(rows) == 42, 'incomplete crash matrix')
    return rows


def main():
    if len(sys.argv) == 5 and sys.argv[1] == '--worker':
        _, plan = fixture()
        direction, b = plan[int(sys.argv[3])]
        with closing(database(sys.argv[2])) as db:
            update(db, direction, b, sys.argv[4])
        raise RuntimeError('worker missed its exit point')
    check(len(sys.argv) == 1, 'unexpected arguments')
    with tempfile.TemporaryDirectory(prefix='sitoshi-rb4-') as directory:
        rows = run(Path(directory))
    report = {'status': 'PASS', 'scope': 'SQLite WAL FULL, single writer, process exit, age eligibility only',
              'tip_convention': 'Observed markers through tip T serve opening queries for candidate block T+1.',
              'fixture': 'Synthetic block identifiers and reserve markers. Prefix bulk-loaded before first expiry.',
              'sqlite': sqlite3.sqlite_version, 'python': platform.python_version(), 'platform': platform.platform(),
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'writer_exits': len(rows), 'already_committed_retries': sum(r['retry'] == 'already_applied' for r in rows),
              'median_open_configure_and_tip_ns': statistics.median(r['open_configure_and_tip_ns'] for r in rows),
              'rows': rows}
    root = Path(__file__).resolve().parents[2]
    dest = root / 'benchmarks' / 'rb4_sqlite_reorg_recovery.json'
    data = (json.dumps(report, indent=2, sort_keys=True) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=dest.parent, delete=False) as tmp:
        temp_path = Path(tmp.name)
        tmp.write(data)
    try:
        os.replace(temp_path, dest)
    finally:
        temp_path.unlink(missing_ok=True)
    print(json.dumps({'status': report['status'], 'writer_exits': len(rows),
                      'already_committed_retries': report['already_committed_retries'],
                      'median_open_configure_and_tip_ns': report['median_open_configure_and_tip_ns'],
                      'dataset': dest.relative_to(root).as_posix(), 'sha256': hashlib.sha256(dest.read_bytes()).hexdigest()}))


if __name__ == '__main__':
    main()
