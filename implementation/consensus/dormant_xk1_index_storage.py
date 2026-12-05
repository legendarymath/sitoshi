"""Measure storage and reorg costs for DR-1 R4's first-exposure map."""

import argparse
import hashlib
import json
import os
import platform
import sqlite3
import statistics
import tempfile
import time
from pathlib import Path


INITIAL = 256
DEPTH = 32
FORK = INITIAL - DEPTH
SOURCE = Path(__file__).resolve()
VERIFY = 'python3 implementation/consensus/dormant_xk1_index_storage.py --output benchmarks/dormant_xk1_index_storage.json'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def identifier(family, height, ordinal):
    # Generate already-normalized, synthetic 20-byte identifiers outside timed regions.
    return hashlib.blake2s(f'{family}/{height}/{ordinal}'.encode(), digest_size=20).digest()


def make_blocks():
    common = [identifier('persistent', 0, i) for i in range(64)]

    def block(height, replacement):
        if height % 16 == 0:
            return ()
        if height % 16 == 8:
            return tuple(common)
        family = 'replacement' if replacement else 'original'
        fresh = [identifier(family, height, i) for i in range(192)]
        # Move a shared cohort by one block on the replacement branch. The
        # first cohort on that branch is new, and the last original cohort drops out.
        cohort_height = height - 1 if replacement else height
        shared = [identifier('cohort', cohort_height, i) for i in range(64)]
        return tuple(common + fresh + shared + fresh[:16])

    original = {h: block(h, False) for h in range(1, INITIAL + 1)}
    replacement = {h: block(h, True) for h in range(FORK + 1, INITIAL + 1)}
    return original, replacement


def replay(blocks):
    first = {}
    for height, keys in blocks.items():
        for key in keys:
            first.setdefault(key, height)
    return first


def open_db(path):
    db = sqlite3.connect(path)
    db.execute('PRAGMA synchronous=FULL')
    db.execute('PRAGMA cache_size=-8192')
    return db


def initialize(db, indexed):
    db.execute('PRAGMA page_size=4096')
    require(db.execute('PRAGMA journal_mode=DELETE').fetchone()[0] == 'delete', 'journal mode')
    with db:
        db.execute('CREATE TABLE exposure (key BLOB PRIMARY KEY, height INTEGER NOT NULL) WITHOUT ROWID')
        if indexed:
            db.execute('CREATE INDEX exposure_height ON exposure(height)')
        db.execute('CREATE TABLE chain_tip (id INTEGER PRIMARY KEY CHECK(id=1), height INTEGER NOT NULL, block_id TEXT NOT NULL)')
        db.execute('INSERT INTO chain_tip VALUES (1, 0, ?)', ('genesis',))


def transition(db, old, new):
    cursor = db.execute('UPDATE chain_tip SET height=?, block_id=? WHERE id=1 AND height=? AND block_id=?', (*new, *old))
    require(cursor.rowcount == 1, 'chain tip mismatch')


def connect(db, old, new, keys):
    with db:
        transition(db, old, new)
        db.executemany('INSERT INTO exposure(key,height) VALUES (?,?) ON CONFLICT(key) DO NOTHING', ((key, new[0]) for key in keys))


def disconnect(db, old, new):
    with db:
        transition(db, old, new)
        return db.execute('DELETE FROM exposure WHERE height=?', (old[0],)).rowcount


def verify_state(db, expected_tip, expected):
    require(db.execute('SELECT height,block_id FROM chain_tip WHERE id=1').fetchone() == expected_tip, 'stored tip mismatch')
    actual = dict(db.execute('SELECT key,height FROM exposure'))
    require(actual == expected, 'first-exposure mapping differs from chain replay')


def footprint(db, path, entries):
    page = db.execute('PRAGMA page_size').fetchone()[0]
    pages = db.execute('PRAGMA page_count').fetchone()[0]
    free = db.execute('PRAGMA freelist_count').fetchone()[0]
    size = path.stat().st_size
    require(page * pages == size, 'page count disagrees with file length')
    return {'file_length_B': size, 'page_size_B': page, 'pages': pages, 'free_pages': free, 'unique_identifiers': entries, 'file_B_per_identifier': size / entries}


def timing(samples):
    ordered = sorted(samples)
    return {'blocks': len(samples), 'total_ns': sum(samples), 'median_ns': statistics.median(samples), 'p95_nearest_rank_ns': ordered[(95 * len(ordered) + 99) // 100 - 1], 'max_ns': max(samples), 'per_block_ns_in_execution_order': samples}


def run(path, indexed, original, replacement, states):
    original_end, prefix_end, replacement_end = states
    db = open_db(path)
    try:
        initialize(db, indexed)
        plan = [row[3] for row in db.execute('EXPLAIN QUERY PLAN DELETE FROM exposure WHERE height=?', (INITIAL,))]
        tip = (0, 'genesis')
        append_times = []
        for height, keys in original.items():
            new = (height, f'A-{height}')
            start = time.perf_counter_ns()
            connect(db, tip, new, keys)
            append_times.append(time.perf_counter_ns() - start)
            tip = new
        verify_state(db, tip, original_end)
        initial_size = footprint(db, path, len(original_end))
    finally:
        db.close()

    db = open_db(path)
    try:
        verify_state(db, tip, original_end)
        removed = []
        rollback_times = []
        for height in range(INITIAL, FORK, -1):
            parent = (height - 1, f'A-{height - 1}')
            start = time.perf_counter_ns()
            deleted = disconnect(db, tip, parent)
            rollback_times.append(time.perf_counter_ns() - start)
            removed.append(deleted)
            tip = parent
        verify_state(db, tip, prefix_end)
        require(sum(removed) == len(original_end) - len(prefix_end), 'rollback count mismatch')
        fork_size = footprint(db, path, len(prefix_end))
        replacement_times = []
        for height, keys in replacement.items():
            new = (height, f'B-{height}')
            start = time.perf_counter_ns()
            connect(db, tip, new, keys)
            replacement_times.append(time.perf_counter_ns() - start)
            tip = new
    finally:
        db.close()

    db = open_db(path)
    try:
        verify_state(db, tip, replacement_end)
        require(db.execute('PRAGMA integrity_check').fetchone() == ('ok',), 'database integrity')
        final_size = footprint(db, path, len(replacement_end))
    finally:
        db.close()
    return {'height_index': indexed, 'delete_query_plan': plan, 'initial_connect': timing(append_times), 'disconnect': timing(rollback_times), 'replacement_connect': timing(replacement_times), 'rows_deleted_per_disconnected_block': removed, 'after_original': initial_size, 'at_fork': fork_size, 'after_replacement': final_size}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    original, replacement = make_blocks()
    prefix = {h: keys for h, keys in original.items() if h <= FORK}
    initial, fork, final = replay(original), replay(prefix), replay({**prefix, **replacement})
    retained = initial.keys() & final.keys()
    controls = {'same_first_height': sum(initial[k] == final[k] for k in retained), 'changed_first_height': sum(initial[k] != final[k] for k in retained), 'original_branch_only': len(initial.keys() - final.keys()), 'replacement_branch_only': len(final.keys() - initial.keys())}
    require(all(controls.values()), 'fixture failed to exercise a reorg control')
    runs = []
    with tempfile.TemporaryDirectory(prefix='sitoshi-xk1-') as tmp:
        for number, indexed in enumerate((False, True, True, False), 1):
            row = run(Path(tmp) / f'run-{number}.sqlite', indexed, original, replacement, (initial, fork, final))
            row['run_order'] = number
            runs.append(row)
    result = {'schema': 'sitoshi/dormant-xk1-index-storage/1', 'result': 'PASS', 'verify_cmd': VERIFY, 'source_sha256': hashlib.sha256(SOURCE.read_bytes()).hexdigest(), 'environment': {'platform': platform.platform(), 'python': platform.python_version(), 'sqlite': sqlite3.sqlite_version, 'journal': 'DELETE', 'synchronous': 'FULL', 'cache_setting_KiB': 8192}, 'workload': {'original_blocks': INITIAL, 'reorg_depth': DEPTH, 'original_identifier_occurrences': sum(map(len, original.values())), 'replacement_identifier_occurrences': sum(map(len, replacement.values())), 'logical_record_accounting_B': 24}, 'reorg_controls': controls, 'runs': runs, 'scope': 'Storage experiment using synthetic normalized identifiers, synthetic block identities and one SQLite writer. Each timed block includes its tip update and transaction commit. Verification scans and database opens are outside the timers. File length includes tables, indexes and free pages at committed boundaries. The operating system page cache is uncontrolled. Bitcoin Core integration, point extraction, mainnet key frequency, peak journal space and power-loss behavior require separate measurements.'}
    encoded = json.dumps(result, indent=2, allow_nan=False) + '\n'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=args.output.parent, delete=False) as out:
            staged = Path(out.name)
            try:
                out.write(encoded)
                out.flush()
                os.fsync(out.fileno())
            except BaseException:
                staged.unlink(missing_ok=True)
                raise
        try:
            os.replace(staged, args.output)
        finally:
            staged.unlink(missing_ok=True)
    print(encoded, end='')


if __name__ == '__main__':
    main()
