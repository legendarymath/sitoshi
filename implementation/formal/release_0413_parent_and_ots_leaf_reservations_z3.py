"""Check R8.2 parent reservations and the separate XMSS/LMS one-use condition.

Run from any directory. Pass --archive to install the evidence paragraph after
all checks and a private Typst compilation. No funded wallet or key is used.
"""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import sqlite3
import subprocess
import sys
import tempfile
from contextlib import closing

import z3


ROOT = Path(__file__).resolve().parents[2]
R82 = ROOT / 'specs/drafts/sit_bip_0413_r8_2_wal_journal_change_anchor.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def replay_r82():
    run = subprocess.run([sys.executable, str(R82)], cwd=ROOT, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if run.returncode:
        raise RuntimeError(f'R8.2 exited {run.returncode}\n{run.stdout[-3500:]}')
    decoder = json.JSONDecoder()
    for match in re.finditer(r'(?m)^[ \t]*\{', run.stdout):
        try:
            report, _ = decoder.raw_decode(run.stdout, match.end() - 1)
        except ValueError:
            continue
        if report.get('status') == 'PASS' and 'R82_honest_live' in report.get('z3', {}):
            break
    else:
        raise RuntimeError(f'R8.2 result missing\n{run.stdout[-2000:]}')
    expected = {'R82_honest_live': 'sat', 'R82_zombie': 'unsat',
                'R82_kill': 'unsat', 'TXIDFIX3_zombie': 'sat'}
    require(all(report['z3'].get(k) == v for k, v in expected.items()), 'R8.2 solver replay changed')
    counts = re.search(r'TXIDFIX-3 admits (\d+)/(\d+), (\d+) children stranded; R8\.2 admits (\d+)', run.stdout)
    require(counts is not None, 'Missing R8.2 payment counts')
    admitted, tested, stranded, r82 = map(int, counts.groups())
    require(tested > 0 and tested == admitted == 3 * report['trials'] and stranded == 2 * tested and r82 == 0,
            f'R8.2 journal-gap replay changed: {counts.groups()}')
    return {'trials': report['trials'], 'tested': tested, 'R82_admitted': r82,
            'TXIDFIX3_admitted': admitted, 'TXIDFIX3_children_stranded': stranded,
            'source_sha256': hashlib.sha256(R82.read_bytes()).hexdigest()}


def prove():
    results = {}

    def check(name, expected, *conditions):
        solver = z3.Solver()
        solver.add(*conditions)
        result = solver.check()
        require(result == expected, f'{name}: expected {expected}, got {result}')
        results[name] = str(result)

    # Project the durable journal onto an arbitrary outpoint shared by two
    # requests. A release must hold every input, hence this particular one.
    # Positive IDs denote distinct fixed stripped parents; zero means empty.
    owner, first, owner2, first2, parent = z3.Ints('owner first owner2 first2 parent')

    def parent_inv(o, f):
        return z3.And(o >= 0, f >= 0, z3.Or(f == 0, f == o))

    hold = z3.And(parent > 0, z3.Or(owner == 0, owner == parent), owner2 == parent, first2 == first)
    publish = z3.And(parent > 0, owner == parent, owner2 == owner,
                     first2 == z3.If(first == 0, parent, first))
    idle = z3.And(owner2 == owner, first2 == first)
    check('parent_initial', z3.unsat, owner == 0, first == 0, z3.Not(parent_inv(owner, first)))
    check('parent_induction', z3.unsat, parent_inv(owner, first), z3.Or(hold, publish, idle),
          z3.Not(parent_inv(owner2, first2)))
    check('conflicting_release', z3.unsat, parent_inv(owner, first), publish, first > 0, parent != first)
    check('first_reservation_reachable', z3.sat, owner == 0, first == 0, hold, owner2 > 0)
    check('first_release_reachable', z3.sat, owner == 1, first == 0, publish, first2 == 1)
    check('identical_parent_retry', z3.sat, owner == 1, first == 1, publish, parent == 1)

    # Project onto one public tree identity and leaf index. A durable debit
    # grants one volatile invocation permit. Losing a permit on restart is
    # safe but can cost a leaf. Reading cached signature bytes grants none.
    used, permit, calls, used2, permit2, calls2 = z3.Ints('used permit calls used2 permit2 calls2')

    def leaf_inv(u, p, c):
        return z3.And(u >= 0, u <= 1, p >= 0, c >= 0, p + c <= u)

    debit = z3.And(used == 0, used2 == 1, permit2 == 1, calls2 == calls)
    sign = z3.And(permit == 1, used2 == used, permit2 == 0, calls2 == calls + 1)
    restart = z3.And(used2 == used, permit2 == 0, calls2 == calls)
    replay = z3.And(used2 == used, permit2 == permit, calls2 == calls)
    check('leaf_initial', z3.unsat, used == 0, permit == 0, calls == 0, z3.Not(leaf_inv(used, permit, calls)))
    check('leaf_induction', z3.unsat, leaf_inv(used, permit, calls), z3.Or(debit, sign, restart, replay),
          z3.Not(leaf_inv(used2, permit2, calls2)))
    check('leaf_second_invocation', z3.unsat, leaf_inv(used, permit, calls), calls >= 1, sign)
    check('leaf_first_debit_reachable', z3.sat, used == 0, permit == 0, calls == 0, debit, permit2 == 1)
    check('leaf_first_invocation_reachable', z3.sat, used == 1, permit == 1, calls == 0, sign, calls2 == 1)
    return results


def open_wallet(path):
    db = sqlite3.connect(path)
    db.execute('PRAGMA synchronous=FULL')
    return db


def initialize(path):
    with closing(open_wallet(path)) as db, db:
        db.execute('CREATE TABLE reservations (coin TEXT PRIMARY KEY, parent TEXT NOT NULL)')
        db.execute('CREATE TABLE leaves (tree TEXT NOT NULL, slot INTEGER NOT NULL, PRIMARY KEY(tree, slot))')


def reserve(path, coin, parent):
    # One durable transaction per input. Closing every connection also tests
    # retries with no surviving in-memory ownership map.
    with closing(open_wallet(path)) as db, db:
        db.execute('INSERT INTO reservations VALUES (?, ?) ON CONFLICT(coin) DO NOTHING', (coin, parent))
        row = db.execute('SELECT parent FROM reservations WHERE coin=?', (coin,)).fetchone()
        return row == (parent,)


def debit_leaf(path, tree, slot):
    with closing(open_wallet(path)) as db, db:
        change = db.execute('INSERT INTO leaves VALUES (?, ?) ON CONFLICT(tree, slot) DO NOTHING', (tree, slot))
        return change.rowcount == 1


def wallet_checks(folder):
    cases = [('one_shared', ('a', 's'), ('s', 'b')),
             ('opposite_order', ('x', 'y'), ('y', 'x')),
             ('disjoint', ('a', 'b'), ('c', 'd'))]
    outcomes = {}
    for label, left, right in cases:
        counts = [0, 0, 0]
        for number, left_slots in enumerate(itertools.combinations(range(4), 2)):
            path = folder / f'{label}-{number}.db'
            initialize(path)
            requests = (left, right)
            progress = [0, 0]
            active = [True, True]
            for step in range(4):
                actor = 0 if step in left_slots else 1
                if active[actor]:
                    coin = requests[actor][progress[actor]]
                    active[actor] = reserve(path, coin, str(actor))
                    progress[actor] += int(active[actor])
            completed = sum(p == 2 for p in progress)
            counts[completed] += 1
        outcomes[label] = dict(zip(('neither', 'one', 'both'), counts))
    require(outcomes['one_shared']['one'] == 6, 'Single shared input lost exclusion or progress')
    require(outcomes['opposite_order']['both'] == 0 and outcomes['opposite_order']['neither'] > 0,
            'Expected split reservations to preserve exclusion and sometimes stall both parents')
    require(outcomes['disjoint']['both'] == 6, 'Disjoint payments should both finish')
    path = folder / 'retry.db'
    initialize(path)
    require(reserve(path, 'coin', 'parent') and reserve(path, 'coin', 'parent'), 'Exact parent retry failed')
    require(not reserve(path, 'coin', 'different'), 'Ownership changed on reopen')
    require(debit_leaf(path, 'tree-A', 7), 'Fresh leaf denied')
    require(not debit_leaf(path, 'tree-A', 7), 'Reopen reissued the leaf permit')
    require(debit_leaf(path, 'tree-A', 8) and debit_leaf(path, 'tree-B', 7), 'Distinct leaves collided')
    return outcomes


def archive(replay, outcomes):
    marker = '// release-0413-parent-and-leaf-reservations-v1'
    stalls = outcomes['opposite_order']['neither']
    paragraph = f'''{marker}
== Wallet retries and one-time signing leaves

The R8.2 replay admitted zero of {replay['tested']} tested parents with journal gaps. TXIDFIX-3 admitted all {replay['tested']} and stranded {replay['TXIDFIX3_children_stranded']} children. This comparison uses the wallet assumptions of the R8.2 fixture.

For an outpoint with a complete signing history on one authoritative signer, Z3 checked that reserving each input durably for its fixed parent before release excludes a conflicting parent. In the SQLite fixture, both disjoint requests completed in all six schedules. When two parents acquired the same two inputs in opposite orders, neither completed in {stalls} of six schedules. Partial reservations therefore need a progress policy before this pattern can serve as wallet guidance.

For XMSS or LMS, the scarce resource is a leaf of a particular signing tree. The separate Z3 model permits one signing invocation per durable leaf debit. A restart may waste an unused permit. A wallet may resend previously saved signature bytes without invoking the signer again. These checks assume atomic durable writes and one authoritative store. Restoring an earlier store or using an undeclared clone falls outside the proof. The stateful-wallet rejection and independent R8.2 review remain in force.
'''
    original = DRAFT.read_bytes()
    section = paragraph.encode('utf-8')
    if marker.encode() in original:
        require(section in original, 'Existing archive section differs from this replay')
        return 'already recorded'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
        candidate = Path(tmp.name)
    try:
        candidate.write_bytes(original + b'\n\n' + section)
        shutil.copymode(DRAFT, candidate)
        with tempfile.TemporaryDirectory() as out:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(out) / 'check.pdf')], check=True)
        require(DRAFT.read_bytes() == original, 'Archive changed during compilation')
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated after private compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    proofs = prove()
    with tempfile.TemporaryDirectory() as folder:
        schedules = wallet_checks(Path(folder))
    replay = replay_r82()
    digest = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    require(digest == PUBLIC_HASH, 'Public v0.7 SHA-256 mismatch')
    result = {'status': 'PASS', 'z3_version': z3.get_version_string(), 'z3': proofs,
              'sqlite_version': sqlite3.sqlite_version, 'schedules': schedules, 'R82_replay': replay,
              'public_v07_sha256': digest, 'scope': 'Wallet admission and invocation counts on one authoritative store. SQLite connections reopened between operations. Physical power failure, stale snapshots, independent signers and signature security are outside this test.'}
    if args.archive:
        result['archive'] = archive(replay, schedules)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
