"""Test wallet recovery when XMSS reservations are absent from a backup.

An index is consumed as soon as it is reserved. A reservation need never
produce a public signature. The XMSS portion checks allocation only. The
ML-DSA control generates and verifies signatures using a restored secret.
"""
import json
import sqlite3
import tempfile
from contextlib import closing
from pathlib import Path

import oqs
import z3


CAPACITY = 1 << 10
# Public root from Turn 52. This fixture uses one fixed XMSS profile.
ROOT = bytes.fromhex('2de33496d04839a794c3cf2856d69e1c9bfba41362059aa22826e4ca312db9d9')


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def prove_recovery_rule():
    # The true frontier h is the first index never reserved. The same backup
    # and chain view can coexist with any h from the saved frontier to b.
    # b is a trusted *upper* bound on h at recovery. With only a stale
    # backup, b is the capacity. All old writers must use the same allocator
    # or be fenced before a recovered signer takes ownership of the range.
    saved, b, h, candidate = z3.Ints('saved upper_bound actual_frontier candidate')
    domain = z3.And(saved >= 0, saved <= b, b <= CAPACITY,
                    candidate >= 0, candidate < CAPACITY)
    always_unused = z3.ForAll([h], z3.Implies(z3.And(saved <= h, h <= b), candidate >= h))

    def check(*constraints):
        solver = z3.Solver()
        solver.set(timeout=10000)
        solver.add(domain, *constraints)
        result = solver.check()
        require(result != z3.unknown, solver.reason_unknown())
        return str(result)

    answers = {
        'counterexample_to_safe_iff_candidate_at_or_above_upper_bound':
            check(always_unused != (candidate >= b)),
        'universally_unused_index_with_only_stale_backup':
            check(saved == 1, b == CAPACITY, always_unused),
        'last_index_if_one_unused_index_is_independently_guaranteed':
            check(saved == 1, b == CAPACITY - 1, candidate == CAPACITY - 1, always_unused),
    }
    require(list(answers.values()) == ['unsat', 'unsat', 'sat'], str(answers))
    return answers


class RecoveryBlocked(Exception):
    pass


def enroll_fixture(path, frontier):
    # Enrollment is separate from recovery. A missing store cannot enroll
    # itself at frontier zero during a restore.
    require(not path.exists(), 'fixture enrollment requires a new path')
    with closing(sqlite3.connect(path)) as db:
        db.execute('CREATE TABLE signer (root BLOB PRIMARY KEY, frontier INTEGER NOT NULL CHECK(frontier BETWEEN 0 AND 1024))')
        db.execute('INSERT INTO signer VALUES (?, ?)', (ROOT, frontier))
        db.commit()


def reserve(path, root):
    uri = path.resolve().as_uri() + '?mode=rw'
    try:
        with closing(sqlite3.connect(uri, uri=True, isolation_level=None)) as db:
            db.execute('PRAGMA synchronous=FULL')
            db.execute('BEGIN IMMEDIATE')
            row = db.execute('SELECT frontier FROM signer WHERE root = ?', (root,)).fetchone()
            if row is None:
                raise RecoveryBlocked('unknown root')
            index = row[0]
            if index == CAPACITY:
                raise RecoveryBlocked('exhausted')
            require(type(index) is int and 0 <= index < CAPACITY, 'invalid stored frontier')
            db.execute('UPDATE signer SET frontier = ? WHERE root = ?', (index + 1, root))
            db.commit()
            return index
    except sqlite3.Error as error:
        raise RecoveryBlocked('store unavailable') from error


def expect_block(path, root, reason):
    try:
        reserve(path, root)
    except RecoveryBlocked as error:
        require(str(error) == reason, f'expected {reason}, got {error}')
        return reason
    raise AssertionError(f'recovery should have blocked: {reason}')


def exercise_restores(directory):
    # Both wallet copies have the same stale metadata. No signature or chain
    # event is needed to advance the separate authoritative allocator.
    backup = json.dumps({'root': ROOT.hex(), 'saved_frontier': 1})
    def restored_reservation(store):
        metadata = json.loads(backup)
        return reserve(store, bytes.fromhex(metadata['root']))

    store = directory / 'surviving-allocator.sqlite'
    enroll_fixture(store, frontier=1)
    # The caller abandons this reservation after commit, before signing.
    lost_ack = restored_reservation(store)
    after_loss = restored_reservation(store)
    other_copy = restored_reservation(store)
    require([lost_ack, after_loss, other_copy] == [1, 2, 3], 'restored copies disagreed on ownership')
    missing = directory / 'absent-allocator.sqlite'
    missing_result = expect_block(missing, ROOT, 'store unavailable')
    require(not missing.exists(), 'restore accidentally created an allocator')
    foreign_root_result = expect_block(store, bytes(32), 'unknown root')
    require(restored_reservation(store) == 4, 'unknown root affected enrolled signer')

    nearly_full = directory / 'last-index.sqlite'
    enroll_fixture(nearly_full, frontier=CAPACITY - 1)
    last = restored_reservation(nearly_full)
    require(last == CAPACITY - 1, 'last unused index unavailable')
    return {'saved_wallet_frontier': json.loads(backup)['saved_frontier'],
            'committed_reservation_with_lost_ack': lost_ack,
            'next_index_after_restore': after_loss, 'index_for_second_restored_copy': other_copy,
            'missing_store': missing_result, 'wrong_root': foreign_root_result,
            'last_index': last, 'restore_after_last_index': expect_block(nearly_full, ROOT, 'exhausted')}


def mldsa_restore_control():
    profile = 'ML-DSA-44'
    before = b'Sitoshi backup fixture / before restore'
    after = b'Sitoshi backup fixture / after restore'
    with oqs.Signature(profile) as original:
        public_key = original.generate_keypair()
        backup = original.export_secret_key()
        first = original.sign(before)
    with oqs.Signature(profile, secret_key=backup) as restored:
        second = restored.sign(after)
    with oqs.Signature(profile) as verifier:
        require(verifier.verify(before, first, public_key), 'pre-restore signature failed')
        require(verifier.verify(after, second, public_key), 'post-restore signature failed')
        require(not verifier.verify(before, second, public_key), 'changed message verified')
    return {'profile': profile, 'public_key_B': len(public_key), 'exported_secret_B': len(backup),
            'signature_B_before_and_after': [len(first), len(second)], 'both_messages_verified': True}


def main():
    proofs = prove_recovery_rule()
    with tempfile.TemporaryDirectory() as directory:
        recovery = exercise_restores(Path(directory))
    print(json.dumps({'xmss_capacity': CAPACITY, 'z3_version': z3.get_version_string(),
                      'proofs': proofs, 'allocator_recovery': recovery,
                      'mldsa_export_restore': mldsa_restore_control(),
                      'scope': 'Prefix reservations under a fixed XMSS root. The SQLite control assumes one surviving, current allocator shared by all writers. Its own rollback and physical device failures are outside this test. ML-DSA uses a complete exported secret.'}, indent=2))
    print('PASS recovery frontier, backup copies, missing store, exhaustion and ML-DSA restore')


if __name__ == '__main__':
    main()
