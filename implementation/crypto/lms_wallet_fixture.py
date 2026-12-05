"""RFC 8554 LMS/HSS wire and signing-journal fixture. Run with Python 3.

Uses disposable keys and ordinary messages. The journal test simulates process
exit after commit. Physical storage durability and Bitcoin sighash integration
require separate tests. No signature is issued from a restored journal.
"""

import hashlib
import json
import os
import secrets
import shutil
import sqlite3
import subprocess
import sys
import tempfile
from contextlib import closing
from pathlib import Path


LMS = 5  # LMS_SHA256_M32_H5
LMOTS = 4  # LMOTS_SHA256_N32_W8
N = 32
P = 34
HEIGHT = 5
LEAVES = 1 << HEIGHT
EXIT_AFTER_RESERVATION = 75


def u32(value):
    return value.to_bytes(4, 'big')


def digest(data):
    return hashlib.sha256(data).digest()


def coefficients(prefix, randomizer, message):
    message_hash = digest(prefix + b'\x81\x81' + randomizer + message)
    checksum = sum(255 - digit for digit in message_hash)
    return message_hash + checksum.to_bytes(2, 'big')


def chain(prefix, index, start, stop, value):
    chain_id = prefix + index.to_bytes(2, 'big')
    for step in range(start, stop):
        value = digest(chain_id + bytes([step]) + value)
    return value


def private_element(seed, prefix, index):
    return digest(prefix + index.to_bytes(2, 'big') + b'\xff' + seed)


def make_tree(seed, identifier):
    nodes = [b''] * (2 * LEAVES)
    for q in range(LEAVES):
        prefix = identifier + u32(q)
        ends = [chain(prefix, i, 0, 255, private_element(seed, prefix, i)) for i in range(P)]
        ots_key = digest(prefix + b'\x80\x80' + b''.join(ends))
        leaf = LEAVES + q
        nodes[leaf] = digest(identifier + u32(leaf) + b'\x82\x82' + ots_key)
    for node in range(LEAVES - 1, 0, -1):
        nodes[node] = digest(identifier + u32(node) + b'\x83\x83' + nodes[2 * node] + nodes[2 * node + 1])
    return nodes


def sign_reserved_leaf(seed, identifier, nodes, q, message):
    prefix = identifier + u32(q)
    randomizer = secrets.token_bytes(N)
    digits = coefficients(prefix, randomizer, message)
    values = [chain(prefix, i, 0, digit, private_element(seed, prefix, i)) for i, digit in enumerate(digits)]
    path = []
    node = LEAVES + q
    while node > 1:
        path.append(nodes[node ^ 1])
        node //= 2
    return u32(q) + u32(LMOTS) + randomizer + b''.join(values) + u32(LMS) + b''.join(path)


def verify_lms(public, signature, message):
    type_offset = 8 + N + P * N
    path_offset = type_offset + 4
    if len(public) != 56 or public[:8] != u32(LMS) + u32(LMOTS):
        return False
    if len(signature) != path_offset + HEIGHT * N:
        return False
    q = int.from_bytes(signature[:4], 'big')
    if q >= LEAVES or signature[4:8] != u32(LMOTS) or signature[type_offset:path_offset] != u32(LMS):
        return False
    identifier = public[8:24]
    prefix = identifier + u32(q)
    digits = coefficients(prefix, signature[8:8 + N], message)
    endpoints = []
    for i, digit in enumerate(digits):
        offset = 8 + N + i * N
        endpoints.append(chain(prefix, i, digit, 255, signature[offset:offset + N]))
    ots_key = digest(prefix + b'\x80\x80' + b''.join(endpoints))
    node = LEAVES + q
    value = digest(identifier + u32(node) + b'\x82\x82' + ots_key)
    for offset in range(path_offset, len(signature), N):
        sibling = signature[offset:offset + N]
        children = sibling + value if node % 2 else value + sibling
        node //= 2
        value = digest(identifier + u32(node) + b'\x83\x83' + children)
    return value == public[24:]


def verify_single_level_hss(public, signature, message):
    return (public[:4] == u32(1) and signature[:4] == u32(0)
            and verify_lms(public[4:], signature[4:], message))


def reserve(path, key_id):
    with closing(sqlite3.connect(path.as_uri() + '?mode=rw', uri=True)) as db:
        db.execute('PRAGMA synchronous=FULL')
        with db:
            db.execute('BEGIN IMMEDIATE')
            row = db.execute('SELECT next_q FROM signer WHERE key_id = ?', (key_id,)).fetchone()
            if row is None:
                raise ValueError('journal does not contain this key')
            q = row[0]
            if not 0 <= q < LEAVES:
                raise OverflowError('no signing index available')
            db.execute('UPDATE signer SET next_q = ? WHERE key_id = ?', (q + 1, key_id))
    return q


def peek(path, key_id):
    with closing(sqlite3.connect(path.as_uri() + '?mode=ro', uri=True)) as db:
        return db.execute('SELECT next_q FROM signer WHERE key_id = ?', (key_id,)).fetchone()[0]


def exercise(directory):
    seed = secrets.token_bytes(N)
    identifier = secrets.token_bytes(16)
    nodes = make_tree(seed, identifier)
    public = u32(LMS) + u32(LMOTS) + identifier + nodes[1]
    hss_public = u32(1) + public
    key_id = digest(public)
    live = directory / 'live.sqlite'
    snapshot = directory / 'backup.sqlite'
    restored = directory / 'restored.sqlite'
    with closing(sqlite3.connect(live)) as db:
        with db:
            db.execute('CREATE TABLE signer (key_id BLOB PRIMARY KEY, next_q INTEGER NOT NULL)')
            db.execute('INSERT INTO signer VALUES (?, 0)', (key_id,))

    first = reserve(live, key_id)
    first_sig = sign_reserved_leaf(seed, identifier, nodes, first, b'first authorization')
    assert verify_lms(public, first_sig, b'first authorization')
    with closing(sqlite3.connect(live)) as src, closing(sqlite3.connect(snapshot)) as dst:
        src.backup(dst)
    before_exit = peek(live, key_id)
    child = subprocess.run([sys.executable, str(Path(__file__).resolve()), '--reserve-and-exit', str(live), key_id.hex()], check=False)
    assert child.returncode == EXIT_AFTER_RESERVATION
    assert peek(live, key_id) == before_exit + 1

    resumed = reserve(live, key_id)
    message = b'authorization after reopening the journal'
    signature = sign_reserved_leaf(seed, identifier, nodes, resumed, message)
    hss_signature = u32(0) + signature
    assert verify_lms(public, signature, message)
    assert verify_single_level_hss(hss_public, hss_signature, message)
    assert not verify_single_level_hss(hss_public, hss_signature, message + b'!')
    assert not verify_single_level_hss(hss_public, hss_signature[:-1], message)
    changed_path = signature[:-1] + bytes([signature[-1] ^ 1])
    assert not verify_lms(public, changed_path, message)
    assert (len(public), len(signature), len(hss_public), len(hss_signature)) == (56, 1292, 60, 1296)

    # Inspect the restored next index without issuing a signature from it.
    shutil.copyfile(snapshot, restored)
    restored_next = peek(restored, key_id)
    assert first < before_exit == restored_next < resumed
    for expected in range(resumed + 1, LEAVES):
        assert reserve(live, key_id) == expected
    try:
        reserve(live, key_id)
    except OverflowError:
        pass
    else:
        raise AssertionError('journal allowed reservation after exhaustion')
    assert peek(live, key_id) == LEAVES
    return {
        'parameters': ['LMS_SHA256_M32_H5', 'LMOTS_SHA256_N32_W8'],
        'raw_lms': {'public_key_B': len(public), 'signature_B': len(signature)},
        'single_level_hss': {'public_key_B': len(hss_public), 'signature_B': len(hss_signature)},
        'hss_signature_exceeds_520_B_initial_stack_item': len(hss_signature) > 520,
        'first_signed_index': first, 'committed_index_before_process_exit': before_exit,
        'next_signed_index_from_live_journal': resumed, 'next_index_in_restored_snapshot': restored_next,
        'reservation_capacity': LEAVES, 'exhaustion_refused': True,
        'scope': 'Python signer and verifier in the same fixture. Wire sizes exclude Bitcoin framing. Backup restored on host storage. No device measurements or independent interoperability result.'
    }


if __name__ == '__main__':
    if sys.argv[1:2] == ['--reserve-and-exit'] and len(sys.argv) == 4:
        reserve(Path(sys.argv[2]), bytes.fromhex(sys.argv[3]))
        os._exit(EXIT_AFTER_RESERVATION)
    if len(sys.argv) != 1:
        raise SystemExit('unexpected arguments')
    with tempfile.TemporaryDirectory() as temp:
        print(json.dumps(exercise(Path(temp).resolve()), indent=2))
