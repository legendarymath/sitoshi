"""Test pre-funding receive-slot integrity on decoded Falcon public keys.

The owner provisions the current 32-byte root independently at enrollment.
The directory and key records may travel together on ordinary backup media.
The caller supplies its intended network, wallet, generation, branch and range.
A complete rollback of the owner's independent root is outside this experiment.
"""
import hashlib
import hmac
import json
import os
import statistics
import struct
import time
from dataclasses import dataclass, replace

import oqs


SCHEME = 'Falcon-padded-512'
KEY_BYTES = 897
PAGE_KEYS = 16
MAX_KEYS = 4096  # Bound this experimental wallet format's directory before hashing.
PAGE_TAG = b'Sitoshi/FalconReceivePage/v1\x00'
ROOT_TAG = b'Sitoshi/FalconReceiveDirectory/v1\x00'
TEST_TAG = b'Sitoshi/FalconReceiveFixture/v1\x00'


def sha(data):
    return hashlib.sha256(data).digest()


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


@dataclass(frozen=True)
class Scope:
    network: bytes
    wallet: bytes
    generation: int
    branch: int
    first: int
    count: int

    def wire(self):
        require(len(self.network) == len(self.wallet) == 32, 'identity length')
        require(1 <= self.count <= MAX_KEYS, 'range count')
        require(0 <= self.first <= 2**32 - self.count, 'receive range')
        require(all(0 <= x < 2**32 for x in (self.generation, self.branch)), 'scope integer')
        return self.network + self.wallet + struct.pack('>4I', self.generation, self.branch, self.first, self.count)


def enroll(scope, keys):
    context = scope.wire()
    require(len(keys) == scope.count and all(len(k) == KEY_BYTES for k in keys), 'enrollment shape')
    require(len(set(keys)) == len(keys), 'duplicate receive key at enrollment')
    entries = []
    for start in range(0, len(keys), PAGE_KEYS):
        page_number = start // PAGE_KEYS
        payload = b''.join(keys[start:start + PAGE_KEYS])
        entries.append(sha(PAGE_TAG + context + struct.pack('>I', page_number) + payload))
    directory = b''.join(entries)
    return sha(ROOT_TAG + context + directory), directory


def restore_key(scope, trusted_root, directory, index, load_page):
    context = scope.wire()
    require(len(trusted_root) == 32, 'root length')
    page_count = (scope.count + PAGE_KEYS - 1) // PAGE_KEYS
    require(len(directory) == 32 * page_count, 'directory length')
    directory = bytes(directory)
    require(hmac.compare_digest(sha(ROOT_TAG + context + directory), trusted_root), 'directory root')
    require(scope.first <= index < scope.first + scope.count, 'receive index')
    page, offset = divmod(index - scope.first, PAGE_KEYS)
    needed = min(PAGE_KEYS, scope.count - page * PAGE_KEYS)
    digest = hashlib.sha256(PAGE_TAG + context + struct.pack('>I', page))
    selected = None
    seen = 0
    for record in load_page(page):
        require(seen < needed and len(record) == KEY_BYTES, 'page shape')
        key = bytes(record)
        digest.update(key)
        if seen == offset:
            selected = key
        seen += 1
    require(seen == needed, 'incomplete page')
    entry = directory[32 * page:32 * (page + 1)]
    require(hmac.compare_digest(digest.digest(), entry), 'page digest')
    return selected  # Return the exact bytes hashed, without re-reading the backup.


def records_of(keys):
    def load(page):
        start = page * PAGE_KEYS
        return iter(keys[start:start + PAGE_KEYS])
    return load


def rejected(reason, operation):
    try:
        operation()
    except ValueError as error:
        require(str(error) == reason, f'expected {reason}, received {error}')
        return
    raise AssertionError(f'expected rejection for {reason}')


def fresh_keys(scope):
    keys = []
    with oqs.Signature(SCHEME) as verifier:
        for offset in range(scope.count):
            with oqs.Signature(SCHEME) as signer:
                key = signer.generate_keypair()
                challenge = sha(TEST_TAG + scope.wire() + struct.pack('>I', offset) + key)
                signature = signer.sign(challenge)
            require(len(key) == KEY_BYTES, 'unexpected native public key size')
            require(verifier.verify(challenge, signature, key), 'fixture possession check')
            keys.append(key)
    return keys


def check_controls(scope, keys):
    root, directory = enroll(scope, keys)
    index = scope.first
    load = records_of(keys)
    # Any intact record-local checksum travels with the key. This control uses
    # SHA256(key)[:4] on stock bytes to isolate that property from codec choice.
    checked = [(k, sha(k)[:4]) for k in keys]
    checked[0], checked[1] = checked[1], checked[0]
    require(all(hmac.compare_digest(sha(k)[:4], check) for k, check in checked), 'record-local control')
    swapped = [k for k, _ in checked]
    require(swapped[0] != keys[0], 'swap must change receive key')
    rejected('page digest', lambda: restore_key(scope, root, directory, index, records_of(swapped)))
    other_root, other_directory = enroll(scope, swapped)
    require(other_root != root, 'substitute directory fixture')

    def unexpected_read(page):
        raise AssertionError(f'read page {page} before authenticating directory and index')

    rejected('directory root', lambda: restore_key(scope, root, other_directory, index, unexpected_read))
    for change in (dict(generation=scope.generation - 1), dict(branch=1), dict(first=index + 1), dict(network=sha(b'other network')), dict(wallet=sha(b'other wallet')), dict(count=scope.count + 1)):
        other = replace(scope, **change)
        rejected('directory root', lambda: restore_key(other, root, directory, other.first, unexpected_read))
    rejected('directory length', lambda: restore_key(scope, root, directory[:-1], index, unexpected_read))
    rejected('receive index', lambda: restore_key(scope, root, directory, index - 1, unexpected_read))
    rejected('receive index', lambda: restore_key(scope, root, directory, index + scope.count, unexpected_read))
    last = index + scope.count - 1
    rejected('incomplete page', lambda: restore_key(scope, root, directory, last, records_of(keys[:-1])))
    rejected('page shape', lambda: restore_key(scope, root, directory, last, records_of(keys + [keys[0]])))
    rejected('page digest', lambda: restore_key(scope, root, directory, index, lambda page: load(page + 1)))
    mutable = bytearray(keys[0])

    def changing_source(page):
        require(page == 0, 'wrong page requested')
        yield mutable
        mutable[0] ^= 1
        yield from keys[1:PAGE_KEYS]

    require(restore_key(scope, root, directory, index, changing_source) == keys[0], 'returned mutable source')
    require(mutable != keys[0], 'mutation fixture')
    # Loss of a separate page need not disable a verified, intact page.
    require(restore_key(scope, root, directory, index, records_of(keys[:PAGE_KEYS])) == keys[0], 'page isolation')
    rejected('duplicate receive key at enrollment', lambda: enroll(scope, [keys[1]] + keys[1:]))


def measure(scope, keys):
    root, directory = enroll(scope, keys)
    load = records_of(keys)
    for offset, expected in enumerate(keys):
        require(restore_key(scope, root, directory, scope.first + offset, load) == expected, 'slot mismatch')
    samples = []
    for _ in range(15):
        start = time.perf_counter_ns()
        for offset in range(scope.count):
            restore_key(scope, root, directory, scope.first + offset, load)
        samples.append((time.perf_counter_ns() - start) / scope.count)
    local_checks = b''.join(sha(k)[:4] for k in keys)
    integrity_bytes = len(root) + len(directory)
    return {'keys': scope.count, 'root_B_separate': len(root), 'directory_B_in_backup': len(directory), 'integrity_B_total': integrity_bytes, 'record_local_checks_B': len(local_checks), 'manifest_minus_record_checks_B': integrity_bytes - len(local_checks), 'native_key_B_total': sum(map(len, keys)), 'median_warm_lookup_us': round(statistics.median(samples) / 1000, 3)}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    scope = Scope(sha(b'synthetic network'), os.urandom(32), 7, 0, 1000, 65)
    keys = fresh_keys(scope)
    check_controls(scope, keys)
    rows = [measure(replace(scope, count=n), keys[:n]) for n in (1, 8, 16, 17, 24, 25, 32, 33, 48, 49, 64, 65)]
    require(any(r['manifest_minus_record_checks_B'] > 0 for r in rows), 'missing small-wallet cost')
    require(any(r['manifest_minus_record_checks_B'] < 0 for r in rows), 'missing larger-wallet saving')
    print(json.dumps({'status': 'PASS', 'mechanism': SCHEME, 'cpu': cpu, 'verified_keypairs': len(keys), 'record_local_swap_accepted': True, 'pinned_slot_swap_rejected': True, 'rows': rows, 'scope': 'Incremental integrity storage with identical native keys and shared context. Lookup starts after key decoding. Timing excludes media I/O, address derivation and physical hardware signing. The owner must retain the authentic current root. Loss of the root or directory disables this restore path.'}, separators=(',', ':')))


if __name__ == '__main__':
    main()
