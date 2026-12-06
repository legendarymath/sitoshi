"""Reuse the last public top path in a stock SLH-DSA-SHA2-128s wallet.

A record contains the previous top leaf index, its public WOTS+ leaf and its
nine authentication nodes. Authenticate the record against the enrolled root.
It then supplies the old leaf, its siblings and each ancestor on that branch.
Generate the missing sibling subtrees for the next payment from the secret seed.
The wallet can discard or roll back this record at any point.
"""
import hashlib
import json
import os
import platform
import statistics
import struct
import time
from collections import Counter

import oqs


N = 16
HEIGHT = 9
LEAVES = 1 << HEIGHT
PATH_BYTES = HEIGHT * N
RECORD_BYTES = 2 + N + PATH_BYTES
TOP_PREFIX = bytes([6]) + bytes(8)  # layer 6, tree address 0


def require(condition, message):
    if not condition:
        raise ValueError(message)


class TopTree:
    def __init__(self, secret_seed, public_key):
        self.secret_seed = secret_seed
        self.root = public_key[N:]
        self.prefix = hashlib.sha256(public_key[:N] + bytes(64 - N))
        self.leaf_calls = 0

    def digest(self, kind, first, second, third, data):
        state = self.prefix.copy()
        state.update(TOP_PREFIX + struct.pack('>BIII', kind, first, second, third))
        state.update(data)
        return state.digest()[:N]

    def leaf(self, index):
        self.leaf_calls += 1
        endpoints = bytearray()
        for chain in range(35):
            value = self.digest(5, index, chain, 0, self.secret_seed)
            for step in range(15):
                value = self.digest(0, index, chain, step, value)
            endpoints.extend(value)
        return self.digest(1, index, 0, 0, endpoints)

    def parent(self, height, index, left, right):
        return self.digest(2, 0, height, index, left + right)

    def subtree(self, height, index):
        if height == 0:
            return self.leaf(index)
        left = self.subtree(height - 1, 2 * index)
        right = self.subtree(height - 1, 2 * index + 1)
        return self.parent(height, index, left, right)

    def authenticate(self, record):
        if len(record) != RECORD_BYTES:
            return None
        index = int.from_bytes(record[:2], 'big')
        if index >= LEAVES:
            return None
        value = record[2:2 + N]
        nodes = {(0, index): value}
        for height in range(HEIGHT):
            start = 2 + N + height * N
            sibling = record[start:start + N]
            nodes[height, index ^ 1] = sibling
            left, right = (sibling, value) if index & 1 else (value, sibling)
            index >>= 1
            value = self.parent(height + 1, index, left, right)
            nodes[height + 1, index] = value
        return nodes if value == self.root else None

    def payment_path(self, index, previous):
        before = self.leaf_calls
        nodes = self.authenticate(previous) if previous is not None else None
        used_record = nodes is not None
        if nodes is None:
            nodes = {}
        path = bytearray()
        for height in range(HEIGHT):
            sibling_index = (index >> height) ^ 1
            value = nodes.get((height, sibling_index))
            if value is None:
                value = self.subtree(height, sibling_index)
            path.extend(value)
        sibling_leaves = self.leaf_calls - before
        # Both timing arms derive the current public leaf and authenticate the
        # replacement record. This extra leaf is excluded from sibling_leaves.
        record = index.to_bytes(2, 'big') + self.leaf(index) + bytes(path)
        require(self.authenticate(record) is not None, 'new path misses enrolled root')
        return record, sibling_leaves, used_record


def top_index(public_key, message, signature):
    # Pure FIPS 205, empty context. H_msg uses MGF1-SHA256. The FORS digest
    # occupies 21 bytes, followed by a 54-bit tree index in seven bytes.
    randomizer = signature[:N]
    digest = hashlib.sha256(randomizer + public_key + bytes(2) + message).digest()
    first_block = hashlib.sha256(randomizer + public_key[:N] + digest + bytes(4)).digest()
    tree = int.from_bytes(first_block[21:28], 'big') & ((1 << 54) - 1)
    return tree >> 45


def predicted_cost(previous, current):
    difference = previous ^ current
    if difference == 0:
        return 0
    # Above the highest differing bit, the two paths share siblings. At the
    # split, the old branch supplies the sibling. Only lower levels cost leaves.
    return (1 << (difference.bit_length() - 1)) - 1


def exhaustive_cost():
    histogram = Counter()
    for previous in range(LEAVES):
        known = {(0, previous)}
        for height in range(HEIGHT):
            known.add((height, (previous >> height) ^ 1))
            known.add((height + 1, previous >> (height + 1)))
        for current in range(LEAVES):
            actual = sum(1 << h for h in range(HEIGHT)
                         if (h, (current >> h) ^ 1) not in known)
            require(actual == predicted_cost(previous, current), 'pair cost mismatch')
            histogram[actual] += 1
    require(sum(histogram.values()) == LEAVES ** 2, 'incomplete panel')
    return dict(sorted(histogram.items()))


def timed_path(tree, index, record):
    start = time.thread_time_ns()
    result = tree.payment_path(index, record)
    return result, time.thread_time_ns() - start


def check_damaged_records(tree, record):
    # Exercise every byte position, including both index bytes. No secret
    # subtree work is needed to decide whether to discard the old record.
    for offset in range(len(record)):
        changed = bytearray(record)
        changed[offset] ^= 1
        require(tree.authenticate(bytes(changed)) is None, 'accepted changed record')
    for malformed in (b'', record[:-1], record + bytes(1)):
        require(tree.authenticate(malformed) is None, 'accepted malformed length')


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    histogram = exhaustive_cost()
    names = oqs.get_enabled_sig_mechanisms()
    mechanism = next(name for name in names if name.upper().replace('-', '_') == 'SLH_DSA_PURE_SHA2_128S')
    rows = []
    ratios = []
    foreign_record = None
    fallback_cases = []
    for key_number in range(2):
        with oqs.Signature(mechanism) as signer:
            pk = signer.generate_keypair()
            secret = signer.export_secret_key()
            require(len(pk) == 32 and len(secret) == 64 and secret[32:] == pk, 'key layout')
            tree = TopTree(secret[:N], pk)
            previous = None
            previous_index = None
            oldest = None
            for payment in range(8):
                message = hashlib.sha256(b'Sitoshi/SLH/previous-payment/v1' + bytes([key_number, payment])).digest()
                signature = signer.sign(message)
                require(len(signature) == 7856 and signer.verify(message, signature, pk), 'stock signature')
                index = top_index(pk, message, signature)
                order = ('direct', 'reuse') if (payment + key_number) % 2 == 0 else ('reuse', 'direct')
                results = {}
                times = {}
                for mode in order:
                    results[mode], times[mode] = timed_path(tree, index, previous if mode == 'reuse' else None)
                direct, direct_cost, direct_hit = results['direct']
                reused, reuse_cost, reuse_hit = results['reuse']
                require(direct == reused and reused[2 + N:] == signature[-PATH_BYTES:], 'stock path mismatch')
                require(direct_cost == LEAVES - 1 and not direct_hit, 'direct cost')
                expected = direct_cost if previous is None else predicted_cost(previous_index, index)
                require(reuse_cost == expected and reuse_hit == (previous is not None), 'reuse cost')
                rows.append(dict(key=key_number, payment=payment, previous_leaf=previous_index,
                                 leaf=index, order=order, sibling_leaves=reuse_cost, cpu_ns=times))
                if previous is not None:
                    ratios.append(times['reuse'] / times['direct'])
                if oldest is None:
                    oldest = reused
                    check_damaged_records(tree, oldest)
                if payment == 7:
                    cases = [('stale', oldest, True), ('missing', None, False),
                             ('damaged', oldest[:-1] + bytes([oldest[-1] ^ 1]), False)]
                    if foreign_record is not None:
                        cases.append(('other_key', foreign_record, False))
                    for name, candidate, expected_hit in cases:
                        restored, leaves, hit = tree.payment_path(index, candidate)
                        require(restored == direct and hit == expected_hit, 'restore ' + name)
                        rebuilt = signature[:-PATH_BYTES] + restored[2 + N:]
                        require(signer.verify(message, rebuilt, pk), 'stock restore verification')
                        fallback_cases.append(dict(key=key_number, case=name, sibling_leaves=leaves, record_used=hit))
                previous, previous_index = reused, index
            foreign_record = oldest
    print(json.dumps(dict(status='PASS', mechanism=mechanism, python=platform.python_version(),
                          arch=platform.machine(), cpu=cpu, liboqs=oqs.oqs_version(),
                          record_bytes=RECORD_BYTES, exhaustive_sibling_leaves=histogram,
                          paired_paths=rows, warm_pairs=len(ratios), median_warm_reuse_over_direct=statistics.median(ratios),
                          restore_cases=fallback_cases, scope='Python SHA-256 top-path CPU on one Linux core. Stock liboqs signs and verifies fresh disposable payments outside timing. The record stores public data only. Device flash I/O, total RAM, leakage and end-to-end signing latency remain unmeasured.')))


if __name__ == '__main__':
    main()
