"""Recover a SHA2-128s top XMSS path from an untrusted prior-payment record.

The helper reads a prior ordinary pure-mode signature and its signed message.
The restored signer needs only its key and the packed record. A record is an
optional computation aid. The public root authenticates its nodes independently
of who supplies it or whether the earlier transaction was confirmed.
"""
import hashlib
import json
import os
import statistics
import struct
import time

import oqs


ALG = 'SLH_DSA_PURE_SHA2_128S'
N = 16
HEIGHT = 9
LEAVES = 1 << HEIGHT
TOP_LAYER = 6
SIGNATURE_BYTES = 7856
PATH_BYTES = HEIGHT * N


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def signature_record(pk, message, signature):
    """Extract the top index and authentication nodes from a pure-mode signature."""
    check(len(pk) == 2 * N and len(signature) == SIGNATURE_BYTES, 'stock dimensions')
    randomness = signature[:N]
    # Pure SLH-DSA, empty context. SHA2-128s needs only MGF1 counter zero.
    inner = digest(randomness + pk + b'\x00\x00' + message)
    expanded = digest(randomness + pk[:N] + inner + bytes(4))
    # H_msg assigns 21 bytes to FORS, then seven bytes to the 54-bit tree.
    tree = int.from_bytes(expanded[21:28], 'big') & ((1 << 54) - 1)
    top_index = tree >> 45
    return top_index.to_bytes(2, 'big') + signature[-PATH_BYTES:]


class TopTree:
    def __init__(self, pk, sk_seed):
        self.root = pk[N:]
        self.sk_seed = sk_seed
        self.prefix = hashlib.sha256(pk[:N] + bytes(64 - N))
        self.leaf_calls = 0

    def hash_at(self, kind, keypair, field1, field2, data):
        # Compressed SHA2 address: top layer, tree zero, type and three u32s.
        address = struct.pack('>BQBIII', TOP_LAYER, 0, kind, keypair, field1, field2)
        state = self.prefix.copy()
        state.update(address)
        state.update(data)
        return state.digest()[:N]

    def leaf(self, index):
        self.leaf_calls += 1
        endpoints = bytearray()
        for chain in range(35):
            value = self.hash_at(5, index, chain, 0, self.sk_seed)
            for step in range(15):
                value = self.hash_at(0, index, chain, step, value)
            endpoints.extend(value)
        return self.hash_at(1, index, 0, 0, endpoints)

    def parent(self, height, index, left, right):
        return self.hash_at(2, 0, height, index, left + right)

    def authenticate(self, record):
        if len(record) != 2 + PATH_BYTES:
            raise ValueError('record length')
        index = int.from_bytes(record[:2], 'big')
        if index >= LEAVES:
            raise ValueError('leaf index')
        current = self.leaf(index)
        nodes = {(0, index): current}
        for height in range(HEIGHT):
            offset = 2 + N * height
            sibling = record[offset:offset + N]
            nodes[height, index ^ 1] = sibling
            left, right = (sibling, current) if index & 1 else (current, sibling)
            index >>= 1
            current = self.parent(height + 1, index, left, right)
            nodes[height + 1, index] = current
        if current != self.root:
            raise ValueError('public root mismatch')
        return nodes

    def path(self, target, known):
        def node(height, index):
            saved = known.get((height, index))
            if saved is not None:
                return saved
            if height == 0:
                return self.leaf(index)
            left = node(height - 1, 2 * index)
            right = node(height - 1, 2 * index + 1)
            return self.parent(height, index, left, right)

        return b''.join(node(h, (target >> h) ^ 1) for h in range(HEIGHT))


def missing_leaves(target, known):
    # Independent count: walk from each required leaf towards its authentication
    # subtree root. A known ancestor covers that leaf, including a known leaf.
    missing = 0
    for leaf in range(LEAVES):
        if leaf == target:
            continue
        subtree_height = (target ^ leaf).bit_length() - 1
        if all((h, leaf >> h) not in known for h in range(subtree_height + 1)):
            missing += 1
    return missing


def measure(tree, operation):
    before = tree.leaf_calls
    start = time.thread_time_ns()
    path = operation()
    elapsed = time.thread_time_ns() - start
    return path, elapsed, tree.leaf_calls - before


def verify_rejections(tree, record):
    damaged = [record[:-1], record + bytes(1), b'\x02\x00' + record[2:]]
    old_index = int.from_bytes(record[:2], 'big')
    damaged.append((old_index ^ 1).to_bytes(2, 'big') + record[2:])
    for height in range(HEIGHT):
        changed = bytearray(record)
        changed[2 + N * height] ^= 1
        damaged.append(bytes(changed))
    for item in damaged:
        try:
            tree.authenticate(item)
        except ValueError:
            continue
        raise RuntimeError('accepted damaged restore record')
    return len(damaged)


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with oqs.Signature(ALG) as signer:
        pk = signer.generate_keypair()
        sk = signer.export_secret_key()
        check(len(sk) == 64 and sk[32:] == pk, 'secret key layout')
        tree = TopTree(pk, sk[:N])
        old_message = digest(b'Sitoshi prior payment')
        old_signature = signer.sign(old_message)
        check(signer.verify(old_message, old_signature, pk), 'prior stock signature')
        record = signature_record(pk, old_message, old_signature)
        old_index = int.from_bytes(record[:2], 'big')
        known = tree.authenticate(record)
        rejected = verify_rejections(tree, record)
        counts = [missing_leaves(i, known) for i in range(LEAVES)]
        for target, count in enumerate(counts):
            # After divergence, only siblings strictly below that fork are unknown.
            depth = (old_index ^ target).bit_length()
            expected = (1 << (depth - 1)) - 1 if depth else 0
            check(count == expected, 'coverage count at index %d' % target)
        check(max(counts) == 255, 'worst covered path')
        panels = []
        for panel in range(8):
            message = digest(b'Sitoshi next payment' + bytes([panel]))
            signature = signer.sign(message)
            fresh_record = signature_record(pk, message, signature)
            target = int.from_bytes(fresh_record[:2], 'big')
            order = ('cold', 'restore') if panel % 2 == 0 else ('restore', 'cold')
            times = {}
            leaves = {}
            for mode in order:
                def build():
                    # Charge authentication of the untrusted record on every restore.
                    nodes = tree.authenticate(record) if mode == 'restore' else {}
                    return tree.path(target, nodes)
                path, times[mode], leaves[mode] = measure(tree, build)
                check(path == fresh_record[2:], 'stock authentication path mismatch')
                rebuilt = signature[:-PATH_BYTES] + path
                check(signer.verify(message, rebuilt, pk), 'stock verification failed')
            check(leaves == {'cold': 511, 'restore': 1 + counts[target]}, 'measured leaf calls')
            panels.append({'target': target, 'order': order, 'thread_cpu_ns': times,
                           'wots_leaf_calls': leaves})
    savings = [p['thread_cpu_ns']['cold'] - p['thread_cpu_ns']['restore'] for p in panels]
    print(json.dumps({'status': 'verified', 'algorithm': ALG, 'cpu': cpu,
                      'record_B': len(record), 'prior_index': old_index,
                      'restored_indices_checked': len(counts), 'damaged_records_rejected': rejected,
                      'max_new_leaves_excluding_authentication': max(counts), 'panels': panels,
                      'faster_pairs': sum(s > 0 for s in savings),
                      'median_paired_cpu_saving_ns': statistics.median(savings),
                      'scope': 'Upper authentication path only, including record validation. The 146 bytes cover the serialized restore record. Full signing latency, wallet RAM, retrieval latency and device leakage are unmeasured.'}))


if __name__ == '__main__':
    main()
