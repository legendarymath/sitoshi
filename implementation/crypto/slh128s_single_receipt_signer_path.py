"""Rebuild a stock SLH-DSA-SHA2-128s top authentication path from one receipt.

The host supplies a public leaf index and the final nine nodes of a prior
signature. The signer derives that one leaf and checks the path against its
trusted public root before reusing any node. A missing or damaged hint takes
the ordinary fresh-path route. Timing covers path generation and validation.
This Python implementation is a reference for checking bytes and work counts.
"""
import hashlib
import hmac
import json
import os
import statistics
import struct
import time

import oqs


SCHEME = 'SLH_DSA_PURE_SHA2_128S'
N = 16
HEIGHT = 9
LEAVES = 1 << HEIGHT
SIG_BYTES = 7856
PATH_BYTES = N * HEIGHT
HINT_BYTES = 2 + PATH_BYTES


def require(condition, message):
    if not condition:
        raise ValueError(message)


def historical_index(pk, message, signature):
    # FIPS 205 pure mode, empty context. H_msg uses MGF1-SHA256 here.
    require(len(signature) == SIG_BYTES and len(pk) == 32, 'stock framing')
    randomizer = signature[:N]
    inner = hashlib.sha256(randomizer + pk + b'\x00\x00' + message).digest()
    mgf_seed = randomizer + pk[:N] + inner
    digest = hashlib.sha256(mgf_seed + bytes(4)).digest()[:30]
    # 21 FORS bytes, then 54 tree-index bits in seven big-endian bytes.
    tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
    return tree >> 45


class TopTree:
    def __init__(self, secret, public):
        require(len(secret) == 64 and secret[32:] == public, 'secret/public layout')
        self.seed = secret[:N]
        self.root = public[N:]
        self.prefix = hashlib.sha256(public[:N] + bytes(64 - N))
        self.leaf_calls = 0

    def digest(self, kind, keypair, word1, word2, payload):
        # Compressed 22-byte address. Top layer is 6 and its tree address is 0.
        address = struct.pack('>BQBIII', 6, 0, kind, keypair, word1, word2)
        state = self.prefix.copy()
        state.update(address)
        state.update(payload)
        return state.digest()[:N]

    def leaf(self, index):
        self.leaf_calls += 1
        endpoints = bytearray()
        for chain in range(35):
            value = self.digest(5, index, chain, 0, self.seed)
            for step in range(15):
                value = self.digest(0, index, chain, step, value)
            endpoints.extend(value)
        return self.digest(1, index, 0, 0, endpoints)

    def subtree(self, height, index):
        if height == 0:
            return self.leaf(index)
        left = self.subtree(height - 1, 2 * index)
        right = self.subtree(height - 1, 2 * index + 1)
        return self.digest(2, 0, height, index, left + right)

    def authenticate(self, hint):
        if hint is None or len(hint) != HINT_BYTES:
            return None
        index = int.from_bytes(hint[:2], 'big')
        if index >= LEAVES:
            return None
        value = self.leaf(index)
        nodes = {(0, index): value}
        for height in range(HEIGHT):
            position = index >> height
            offset = 2 + height * N
            sibling = hint[offset:offset + N]
            nodes[height, position ^ 1] = sibling
            children = sibling + value if position & 1 else value + sibling
            value = self.digest(2, 0, height + 1, position >> 1, children)
            nodes[height + 1, position >> 1] = value
        return nodes if hmac.compare_digest(value, self.root) else None

    def payment_path(self, target, hint):
        require(0 <= target < LEAVES, 'target outside top tree')
        nodes = self.authenticate(hint)
        accepted = nodes is not None
        if nodes is None:
            nodes = {}
        path = bytearray()
        for height in range(HEIGHT):
            position = (target >> height) ^ 1
            sibling = nodes.get((height, position))
            if sibling is None:
                sibling = self.subtree(height, position)
            path.extend(sibling)
        return bytes(path), accepted


def expected_calls(source, target):
    # One validation leaf plus every other leaf of the unresolved subtree.
    difference = source ^ target
    return 1 if difference == 0 else 1 << (difference.bit_length() - 1)


def enumerate_indices():
    histogram = {}
    for source in range(LEAVES):
        known = set()
        for height in range(HEIGHT):
            position = source >> height
            known.add((height, position))
            known.add((height, position ^ 1))
        for target in range(LEAVES):
            calls = 1
            for height in range(HEIGHT):
                if (height, (target >> height) ^ 1) not in known:
                    calls += 1 << height
            require(calls == expected_calls(source, target), 'index accounting mismatch')
            histogram[calls] = histogram.get(calls, 0) + 1
    require(sum(histogram.values()) == LEAVES ** 2 and max(histogram) == 256, 'coverage')
    return histogram


def receipt(signer, pk, message):
    signature = signer.sign(message)
    require(signer.verify(message, signature, pk), 'stock receipt verification')
    index = historical_index(pk, message, signature)
    return index, signature


def timed_path(tree, target, hint):
    before = tree.leaf_calls
    start = time.thread_time_ns()
    path, accepted = tree.payment_path(target, hint)
    elapsed = time.thread_time_ns() - start
    return path, accepted, tree.leaf_calls - before, elapsed


def run_key(key_number, foreign_hint):
    with oqs.Signature(SCHEME) as signer:
        pk = signer.generate_keypair()
        tree = TopTree(signer.export_secret_key(), pk)
        source, first = receipt(signer, pk, b'Sitoshi single-receipt history')
        hint = source.to_bytes(2, 'big') + first[-PATH_BYTES:]
        require(len(hint) == HINT_BYTES, 'hint length')
        own_path, accepted, calls, _ = timed_path(tree, source, hint)
        require(accepted and calls == 1 and own_path == first[-PATH_BYTES:], 'same leaf')
        rows = []
        for trial in range(4):
            message = hashlib.sha256(f'Sitoshi path payment {key_number}/{trial}'.encode()).digest()
            target, signature = receipt(signer, pk, message)
            order = ('hint', 'fresh') if (key_number + trial) % 2 == 0 else ('fresh', 'hint')
            samples = {mode: timed_path(tree, target, hint if mode == 'hint' else None) for mode in order}
            fresh, fresh_accepted, fresh_calls, fresh_ns = samples['fresh']
            cached, cached_accepted, cached_calls, cached_ns = samples['hint']
            require(not fresh_accepted and cached_accepted, 'unexpected path selection')
            require(fresh_calls == 511 and cached_calls == expected_calls(source, target), 'native fixture leaf count')
            require(fresh == cached == signature[-PATH_BYTES:], 'path differs from stock signature')
            require(signer.verify(message, signature[:-PATH_BYTES] + cached, pk), 'rebuilt payment')
            rows.append({'source': source, 'target': target, 'hint_first': order[0] == 'hint', 'fresh_leaves': fresh_calls, 'hint_leaves': cached_calls, 'fresh_ns': fresh_ns, 'hint_ns': cached_ns})
        # Exercise the largest unresolved subtree on every key, independent of
        # the random indices selected by the four stock payments.
        opposite = source ^ (1 << (HEIGHT - 1))
        cached, ok, calls, _ = timed_path(tree, opposite, hint)
        fresh, _, _, _ = timed_path(tree, opposite, None)
        require(ok and calls == 256 and cached == fresh, 'opposite-half boundary')
        damaged = hint[:2] + bytes([hint[2] ^ 1]) + hint[3:]
        controls = {'short': hint[:-1], 'trailing': hint + b'\x00', 'index_512': b'\x02\x00' + hint[2:], 'changed_node': damaged, 'changed_index': (source ^ 1).to_bytes(2, 'big') + hint[2:]}
        if foreign_hint is not None:
            controls['other_payment_key'] = foreign_hint
        fallback = {}
        for name, bad in controls.items():
            path, accepted, calls, _ = timed_path(tree, opposite, bad)
            require(not accepted and path == fresh, 'fallback failed: ' + name)
            expected = 511 if name in ('short', 'trailing', 'index_512') else 512
            require(calls == expected, 'fallback cost: ' + name)
            fallback[name] = calls
        return hint, {'public_key': pk.hex(), 'stock_payments': rows, 'fallback_leaf_counts': fallback}


def main():
    cpus = os.sched_getaffinity(0)
    cpu = min(cpus)
    os.sched_setaffinity(0, {cpu})
    histogram = enumerate_indices()
    panels = []
    prior = None
    for key_number in range(2):
        prior, panel = run_key(key_number, prior)
        panels.append(panel)
    rows = [row for panel in panels for row in panel['stock_payments']]
    print(json.dumps({'status': 'PASS', 'scheme': SCHEME, 'pinned_cpu': cpu, 'hint_bytes': HINT_BYTES, 'index_pairs': LEAVES ** 2, 'valid_hint_leaf_call_histogram': histogram, 'paired_median_path_speedup': statistics.median(row['fresh_ns'] / row['hint_ns'] for row in rows), 'panels': panels, 'scope': 'Stock liboqs signs and verifies. Timings cover the Python top-path kernel on this server, including hint authentication. A well-framed invalid hint costs one extra leaf before fallback. Complete signing, device RAM, flash and physical leakage are unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
