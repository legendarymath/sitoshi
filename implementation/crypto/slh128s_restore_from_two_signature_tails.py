import hashlib
import json
import os
import statistics
import struct
import time

import oqs


N = 16
HEIGHT = 9
LEAVES = 1 << HEIGHT
SIG_BYTES = 7856
ADDRESS = struct.Struct('>BQBIII')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def mechanism():
    for name in oqs.get_enabled_sig_mechanisms():
        normalized = ''.join(c for c in name.upper() if c.isalnum())
        if normalized in ('SLHDSAPURESHA2128S', 'SLHDSASHA2128S'):
            return name
    raise RuntimeError('Pure FIPS 205 SHA2-128s mechanism required')


class TopTree:
    def __init__(self, public_key):
        require(len(public_key) == 32, 'public key width')
        self.root = public_key[N:]
        self.prefix = hashlib.sha256(public_key[:N] + bytes(64 - N))

    def hash(self, kind, keypair, word1, word2, data):
        state = self.prefix.copy()
        state.update(ADDRESS.pack(6, 0, kind, keypair, word1, word2))
        state.update(data)
        return state.digest()[:N]

    def parent(self, height, position, left, right):
        return self.hash(2, 0, height, position, left + right)

    def leaf(self, index, secret_seed):
        endpoints = bytearray()
        for chain in range(35):
            value = self.hash(5, index, chain, 0, secret_seed)
            for step in range(15):
                value = self.hash(0, index, chain, step, value)
            endpoints.extend(value)
        return self.hash(1, index, 0, 0, endpoints)

    def open_pair(self, packet):
        if len(packet) != 2 * N:
            return None
        first, second = packet[:N], packet[N:]
        for left, right in ((first, second), (second, first)):
            if self.parent(HEIGHT, 0, left, right) == self.root:
                return left, right
        return None

    def path(self, target, packet, make_leaf):
        require(0 <= target < LEAVES, 'signing position')
        pair = self.open_pair(packet)
        leaf_calls = 0

        def subtree(height, position):
            nonlocal leaf_calls
            if height == 0:
                leaf_calls += 1
                return make_leaf(position)
            left = subtree(height - 1, 2 * position)
            right = subtree(height - 1, 2 * position + 1)
            return self.parent(height, position, left, right)

        levels = HEIGHT if pair is None else HEIGHT - 1
        nodes = [subtree(h, (target >> h) ^ 1) for h in range(levels)]
        if pair is not None:
            nodes.append(pair[(target >> (HEIGHT - 1)) ^ 1])
        return b''.join(nodes), leaf_calls


def fresh_top_index(public_key, message, signature):
    # Pure FIPS 205 with the empty context. The first 21 H_msg bytes select FORS leaves.
    randomizer = signature[:N]
    inner = hashlib.sha256(randomizer + public_key + b'\x00\x00' + message).digest()
    digest = hashlib.sha256(randomizer + public_key[:N] + inner + bytes(4)).digest()
    tree_index = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
    return tree_index >> 45


def oracle_levels(tree, make_leaf):
    levels = [[make_leaf(i) for i in range(LEAVES)]]
    for height in range(1, HEIGHT + 1):
        children = levels[-1]
        levels.append([tree.parent(height, i // 2, children[i], children[i + 1])
                       for i in range(0, len(children), 2)])
    require(levels[-1] == [tree.root], 'derived top tree disagrees with stock public key')
    return levels


def collect_pair(signer, public_key, tree):
    first_tail = None
    for attempt in range(1, 65):
        message = hashlib.sha256(b'prior payment fixture' + attempt.to_bytes(2, 'big')).digest()
        signature = signer.sign(message)
        require(len(signature) == SIG_BYTES and signer.verify(message, signature, public_key),
                'prior liboqs signature')
        tail = signature[-N:]
        if first_tail is None:
            first_tail = tail
        elif tree.open_pair(first_tail + tail) is not None:
            return first_tail + tail, attempt
    raise RuntimeError('fixture did not sample opposite top-tree halves within 64 signatures')


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    alg = mechanism()
    with oqs.Signature(alg) as signer, oqs.Signature(alg) as other:
        public_key = signer.generate_keypair()
        secret_key = signer.export_secret_key()
        require(len(secret_key) == 64 and secret_key[32:] == public_key, 'stock key layout')
        secret_seed = secret_key[:N]
        tree = TopTree(public_key)

        def live_leaf(i):
            return tree.leaf(i, secret_seed)

        packet, history_length = collect_pair(signer, public_key, tree)
        ordered = tree.open_pair(packet)
        require(tree.open_pair(packet[N:] + packet[:N]) == ordered, 'reverse arrival order')
        foreign_tree = TopTree(other.generate_keypair())
        require(foreign_tree.open_pair(packet) is None, 'foreign wallet accepted record')
        levels = oracle_levels(tree, live_leaf)
        require(tuple(levels[-2]) == ordered, 'recovered pair differs from independently derived children')
        lookup = levels[0].__getitem__

        def expected_path(index):
            return b''.join(levels[h][(index >> h) ^ 1] for h in range(HEIGHT))

        for i in range(LEAVES):
            path, leaves = tree.path(i, packet, lookup)
            require(path == expected_path(i) and leaves == 255, 'all-position restore comparison')

        damaged = [b'', packet[:N], packet[:-1], packet + bytes(1), packet[:N] * 2]
        for i in range(len(packet)):
            damaged.append(packet[:i] + bytes([packet[i] ^ 1]) + packet[i + 1:])
        for record in damaged:
            require(tree.open_pair(record) is None, 'damaged record accepted')
            path, leaves = tree.path(341, record, lookup)
            require(path == expected_path(341) and leaves == 511, 'cold fallback')

        for i in range(4):
            message = hashlib.sha256(b'fresh restored payment' + bytes([i])).digest()
            signature = signer.sign(message)
            require(len(signature) == SIG_BYTES, 'fresh signature width')
            index = fresh_top_index(public_key, message, signature)
            upper_path, _ = tree.path(index, packet, live_leaf)
            rebuilt = signature[:-HEIGHT * N] + upper_path
            require(rebuilt == signature and signer.verify(message, rebuilt, public_key),
                    'fresh stock signature upper path disagrees')

        panels = []
        targets = (0, 511, 329, 101, 177, 408, 458, 24)
        for i, target in enumerate(targets):
            order = ('cold', 'pair') if i % 2 == 0 else ('pair', 'cold')
            times, counts = {}, {}
            for mode in order:
                record = packet if mode == 'pair' else b''
                start = time.thread_time_ns()
                path, leaves = tree.path(target, record, live_leaf)
                times[mode] = time.thread_time_ns() - start
                counts[mode] = leaves
                require(path == expected_path(target), 'timed path mismatch')
            require(counts == {'cold': 511, 'pair': 255}, 'live WOTS leaf count')
            panels.append({'target': target, 'order': order, 'thread_cpu_ns': times, 'leaf_calls': counts})
        savings = [p['thread_cpu_ns']['cold'] - p['thread_cpu_ns']['pair'] for p in panels]
        print(json.dumps({'status': 'verified', 'algorithm': alg, 'cpu': cpu, 'record_B': len(packet),
                          'prior_fixture_signatures_examined': history_length, 'distinct_tails_used': 2,
                          'positions_checked': LEAVES, 'invalid_or_missing_fallback_cases': len(damaged),
                          'fresh_stock_signatures_reconstructed': 4, 'panels': panels,
                          'median_paired_upper_path_saving_ns': statistics.median(savings),
                          'faster_pairs': sum(x > 0 for x in savings),
                          'scope': 'Upper authentication path including cache authentication. Each timed WOTS leaf is freshly generated. Prior-signature collection, test oracle, full signing, retrieval and physical-device costs are outside the timer.'}))


if __name__ == '__main__':
    main()
