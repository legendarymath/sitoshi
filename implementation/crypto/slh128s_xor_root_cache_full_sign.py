"""Measure complete SLH-DSA-SHA2-128s software signing with a public root-pair cache."""
import hashlib
import hmac
import itertools
import json
import os
import platform
import statistics
import time

import oqs


ALG = 'SLH_DSA_PURE_SHA2_128S'
N = 16
HEIGHT = 9
LAYERS = 7
TREE_SIZE = 1 << HEIGHT
HALF = TREE_SIZE // 2
U32 = tuple(i.to_bytes(4, 'big') for i in range(36))
CLOCK = time.thread_time_ns


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def xor_root(left, right):
    require(len(left) == len(right) == N, 'root width')
    return bytes(a ^ b for a, b in zip(left, right))


def addr(layer, tree, kind, keypair=0):
    return bytes([layer]) + tree.to_bytes(8, 'big') + bytes([kind]) + keypair.to_bytes(4, 'big')


def digits(message):
    nibbles = [v for b in message for v in (b >> 4, b & 15)]
    checksum = sum(15 - v for v in nibbles)
    return nibbles + [checksum >> 8, (checksum >> 4) & 15, checksum & 15]


class Wallet:
    def __init__(self, secret, public):
        require(len(secret) == 64 and len(public) == 32 and secret[32:] == public, 'enrollment')
        self.seed, self.prf = secret[:N], secret[N:2*N]
        self.public = public
        self.prefix = hashlib.sha256(public[:N] + bytes(64 - N))

    def thash(self, address, body):
        state = self.prefix.copy()
        state.update(address + body)
        return state.digest()[:N]

    def indices(self, randomizer, framed):
        digest = hashlib.sha256(randomizer + self.public + framed).digest()
        expanded = hashlib.sha256(randomizer + self.public[:N] + digest + U32[0]).digest()
        forest = int.from_bytes(expanded[:21], 'big')
        selected = [(forest >> (12 * j)) & 4095 for j in reversed(range(14))]
        tree = int.from_bytes(expanded[21:28], 'big') & ((1 << 54) - 1)
        leaf = int.from_bytes(expanded[28:30], 'big') & 511
        return selected, tree, leaf

    def randomizer(self, framed):
        return hmac.digest(self.prf, self.public[:N] + framed, 'sha256')[:N]

    def fold(self, nodes, base, selected, prefix):
        path = []
        height = 0
        while len(nodes) > 1:
            if selected is not None:
                path.append(nodes[((selected - base) >> height) ^ 1])
            height += 1
            level = prefix + U32[height]
            first = base >> height
            nodes = [self.thash(level + (first + j // 2).to_bytes(4, 'big'), nodes[j] + nodes[j+1])
                     for j in range(0, len(nodes), 2)]
        return nodes[0], path

    def fors(self, indices, tree, leaf):
        secret_prefix = addr(0, tree, 6, leaf) + U32[0]
        tree_prefix = addr(0, tree, 3, leaf)
        leaf_prefix = tree_prefix + U32[0]
        roots, signature = [], []
        for number, index in enumerate(indices):
            base = number << 12
            nodes = []
            for j in range(4096):
                position = (base + j).to_bytes(4, 'big')
                opening = self.thash(secret_prefix + position, self.seed)
                nodes.append(self.thash(leaf_prefix + position, opening))
                if j == index:
                    signature.append(opening)
            root, path = self.fold(nodes, base, base + index, tree_prefix)
            roots.append(root)
            signature.extend(path)
        return self.thash(addr(0, tree, 4, leaf) + bytes(8), b''.join(roots)), b''.join(signature)

    def wots_leaf(self, layer, tree, leaf, lengths):
        prf_addr = addr(layer, tree, 5, leaf)
        chain_addr = addr(layer, tree, 0, leaf)
        ends, signature = [], []
        for chain in range(35):
            value = self.thash(prf_addr + U32[chain] + U32[0], self.seed)
            prefix = chain_addr + U32[chain]
            take = lengths[chain] if lengths is not None else -1
            if take == 0:
                signature.append(value)
            for step in range(15):
                value = self.thash(prefix + U32[step], value)
                if step + 1 == take:
                    signature.append(value)
            ends.append(value)
        public = self.thash(addr(layer, tree, 1, leaf) + bytes(8), b''.join(ends))
        return public, b''.join(signature)

    def subtree(self, layer, tree, base, size, selected=None, message=None):
        lengths = digits(message) if selected is not None else None
        nodes, wots = [], b''
        for leaf in range(base, base + size):
            node, opening = self.wots_leaf(layer, tree, leaf, lengths if leaf == selected else None)
            nodes.append(node)
            if leaf == selected:
                wots = opening
        root, path = self.fold(nodes, base, selected, addr(layer, tree, 2))
        return root, wots, path

    def top_root(self, left, right):
        return self.thash(addr(LAYERS-1, 0, 2) + U32[HEIGHT] + U32[0], left + right)

    def enroll_cache(self):
        left = self.subtree(LAYERS-1, 0, 0, HALF)[0]
        right = self.subtree(LAYERS-1, 0, HALF, HALF)[0]
        require(self.top_root(left, right) == self.public[N:], 'cache enrollment root')
        return left + right, xor_root(left, right)

    def sign(self, payment, cache, replay_r=None):
        require(len(cache) in (0, N, 2*N), 'cache width')
        framed = bytes(2) + payment
        randomizer = self.randomizer(framed) if replay_r is None else replay_r
        indices, tree, leaf = self.indices(randomizer, framed)
        message, forest_sig = self.fors(indices, tree, leaf)
        parts = [randomizer, forest_sig]
        leaves = 0
        for layer in range(LAYERS):
            use_cache = layer == LAYERS - 1 and bool(cache)
            size = HALF if use_cache else TREE_SIZE
            base = (leaf // size) * size
            own, wots, path = self.subtree(layer, tree, base, size, leaf, message)
            leaves += size
            if use_cache:
                if len(cache) == N:
                    sibling = xor_root(own, cache)
                else:
                    sibling = cache[:N] if base else cache[N:]
                path.append(sibling)
                message = self.top_root(sibling, own) if base else self.top_root(own, sibling)
            else:
                message = own
            parts.extend((wots, b''.join(path)))
            leaf, tree = tree & 511, tree >> HEIGHT
        require(message == self.public[N:], 'signature missed enrolled root')
        signature = b''.join(parts)
        require(len(signature) == 7856, 'signature width')
        return signature, leaves


def payment_pair(wallet):
    found = {}
    for i in range(1024):
        message = hashlib.sha256(b'Sitoshi SLH payment fixture\x00' + i.to_bytes(4, 'big')).digest()
        framed = bytes(2) + message
        _, tree, _ = wallet.indices(wallet.randomizer(framed), framed)
        found.setdefault(tree >> 53, message)
        if len(found) == 2:
            return [found[0], found[1]]
    raise RuntimeError('fixture selection did not cover both halves')


def main():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    with oqs.Signature(ALG) as oracle:
        public = oracle.generate_keypair()
        secret = oracle.export_secret_key()
        wallet = Wallet(secret, public)
        start = CLOCK()
        both, parity = wallet.enroll_cache()
        setup = CLOCK() - start
        caches = {0: b'', 16: parity, 32: both}
        payments = payment_pair(wallet)
        expected = []
        for payment in payments:
            reference = oracle.sign(payment)
            require(oracle.verify(payment, reference, public), 'liboqs reference')
            replay, _ = wallet.sign(payment, parity, replay_r=reference[:N])
            require(replay == reference, 'liboqs signature replay')
            signature, _ = Wallet(secret, public).sign(payment, b'')
            require(oracle.verify(payment, signature, public), 'cold restore')
            require(not oracle.verify(payment + b'!', signature, public), 'message binding')
            expected.append(signature)
        damaged = bytes([parity[0] ^ 1]) + parity[1:]
        for payment in payments:
            try:
                wallet.sign(payment, damaged)
            except ValueError as exc:
                require(str(exc) == 'signature missed enrolled root', 'unexpected failure')
            else:
                raise ValueError('damaged cache released a signature')
        rows = []
        for trial, order in enumerate(itertools.permutations(caches)):
            side = trial % 2
            elapsed = {}
            for width in order:
                start = CLOCK()
                signature, leaves = wallet.sign(payments[side], caches[width])
                valid = oracle.verify(payments[side], signature, public)
                elapsed[width] = CLOCK() - start
                require(valid and signature == expected[side], 'timed signature')
                require(leaves == (LAYERS-1)*TREE_SIZE + (HALF if width else TREE_SIZE), 'leaf count')
            rows.append({'top_half': side, 'order_B': order, 'thread_ns': elapsed})
        medians = {width: statistics.median(r['thread_ns'][width] for r in rows) for width in caches}
        paired = {}
        for width in (16, 32):
            delta = [r['thread_ns'][0] - r['thread_ns'][width] for r in rows]
            paired[width] = {'median_ns_saved_vs_cold': statistics.median(delta), 'wins_vs_cold': sum(x > 0 for x in delta)}
        print(json.dumps({'status': 'PASS', 'algorithm': ALG, 'liboqs': oqs.oqs_version(),
                          'architecture': platform.machine(), 'cpu': core, 'signature_B': len(expected[0]),
                          'cache_setup_thread_ns_for_both_encodings': setup, 'reference_replays': len(payments),
                          'corrupt_cache_rejections': len(payments), 'median_complete_thread_ns': medians,
                          'paired': paired, 'trials': rows,
                          'scope': 'One host, one software key, two synthetic 32-byte payments. Timing includes deterministic randomizer generation, complete Python signing, enrolled-root check and liboqs verification. Cache enrollment, transaction construction, device I/O, device RAM and leakage are outside the timing.'}, sort_keys=True))


if __name__ == '__main__':
    main()
