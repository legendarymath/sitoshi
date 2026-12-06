import hashlib
import itertools
import json
import time

import oqs


N = 16
TREE_HEIGHT = 9
CHECKPOINT_HEIGHT = 5
GROUPS = 8
SIGNATURE_BYTES = 7856
MAX_PAYMENTS = 256
HOLDOUTS = 12


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def u32(value):
    return value.to_bytes(4, 'big')


def parent(seed, height, index, left, right):
    # SHA2-128s compressed tree address: layer 6, tree 0, TREE type 2.
    address = bytes([6]) + bytes(8) + bytes([2]) + bytes(4) + u32(height) + u32(index)
    return sha(seed + bytes(64 - N) + address + left + right)[:N]


def ascend(seed, height, index, node, sibling):
    children = (sibling, node) if index & 1 else (node, sibling)
    return parent(seed, height + 1, index >> 1, *children)


def levels_from(seed, height, nodes):
    levels = [tuple(nodes)]
    while len(levels[-1]) > 1:
        row = levels[-1]
        require(len(row) % 2 == 0, 'incomplete tree level')
        height += 1
        levels.append(tuple(parent(seed, height, i // 2, row[i], row[i + 1])
                            for i in range(0, len(row), 2)))
    return levels


def top_leaf(pk, payment, signature):
    # FIPS 205 pure mode with empty context. The first MGF1 block contains
    # the 21-byte FORS digest and the seven bytes holding the 54-bit tree ID.
    randomizer = signature[:N]
    inner = sha(randomizer + pk + bytes(2) + payment)
    digest = sha(randomizer + pk[:N] + inner + u32(0))
    tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
    return tree >> 45


def authentication_path(signature):
    require(len(signature) == SIGNATURE_BYTES, 'unexpected stock signature length')
    tail = signature[-TREE_HEIGHT * N:]
    return tuple(tail[i:i + N] for i in range(0, len(tail), N))


def pair_roots(seed, first, second):
    a, path_a = first
    b, path_b = second
    require(0 <= a < 512 and 0 <= b < 512 and a // 64 == b // 64 and a != b,
            'pair requires distinct leaves of the same 64-leaf group')
    # At the first divergent branch, B discloses the root on A's side.
    # A's own authentication path then extends that root up to height 5.
    split = (a ^ b).bit_length() - 1
    node = path_b[split]
    for h in range(split, CHECKPOINT_HEIGHT):
        node = ascend(seed, h, a >> h, node, path_a[h])
    sibling = path_a[CHECKPOINT_HEIGHT]
    return (sibling, node) if (a >> CHECKPOINT_HEIGHT) & 1 else (node, sibling)


def authenticated_levels(pk, table):
    if len(pk) != 2 * N or len(table) != 16 * N:
        return None
    rows = levels_from(pk[:N], CHECKPOINT_HEIGHT,
                       [table[i:i + N] for i in range(0, len(table), N)])
    return rows if rows[-1][0] == pk[N:] else None


class Collector:
    def __init__(self, pk):
        self.pk = pk
        self.first = {}
        self.roots = {}

    def observe_verified(self, leaf, path):
        group = leaf // 64
        if group in self.roots:
            return
        if group not in self.first:
            self.first[group] = (leaf, tuple(path[:6]))
            return
        if self.first[group][0] == leaf:
            return
        self.roots[group] = pair_roots(self.pk[:N], self.first.pop(group), (leaf, path))

    def export(self):
        if len(self.roots) != GROUPS:
            return None
        table = b''.join(node for group in range(GROUPS) for node in self.roots[group])
        require(authenticated_levels(self.pk, table) is not None, 'stock root mismatch')
        return table


def exhaustive_test():
    seed = sha(b'Sitoshi checkpoint synthetic tree seed')[:N]
    leaves = [sha(b'synthetic leaf' + u32(i))[:N] for i in range(512)]
    levels = levels_from(seed, 0, leaves)
    paths = [tuple(levels[h][(i >> h) ^ 1] for h in range(TREE_HEIGHT)) for i in range(512)]
    pk = seed + levels[-1][0]
    partial = Collector(pk)
    pairs = 0
    for group in range(GROUPS):
        start = group * 64
        expected = levels[CHECKPOINT_HEIGHT][2 * group:2 * group + 2]
        for a, b in itertools.combinations(range(start, start + 64), 2):
            require(pair_roots(seed, (a, paths[a]), (b, paths[b])) == expected, 'forward pair')
            require(pair_roots(seed, (b, paths[b]), (a, paths[a])) == expected, 'reverse pair')
            pairs += 1
        partial.observe_verified(start, paths[start])
        partial.observe_verified(start, paths[start])
        if group != GROUPS - 1:
            partial.observe_verified(start + 1, paths[start + 1])
    require(len(partial.roots) == 7 and partial.export() is None, 'duplicate filled missing group')
    partial.observe_verified(449, paths[449])
    require(partial.export() == b''.join(levels[5]), 'synthetic checkpoint mismatch')
    return pairs


def choose_scheme():
    for name in oqs.get_enabled_sig_mechanisms():
        normalized = ''.join(c for c in name.upper() if c.isalnum())
        if normalized == 'SLHDSAPURESHA2128S':
            return name
    raise RuntimeError('RunPod pure SLH-DSA-SHA2-128s mechanism unavailable')


def payment_digest(panel, purpose, number):
    # Synthetic 32-byte authorization digests keep wallet RPC outside this test.
    return sha(b'Sitoshi/watch-only-checkpoint/v1/' + purpose + u32(panel) + u32(number))


def stock_panel(scheme, panel):
    with oqs.Signature(scheme) as signer, oqs.Signature(scheme) as verifier:
        pk = bytes(signer.generate_keypair())
        require(len(pk) == 32, 'unexpected public key size')
        collector = Collector(pk)
        observations = []
        collector_ns = 0
        table = None
        for number in range(MAX_PAYMENTS):
            message = payment_digest(panel, b'train', number)
            signature = bytes(signer.sign(message))
            require(verifier.verify(message, signature, pk), 'stock training verification')
            start = time.thread_time_ns()
            leaf = top_leaf(pk, message, signature)
            collector.observe_verified(leaf, authentication_path(signature))
            table = collector.export()
            collector_ns += time.thread_time_ns() - start
            observations.append(leaf)
            if table is not None:
                break
        require(table is not None, 'incomplete coverage at sampling cap: ' + str(observations))
        levels = authenticated_levels(pk, table)
        for number in range(HOLDOUTS):
            message = payment_digest(panel, b'holdout', number)
            signature = bytes(signer.sign(message))
            require(verifier.verify(message, signature, pk), 'stock holdout verification')
            leaf = top_leaf(pk, message, signature)
            recovered = tuple(levels[h - 5][(leaf >> h) ^ 1] for h in range(5, TREE_HEIGHT))
            require(recovered == authentication_path(signature)[5:], 'holdout authentication path mismatch')
        for offset in range(len(table)):
            changed = bytearray(table)
            changed[offset] ^= 1
            require(authenticated_levels(pk, changed) is None, 'altered checkpoint accepted')
        require(authenticated_levels(pk, table[:-1]) is None, 'truncated checkpoint accepted')
        require(authenticated_levels(pk, table + bytes(1)) is None, 'trailing byte accepted')
        return pk, table, {'payments_until_complete': len(observations), 'observed_top_leaves': observations,
                           'collector_thread_ms_after_stock_verification': collector_ns / 1e6,
                           'held_out_stock_paths_matched': HOLDOUTS, 'public_key_hex': pk.hex(),
                           'checkpoint_hex': table.hex()}


def main():
    pairs = exhaustive_test()
    scheme = choose_scheme()
    panels = [stock_panel(scheme, i) for i in range(2)]
    for i in range(2):
        require(authenticated_levels(panels[i][0], panels[1 - i][1]) is None, 'wrong-key table accepted')
    print(json.dumps({'status': 'PASS', 'scheme': scheme, 'synthetic_pairs_checked_in_both_orders': pairs,
                      'checkpoint_bytes': 16 * N, 'stock_panels': [p[2] for p in panels],
                      'scope': 'Watch-only reconstruction from previously verified signatures. The device needs an independently trusted public key. Coverage depends on payment history. Timing excludes signature generation and stock verification; device timing and secret-key operations are outside this experiment.'}, sort_keys=True))


if __name__ == '__main__':
    main()
