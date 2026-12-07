import hashlib
import json
from collections import Counter

import oqs


# Independent wallet fixture. The first 128 positions use 32-leaf subtrees.
# The other 384 use 64-leaf subtrees. This file defines its own record ordering.
CUT = tuple([(5, i) for i in range(4)] + [(6, i) for i in range(2, 8)])
N = 16
HEIGHT = 9
TOP_LAYER = 6


def require(condition, message):
    if not condition:
        raise ValueError(message)


def address(kind, keypair=0, chain=0, step=0):
    return (bytes([TOP_LAYER]) + bytes(8) + bytes([kind])
            + keypair.to_bytes(4, 'big') + chain.to_bytes(4, 'big')
            + step.to_bytes(4, 'big'))


class TopTree:
    def __init__(self, public_seed):
        self.prefix = hashlib.sha256(public_seed + bytes(64 - N))

    def digest(self, addr, value):
        state = self.prefix.copy()
        state.update(addr)
        state.update(value)
        return state.digest()[:N]

    def leaf(self, secret_seed, index):
        endpoints = bytearray()
        for chain in range(35):
            value = self.digest(address(5, index, chain), secret_seed)
            for step in range(15):
                value = self.digest(address(0, index, chain, step), value)
            endpoints.extend(value)
        return self.digest(address(1, index), endpoints)

    def parent(self, height, index, left, right):
        return self.digest(address(2, chain=height, step=index), left + right)

    def fold(self, leaf, index, siblings):
        value = leaf
        for height, sibling in enumerate(siblings, 1):
            left, right = (sibling, value) if index & 1 else (value, sibling)
            index >>= 1
            value = self.parent(height, index, left, right)
        return value


def subtree(tree, height, index, get_leaf):
    if height == 0:
        return get_leaf(index)
    left = subtree(tree, height - 1, 2 * index, get_leaf)
    right = subtree(tree, height - 1, 2 * index + 1, get_leaf)
    return tree.parent(height, index, left, right)


def enroll(tree, secret_seed, enrolled_root):
    levels = [[tree.leaf(secret_seed, i) for i in range(1 << HEIGHT)]]
    for height in range(1, HEIGHT + 1):
        children = levels[-1]
        levels.append([tree.parent(height, i // 2, children[i], children[i + 1])
                       for i in range(0, len(children), 2)])
    require(levels[-1] == [enrolled_root], 'independent enrollment differs from stock public key')
    record = b'\x01' + b''.join(levels[h][i] for h, i in CUT)
    return levels, record


def open_record(tree, record, enrolled_root):
    require(len(record) == 161 and record[:1] == b'\x01', 'invalid enrollment framing')
    nodes = {pos: record[1 + N * i:1 + N * (i + 1)] for i, pos in enumerate(CUT)}
    for height in range(6, HEIGHT + 1):
        for i in range(1 << (HEIGHT - height)):
            if (height, i) not in nodes:
                nodes[height, i] = tree.parent(height, i, nodes[height - 1, 2 * i],
                                                nodes[height - 1, 2 * i + 1])
    require(nodes[HEIGHT, 0] == enrolled_root, 'enrollment root mismatch')
    return nodes


def cut_height(index):
    require(0 <= index < (1 << HEIGHT), 'index out of range')
    return 5 if index < 128 else 6


def host_reply(tree, public_leaves, request):
    require(len(request) == 3 and request[0] == 1, 'invalid request framing')
    index = int.from_bytes(request[1:], 'big')
    return b''.join(subtree(tree, h, (index >> h) ^ 1, public_leaves.__getitem__)
                    for h in range(cut_height(index)))


def finish(tree, nodes, enrolled_root, index, target_leaf, reply, derive_leaf):
    height = cut_height(index)
    expected = nodes[height, index >> height]
    siblings = []
    if reply is not None and len(reply) == N * height:
        siblings = [reply[i:i + N] for i in range(0, len(reply), N)]
    accepted = bool(siblings) and tree.fold(target_leaf, index, siblings) == expected
    if not accepted:
        siblings = [subtree(tree, h, (index >> h) ^ 1, derive_leaf) for h in range(height)]
    siblings.extend(nodes[h, (index >> h) ^ 1] for h in range(height, HEIGHT))
    require(tree.fold(target_leaf, index, siblings) == enrolled_root, 'final path root mismatch')
    return b''.join(siblings), accepted


def select_algorithm():
    names = ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s')
    enabled = set(oqs.get_enabled_sig_mechanisms())
    for name in names:
        if name in enabled:
            return name
    raise RuntimeError('stock pure SLH-DSA-SHA2-128s unavailable')


def audit_wallet(stock, wallet):
    pk = stock.generate_keypair()
    sk = stock.export_secret_key()
    require(len(pk) == 32 and len(sk) == 64 and sk[32:] == pk, 'stock key layout')
    tree = TopTree(pk[:N])
    root = pk[N:]
    levels, record = enroll(tree, sk[:N], root)
    nodes = open_record(tree, record, root)
    replies = {}
    paths = {}
    reply_sizes = Counter()
    fallback_leaves = Counter()

    def unexpected_leaf(_):
        raise ValueError('authenticated reply triggered local sibling derivation')

    for index, target in enumerate(levels[0]):
        request = bytes([1]) + index.to_bytes(2, 'big')
        reply = host_reply(tree, levels[0], request)
        reference = b''.join(levels[h][(index >> h) ^ 1] for h in range(HEIGHT))
        path, used = finish(tree, nodes, root, index, target, reply, unexpected_leaf)
        require(used and path == reference, 'valid reply differs from complete tree')
        # Inspect the exact fallback leaf set for every index. Use public leaves
        # here so this exhaustive count is independent of WOTS signing speed.
        visited = []

        def counted_leaf(i):
            visited.append(i)
            return levels[0][i]

        path, used = finish(tree, nodes, root, index, target, None, counted_leaf)
        width = 1 << cut_height(index)
        start = (index // width) * width
        wanted = set(range(start, start + width)) - {index}
        require(not used and path == reference and set(visited) == wanted
                and len(visited) == len(wanted), 'fallback sibling coverage')
        require(reference not in paths, 'ambiguous fixture path')
        paths[reference] = index
        replies[index] = reply
        reply_sizes[len(reply)] += 1
        fallback_leaves[len(visited)] += 1
    require(reply_sizes == {80: 128, 96: 384}, 'reply size distribution')
    require(fallback_leaves == {31: 128, 63: 384}, 'fallback leaf distribution')

    # Use the real secret seed for fallback on stock payments. Only the host
    # fixture above receives the public leaf table. The signer needs its seed,
    # authenticated record, selected index and the already available target leaf.
    controls = Counter()
    for payment in range(4):
        message = hashlib.sha256(f'RT bounded path/{wallet}/{payment}'.encode()).digest()
        signature = stock.sign(message)
        require(len(signature) == 7856 and stock.verify(message, signature, pk), 'stock payment')
        index = paths[signature[-HEIGHT * N:]]
        target = tree.leaf(sk[:N], index)
        good = replies[index]
        changed = bytes([good[0] ^ 1]) + good[1:]
        for label, reply in [('valid', good), ('timeout', None), ('short', good[:-1]),
                             ('long', good + b'\x00'), ('edited', changed)]:
            calls = []

            def derive(i):
                calls.append(i)
                return tree.leaf(sk[:N], i)

            path, used = finish(tree, nodes, root, index, target, reply, derive)
            expected_calls = 0 if label == 'valid' else (1 << cut_height(index)) - 1
            require(used == (label == 'valid') and len(calls) == expected_calls,
                    'stock payment fallback count')
            rebuilt = signature[:-HEIGHT * N] + path
            require(rebuilt == signature and stock.verify(message, rebuilt, pk), 'payment replay')
            require(not stock.verify(message + b'\x01', rebuilt, pk), 'payment binding')
            controls[label] += 1
    return {'positions': len(paths), 'reply_bytes_by_position': dict(reply_sizes),
            'fallback_leaf_counts_by_position': dict(fallback_leaves), 'stock_controls': dict(controls)}


def main():
    algorithm = select_algorithm()
    wallets = []
    for wallet in range(2):
        with oqs.Signature(algorithm) as stock:
            wallets.append(audit_wallet(stock, wallet))
    print(json.dumps({'status': 'passed', 'algorithm': algorithm, 'wallets': wallets,
                      'request_bytes': 3, 'signer_record_bytes': 161,
                      'scope': 'Top authentication path only. The leaf limit counts sibling leaves after one failed lookup with an intact authenticated local record. Stock payments supply the lower signature layers. Device timing and transport deadlines are unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
