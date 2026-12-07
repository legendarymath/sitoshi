"""Count seed-derived sibling leaves after one entire host reply is missing.

One key, one batch, one intact enrollment record. Use the T2594 size profile
with the first two 64-leaf subtrees split in half. The record tag and order
are local to this test. The caller already holds one public WOTS+ leaf per
distinct target. Each payment keeps its own signature. No device RAM, link
deadline, lower-layer signing cost, or elapsed-time bound is claimed.
"""
import hashlib
import json
import struct

import oqs


HEIGHT = 9
N = 16
BATCH = 16
CUT = tuple([(5, i) for i in range(4)] + [(6, i) for i in range(2, 8)])


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


class TopTree:
    def __init__(self, secret_seed, public_seed):
        self.secret_seed = secret_seed
        self.prefix = hashlib.sha256(public_seed + bytes(64 - N))

    def digest(self, kind, keypair, first, second, payload):
        # FIPS 205 SHA2 compressed address. Top layer is 6, tree is 0.
        addr = bytes([6]) + bytes(8) + bytes([kind]) + struct.pack('>III', keypair, first, second)
        state = self.prefix.copy()
        state.update(addr)
        state.update(payload)
        return state.digest()[:N]

    def leaf(self, index):
        endpoints = bytearray()
        for chain in range(35):
            value = self.digest(5, index, chain, 0, self.secret_seed)
            for step in range(15):
                value = self.digest(0, index, chain, step, value)
            endpoints.extend(value)
        return self.digest(1, index, 0, 0, endpoints)

    def parent(self, height, index, left, right):
        return self.digest(2, 0, height, index, left + right)


def enrollment(tree, root):
    nodes = {(0, i): tree.leaf(i) for i in range(1 << HEIGHT)}
    for height in range(1, HEIGHT + 1):
        for i in range(1 << (HEIGHT - height)):
            nodes[height, i] = tree.parent(height, i, nodes[height - 1, 2 * i], nodes[height - 1, 2 * i + 1])
    require(nodes[HEIGHT, 0] == root, 'Independent top tree differs from stock public key')
    return bytes([1]) + b''.join(nodes[node] for node in CUT), nodes


def path(nodes, index):
    return b''.join(nodes[h, (index >> h) ^ 1] for h in range(HEIGHT))


def rebuild(record, root, targets, held, derive_leaf, parent):
    require(len(record) == 161 and record[0] == 1, 'Invalid local enrollment record')
    distinct = set(targets)
    require(1 <= len(targets) <= BATCH and distinct == set(held), 'Invalid target set')
    require(all(0 <= i < 512 and len(held[i]) == N for i in distinct), 'Invalid held leaf')
    nodes = {node: record[1 + j * N:1 + (j + 1) * N] for j, node in enumerate(CUT)}

    def upper(h, i):
        if (h, i) not in nodes:
            require(h > 0, 'Incomplete enrollment partition')
            nodes[h, i] = parent(h, i, upper(h - 1, 2 * i), upper(h - 1, 2 * i + 1))
        return nodes[h, i]

    require(upper(HEIGHT, 0) == root, 'Enrollment record fails public-root check')

    def lower(h, i):
        if h == 0:
            value = held[i] if i in held else derive_leaf(i)
        else:
            value = parent(h, i, lower(h - 1, 2 * i), lower(h - 1, 2 * i + 1))
        nodes[h, i] = value
        return value

    for h, i in CUT:
        if any(t >> h == i for t in distinct):
            expected = nodes[h, i]
            require(lower(h, i) == expected, 'Rebuilt subtree differs from authenticated root')
    return [path(nodes, t) for t in targets]


def exact_maxima():
    # For an occupied subset of subtrees, every distinct count from one
    # per subtree through its combined capacity is attainable.
    capacities = [1 << h for h, _ in CUT]
    best = [-1] * (BATCH + 1)
    for mask in range(1, 1 << len(CUT)):
        occupied = [size for j, size in enumerate(capacities) if mask & (1 << j)]
        capacity = sum(occupied)
        for d in range(len(occupied), min(capacity, BATCH) + 1):
            best[d] = max(best[d], capacity - d)
    require(best[1] == 63 and best[BATCH] == 496 and max(best[1:]) == 502, 'Ceiling differs')
    return best[1:]


def measure(tree, record, root, reference, targets):
    held = {i: reference[0, i] for i in set(targets)}
    derived = set()

    def counted_leaf(index):
        require(index not in held and index not in derived, 'Redundant WOTS+ leaf calculation')
        derived.add(index)
        return tree.leaf(index)

    paths = rebuild(record, root, targets, held, counted_leaf, tree.parent)
    require(paths == [path(reference, t) for t in targets], 'Recovered path differs from enrollment')
    expected = set()
    for h, i in CUT:
        if any((t >> h) == i for t in held):
            expected.update(range(i << h, (i + 1) << h))
    require(derived == expected.difference(held), 'Measured leaf set differs from occupied-subtree accounting')
    return paths, len(derived)


def main():
    maxima = exact_maxima()
    accepted_names = {'slhdsapuresha2128s', 'slhdsasha2128s'}
    names = [name for name in oqs.get_enabled_sig_mechanisms() if ''.join(c for c in name.lower() if c.isalnum()) in accepted_names]
    require(bool(names), 'Stock pure SLH-DSA-SHA2-128s unavailable')
    with oqs.Signature(names[0]) as signer:
        pk = bytes(signer.generate_keypair())
        sk = bytes(signer.export_secret_key())
        require(len(pk) == 32 and len(sk) == 64 and sk[32:] == pk, 'Unexpected stock key layout')
        root = pk[N:]
        tree = TopTree(sk[:N], pk[:N])
        record, reference = enrollment(tree, root)
        firsts = [i << h for h, i in CUT]
        distinct = firsts + [(i << h) + 1 for h, i in CUT if h == 6]
        repeated = firsts + [firsts[0]] * (BATCH - len(firsts))
        require(len(distinct) == len(repeated) == BATCH, 'Invalid tightness fixtures')
        _, distinct_cost = measure(tree, record, root, reference, distinct)
        _, repeated_cost = measure(tree, record, root, reference, repeated)
        require(distinct_cost == maxima[-1] and repeated_cost == max(maxima), 'Tightness replay failed')

        # Recover fixture indices from the stock signature suffix. A signer
        # knows its indices during signing. This lookup is only the test oracle.
        by_path = {path(reference, i): i for i in range(512)}
        require(len(by_path) == 512, 'Ambiguous fixture index')
        messages = [hashlib.sha256(b'Sitoshi SLH batch restore test' + bytes([j])).digest() for j in range(BATCH)]
        signatures = [bytes(signer.sign(message)) for message in messages]
        path_bytes = HEIGHT * N
        require(all(len(sig) == 7856 for sig in signatures), 'Unexpected stock signature length')
        targets = [by_path[sig[-path_bytes:]] for sig in signatures]
        recovered, stock_cost = measure(tree, record, root, reference, targets)
        for message, sig, suffix in zip(messages, signatures, recovered):
            rebuilt = sig[:-path_bytes] + suffix
            require(rebuilt == sig and signer.verify(message, rebuilt, pk), 'Stock payment replay failed')
        require(stock_cost <= maxima[len(set(targets)) - 1], 'Stock batch exceeds bound')
    print(json.dumps({'status': 'passed', 'algorithm': names[0], 'signer_record_B': len(record), 'batch_payments': BATCH, 'max_extra_leaves_by_distinct_count_1_to_16': maxima, 'tight_16_distinct_extra_leaves': distinct_cost, 'tight_repeated_extra_leaves': repeated_cost, 'distinct_indices_in_repeated_fixture': len(set(repeated)), 'stock_signatures_verified': len(signatures), 'stock_distinct_indices': len(set(targets)), 'stock_extra_leaves': stock_cost, 'scope': 'One missing batch reply, one authenticated record, held target leaves, top authentication paths only.'}, sort_keys=True))


if __name__ == '__main__':
    main()
