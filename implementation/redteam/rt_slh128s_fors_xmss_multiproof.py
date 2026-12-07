"""Measure explicit Merkle openings in stock SHA2-128s signatures on one public key.

Frame layout, with the ordered messages and key supplied by the caller:
all randomizers, all WOTS+ signatures in payment/layer order, distinct FORS
secrets, then canonical Merkle boundary nodes. Addresses determine both
final tables. The verifier consumes the frame without the stock signatures.
"""
import hashlib
import json
from collections import defaultdict

import oqs


N = 16
K = 14
A = 12
D = 7
H = 9
WOTS = 35
FORS_TREE = 3
XMSS_TREE = 2


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).digest()


def u32(n):
    return n.to_bytes(4, 'big')


def thash(pad, layer, tree, kind, keypair, field1, field2, data):
    address = bytes([layer]) + tree.to_bytes(8, 'big') + bytes([kind])
    address += u32(keypair) + u32(field1) + u32(field2)
    return sha(pad + address + data)[:N]


def walks(pk, message, randomizer):
    # Pure FIPS 205 signing, empty context. SHA2-128s needs one MGF1 block.
    inner = sha(randomizer + pk + b'\x00\x00' + message)
    digest = sha(randomizer + pk[:N] + inner + u32(0))
    indices = int.from_bytes(digest[:21], 'big')
    tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(digest[28:30], 'big') & 511
    forest = []
    for j in range(K):
        pos = (indices >> (A * (K - 1 - j))) & 4095
        forest.append(((0, tree, FORS_TREE, leaf, j), pos))
    hypertree = []
    for layer in range(D):
        hypertree.append(((layer, tree, XMSS_TREE, 0, 0), leaf))
        tree, leaf = tree >> H, tree & 511
    return forest, hypertree


def boundary(positions, height):
    active = set(positions)
    for level in range(height):
        for sibling in sorted({pos ^ 1 for pos in active} - active):
            yield level, sibling
        active = {pos >> 1 for pos in active}


def height(group):
    return A if group[2] == FORS_TREE else H


def plan(pk, messages, randomizers):
    check(len(messages) == len(randomizers) and messages, 'payment count')
    routes = [walks(pk, msg, r) for msg, r in zip(messages, randomizers)]
    positions = defaultdict(set)
    secret_slots = set()
    for forest, hypertree in routes:
        secret_slots.update(forest)
        for group, pos in forest + hypertree:
            positions[group].add(pos)
    node_slots = [(group, level, pos) for group in sorted(positions)
                  for level, pos in boundary(positions[group], height(group))]
    return routes, sorted(secret_slots), node_slots


def remember(table, slot, value):
    check(table.setdefault(slot, value) == value, 'inconsistent shared address')


def encode(pk, messages, signatures):
    check(len(messages) == len(signatures), 'encoder payment count')
    randomizers = [sig[:N] for sig in signatures]
    routes, secret_slots, node_slots = plan(pk, messages, randomizers)
    secrets, nodes = {}, {}
    wots = []
    for sig, (forest, hypertree) in zip(signatures, routes):
        check(len(sig) == 7856, 'stock signature size')
        offset = N
        for group, pos in forest + hypertree:
            if group[2] == FORS_TREE:
                remember(secrets, (group, pos), sig[offset:offset + N])
                offset += N
            else:
                wots.append(sig[offset:offset + WOTS * N])
                offset += WOTS * N
            for level in range(height(group)):
                slot = (group, level, (pos >> level) ^ 1)
                remember(nodes, slot, sig[offset:offset + N])
                offset += N
        check(offset == len(sig), 'stock layout')
    frame = b''.join(randomizers + wots)
    frame += b''.join(secrets[slot] for slot in secret_slots)
    frame += b''.join(nodes[slot] for slot in node_slots)
    forest_bytes = N * (len(secret_slots) + sum(g[2] == FORS_TREE for g, _, _ in node_slots))
    low_bytes = N * sum(g[2] == XMSS_TREE and g[0] < 2 for g, _, _ in node_slots)
    return frame, forest_bytes, low_bytes


def merkle_root(pad, group, leaves, nodes):
    layer, tree, kind, keypair, subtree = group
    depth = height(group)
    current = leaves
    for level in range(depth):
        parents = {}
        for parent in {pos >> 1 for pos in current}:
            left = 2 * parent
            right = left + 1
            a = current[left] if left in current else nodes[group, level, left]
            b = current[right] if right in current else nodes[group, level, right]
            index = (subtree << (depth - level - 1)) + parent
            parents[parent] = thash(pad, layer, tree, kind, keypair, level + 1, index, a + b)
        current = parents
    return current[0]


def wots_leaf(pad, group, pos, message, signature):
    layer, tree = group[:2]
    digits = [v for byte in message for v in (byte >> 4, byte & 15)]
    checksum = sum(15 - v for v in digits)
    digits.extend([(checksum >> shift) & 15 for shift in (8, 4, 0)])
    endpoints = []
    for chain, digit in enumerate(digits):
        value = signature[chain * N:(chain + 1) * N]
        for step in range(digit, 15):
            value = thash(pad, layer, tree, 0, pos, chain, step, value)
        endpoints.append(value)
    return thash(pad, layer, tree, 1, pos, 0, 0, b''.join(endpoints))


def verify_frame(pk, messages, frame):
    offset = 0

    def take(size):
        nonlocal offset
        value = frame[offset:offset + size]
        check(len(value) == size, 'truncated frame')
        offset += size
        return value

    check(len(pk) == 2 * N, 'public key size')
    pad = pk[:N].ljust(64, b'\x00')
    randomizers = [take(N) for _ in messages]
    routes, secret_slots, node_slots = plan(pk, messages, randomizers)
    wots = [[take(WOTS * N) for _ in range(D)] for _ in messages]
    forest_leaves = defaultdict(dict)
    for group, pos in secret_slots:
        layer, tree, kind, keypair, subtree = group
        forest_leaves[group][pos] = thash(pad, layer, tree, kind, keypair, 0,
                                           (subtree << A) + pos, take(N))
    nodes = {slot: take(N) for slot in node_slots}
    check(offset == len(frame), 'trailing frame bytes')
    roots = {g: merkle_root(pad, g, leaves, nodes) for g, leaves in forest_leaves.items()}
    messages_at_layer = []
    for forest, _ in routes:
        group, _ = forest[0]
        root_list = b''.join(roots[g] for g, _ in forest)
        messages_at_layer.append(thash(pad, 0, group[1], 4, group[3], 0, 0, root_list))
    for layer in range(D):
        leaves = defaultdict(dict)
        for i, (_, hypertree) in enumerate(routes):
            group, pos = hypertree[layer]
            leaf = wots_leaf(pad, group, pos, messages_at_layer[i], wots[i][layer])
            remember(leaves[group], pos, leaf)
        roots = {g: merkle_root(pad, g, entries, nodes) for g, entries in leaves.items()}
        messages_at_layer = [roots[hypertree[layer][0]] for _, hypertree in routes]
    return all(root == pk[N:] for root in messages_at_layer)


def main():
    check(list(boundary([0, 1, 2, 2], 2)) == [(0, 3)], 'overlapping path test')
    check(list(boundary(range(8), 3)) == [], 'complete subtree test')
    aliases = {'slhdsapuresha2128s', 'slhdsasha2128s'}
    names = [name for name in oqs.get_enabled_sig_mechanisms()
             if ''.join(c for c in name.lower() if c.isalnum()) in aliases]
    check(bool(names), 'pure FIPS 205 SHA2-128s mechanism unavailable')
    algorithm = sorted(names)[0]
    messages = [sha(b'Sitoshi SLH multiproof payment\x00' + u32(i)) for i in range(64)]
    with oqs.Signature(algorithm) as signer:
        pk = signer.generate_keypair()
        signatures = [signer.sign(message) for message in messages]
        check(all(signer.verify(m, s, pk) for m, s in zip(messages, signatures)), 'stock verification')
    duplicate, _, _ = encode(pk, [messages[0]] * 2, [signatures[0]] * 2)
    check(verify_frame(pk, [messages[0]] * 2, duplicate), 'duplicate-path replay')
    rows = []
    for count in (16, 64):
        panel = messages[:count]
        frame, forest, low = encode(pk, panel, signatures[:count])
        check(verify_frame(pk, panel, frame), 'independent root verification')
        changed = frame[:-1] + bytes([frame[-1] ^ 1])
        check(not verify_frame(pk, panel, changed), 'changed boundary node accepted')
        rows.append({'payments': count, 'stock_signature_B': sum(map(len, signatures[:count])),
                     'complete_frame_B': len(frame), 'fors_secret_and_boundary_B': forest,
                     'xmss_lowest_two_boundary_B': low, 'counted_subset_B': forest + low,
                     'counted_subset_excludes_strict_sub_50000_B': forest + low >= 50000,
                     'verified_public_root_hex': pk[N:].hex(), 'frame_sha256': sha(frame).hex()})
    print(json.dumps({'algorithm': algorithm, 'rows': rows, 'duplicate_path_replay': True,
                      'scope': 'One fresh shared key, empty receiver cache, ordered messages supplied. Each distinct required opening occupies one 16-byte field at its address. Subset charge excludes randomizers, all WOTS+ bytes and five upper XMSS layers. No bound on succinct proofs or alternative signature relations.'}))


if __name__ == '__main__':
    main()
