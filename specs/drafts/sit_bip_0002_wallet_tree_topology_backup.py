"""SIT-BIP-0002 wallet companion draft: restoring a funded script tree.

Scope. This optional wallet backup field covers full binary trees with 1..16
independently recoverable, distinct TapLeaf hashes. The enclosing descriptor
identifies this format and supplies the exact leaf versions and scripts. The
field contains only topology. Its byte count excludes that descriptor, the
funding outpoint and the authenticated funding script. This draft exercises
the council's OP_2 PUSH32 Merkle-root output and one-byte control header.

Encoding. Sort TapLeaf digests by unsigned lexicographic byte order and label
them 0 through n-1. Start with leaf 0. When inserting label k, the current
full tree has 2*k-1 nodes. Order those nodes by increasing integer mask, with
bit i set exactly when leaf i descends from the node. Select a node, including
the root if desired, and replace it with a parent of that node and the new
leaf. Append its zero-based selection index to an integer rank R, initially
zero, by R = R*(2*k-1) + index. Child orientation carries no information
because TapBranch orders its child hashes. The enclosing descriptor supplies
n. Write R unsigned big-endian in exactly ceil(bit_length(M-1)/8) bytes,
where M is the product of the insertion radices. The singleton field is empty.
Reject wrong lengths and R >= M. To decode, extract digits by division in
reverse insertion order, then perform the insertions in increasing label order.

Completeness. Removing the greatest label and contracting its parent uniquely
recovers both the previous tree and the sibling at which insertion occurred.
Induction gives a bijection between ranks [0,M) and unordered, labeled, full
binary trees. The field therefore uses the minimum fixed whole-byte width for
a standalone encoding of every such topology with the given labels.

Restore. Require the actual scriptPubKey of the intended outpoint from an
independently authenticated source. Recompute the descriptor hashes and funded
root before exposing paths. A missing descriptor, unsupported shape, duplicate
digest or commitment mismatch requires another recovery source. An optimizer
rerun does not authorize using its output for an existing deposit. Scripts,
consensus weights and transaction witnesses use their existing encodings.
"""
import hashlib
import json
import math
import random
from functools import lru_cache


def check(condition, message):
    if not condition:
        raise ValueError(message)


def capacity(n):
    check(1 <= n <= 16, 'unsupported leaf count')
    return math.prod(2 * k - 1 for k in range(1, n))


def width(n):
    return ((capacity(n) - 1).bit_length() + 7) // 8


def mask_table(tree):
    table = {}

    def visit(node):
        if isinstance(node, int):
            mask = 1 << node
        else:
            left, right = map(visit, node)
            check(left & right == 0, 'repeated leaf')
            mask = left | right
        table[mask] = node
        return mask

    visit(tree)
    return table


def replace(tree, target, replacement):
    if tree == target:
        return replacement
    if isinstance(tree, int):
        return tree
    return tuple(replace(child, target, replacement) for child in tree)


def encode(tree, n):
    field_bytes = width(n)
    check(set(v for v in mask_table(tree).values() if isinstance(v, int)) == set(range(n)), 'labels')
    digits = []
    for k in reversed(range(1, n)):
        parent = next(node for node in mask_table(tree).values() if isinstance(node, tuple) and k in node)
        sibling = parent[1] if parent[0] == k else parent[0]
        tree = replace(tree, parent, sibling)
        table = mask_table(tree)
        digits.append([table[m] for m in sorted(table)].index(sibling))
    rank = 0
    for k, digit in enumerate(reversed(digits), 1):
        rank = rank * (2 * k - 1) + digit
    return rank.to_bytes(field_bytes, 'big')


def decode(field, n):
    check(len(field) == width(n), 'topology length')
    rank = int.from_bytes(field, 'big')
    check(rank < capacity(n), 'unused topology value')
    digits = []
    for k in reversed(range(1, n)):
        rank, digit = divmod(rank, 2 * k - 1)
        digits.append(digit)
    tree = 0
    for k, digit in enumerate(reversed(digits), 1):
        table = mask_table(tree)
        sibling = table[sorted(table)[digit]]
        tree = replace(tree, sibling, (sibling, k))
    return tree


def compact_size(n):
    if n < 253:
        return bytes([n])
    for marker, size in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * size):
            return bytes([marker]) + n.to_bytes(size, 'little')
    raise ValueError('length overflow')


def tagged(tag, body):
    prefix = hashlib.sha256(tag.encode('ascii')).digest()
    return hashlib.sha256(prefix + prefix + body).digest()


def leaf_hash(leaf):
    version, script = leaf
    check(0 <= version <= 254 and version % 2 == 0, 'leaf version')
    return tagged('TapLeaf', bytes([version]) + compact_size(len(script)) + script)


def branch(left, right):
    return tagged('TapBranch', b''.join(sorted((left, right))))


def descriptor(leaves):
    capacity(len(leaves))
    rows = sorted((leaf_hash(leaf), leaf) for leaf in leaves)
    check(len({digest for digest, _ in rows}) == len(rows), 'duplicate leaf hash')
    return rows


def commitments(tree, rows):
    if isinstance(tree, int):
        return rows[tree][0], {tree: b''}
    left, a = commitments(tree[0], rows)
    right, b = commitments(tree[1], rows)
    paths = {i: path + right for i, path in a.items()}
    paths.update({i: path + left for i, path in b.items()})
    return branch(left, right), paths


def restore(field, leaves, funded_script):
    rows = descriptor(leaves)
    root, paths = commitments(decode(field, len(rows)), rows)
    check(funded_script == bytes.fromhex('5220') + root, 'funding commitment')
    return {rows[i][1]: bytes([rows[i][1][0]]) + path for i, path in paths.items()}


def opens(leaf, control, funded_script):
    if not control or control[0] != leaf[0] or (len(control) - 1) % 32:
        return False
    digest = leaf_hash(leaf)
    for pos in range(1, len(control), 32):
        digest = branch(digest, control[pos:pos + 32])
    return funded_script == bytes.fromhex('5220') + digest


@lru_cache(None)
def split_trees(bits):
    # Independent oracle: partition at the root. Put the lowest label on the
    # left to enumerate each unordered split exactly once.
    if bits.bit_count() == 1:
        return (bits.bit_length() - 1,)
    result = []
    left = (bits - 1) & bits
    while left:
        if left & (bits & -bits):
            for a in split_trees(left):
                for b in split_trees(bits ^ left):
                    result.append((a, b))
        left = (left - 1) & bits
    return tuple(result)


def exhaustive():
    counts = []
    for n in range(1, 8):
        trees = split_trees((1 << n) - 1)
        seen = set()
        for tree in trees:
            field = encode(tree, n)
            check(field not in seen, 'rank collision')
            seen.add(field)
            check(mask_table(tree).keys() == mask_table(decode(field, n)).keys(), 'different clades')
        check(len(seen) == capacity(n), 'missing topology')
        counts.append(len(seen))
    return counts


def must_reject(call, *args):
    try:
        call(*args)
    except ValueError:
        return
    raise AssertionError('unexpected acceptance')


def fixture(n):
    # Reuse T2612's selected depth profiles with fresh hashlock scripts. This
    # verifies backup geometry and inclusion, not authorization to spend.
    leaves = [(192, bytes.fromhex('a820') + hashlib.sha256(bytes([i])).digest() + bytes([135])) for i in range(n)]
    rows = descriptor(leaves)
    tree = ((n - 4, n - 3), (n - 2, n - 1))
    for i in reversed(range(n - 4)):
        tree = (i, tree)
    root, original_paths = commitments(tree, rows)
    funded = bytes.fromhex('5220') + root
    field = encode(tree, n)
    check(len(field) == 3, 'fixture width')
    controls = restore(field, list(reversed(leaves)), funded)
    depths = []
    for i, (_, leaf) in enumerate(rows):
        control = controls[leaf]
        check(control == bytes([leaf[0]]) + original_paths[i], 'changed control bytes')
        check(opens(leaf, control, funded), 'failed opening')
        depths.append((len(control) - 1) // 32)
    check(depths == list(range(1, n - 3)) + [n - 2] * 4, 'T2612 depths')
    for bit in range(len(field) * 8):
        changed = (int.from_bytes(field, 'big') ^ (1 << bit)).to_bytes(len(field), 'big')
        must_reject(restore, changed, leaves, funded)
    for bad in (field[:-1], b'\x00' + field, capacity(n).to_bytes(width(n), 'big')):
        must_reject(restore, bad, leaves, funded)
    must_reject(restore, field, leaves, bytes.fromhex('5120') + root)
    must_reject(restore, field, leaves, funded[:-1] + bytes([funded[-1] ^ 1]))
    must_reject(restore, field, leaves[:-1] + [leaves[0]], funded)
    must_reject(restore, field, leaves[:-1] + [(192, leaves[-1][1] + b'\x61')], funded)
    return {'leaves': n, 'field_hex': field.hex(), 'topology_B': len(field), 'depths': depths, 'funded_script_hex': funded.hex(), 'exact_controls_restored': len(controls), 'single_bit_field_edits_rejected': 8 * len(field)}


def main():
    counts = exhaustive()
    rng = random.Random(2612)
    sampled = {}
    for n in range(8, 17):
        ranks = {0, capacity(n) - 1}
        ranks.update(rng.randrange(capacity(n)) for _ in range(64))
        for rank in ranks:
            field = rank.to_bytes(width(n), 'big')
            check(encode(decode(field, n), n) == field, 'noncanonical round trip')
        sampled[n] = len(ranks)
    print(json.dumps({'status': 'passed', 'exhaustive_tree_counts_n1_to_7': counts, 'sampled_ranks': sampled, 'funded_fixtures': [fixture(8), fixture(9)], 'scope': 'Wallet topology field only. Supplied descriptor and authenticated funding output. No verifier timing or release-price evidence.'}, sort_keys=True))


if __name__ == '__main__':
    main()
