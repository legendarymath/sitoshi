"""Recover the grouping of a small, balanced P2MR tree from an authenticated output.

Inputs are the exact scriptPubKey from the wallet's confirmed funding record and
an independently recovered inventory of distinct leaf commitments. The caller
must establish the funding record's chain membership. The script fixtures end
in OP_FALSE and exercise commitment recovery only. No spend is broadcast.
"""

import hashlib
import itertools
import json
import math
import time
from collections import Counter


VERIFY_CMD = 'python3 implementation/crypto/p2mr_wallet_tree_layout_restore.py'
P2MR_PREFIX = bytes.fromhex('5220')
TAPROOT_PREFIX = bytes.fromhex('5120')
SIZES = (2, 4, 8)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def tag_prefix(name):
    digest = hashlib.sha256(name.encode('ascii')).digest()
    return digest + digest


TAP_LEAF = tag_prefix('TapLeaf')
TAP_BRANCH = tag_prefix('TapBranch')


def fixture_leaves(n):
    leaves = []
    for index in range(n):
        data = hashlib.sha256(b'Sitoshi layout fixture/' + bytes([index])).digest()
        script = b'\x20' + data + b'\x75\x00'
        # These fixture scripts are short enough for one-byte CompactSize.
        leaf = hashlib.sha256(TAP_LEAF + b'\xc0' + bytes([len(script)]) + script)
        leaves.append(leaf.digest())
    return leaves


def branch(left, right):
    first, second = sorted((left, right))
    return hashlib.sha256(TAP_BRANCH + first + second).digest()


def enrolled_root(nodes):
    if len(nodes) == 1:
        return nodes[0]
    middle = len(nodes) // 2
    return branch(enrolled_root(nodes[:middle]), enrolled_root(nodes[middle:]))


def validate_inventory(leaves):
    require(len(leaves) in SIZES, 'unsupported search size')
    require(all(isinstance(leaf, bytes) and len(leaf) == 32 for leaf in leaves),
            'invalid leaf commitment')
    require(len(set(leaves)) == len(leaves), 'ambiguous duplicate leaf identifiers')


def root_and_path(leaves, order, target=None):
    level = [leaves[index] for index in order]
    position = order.index(target) if target is not None else None
    siblings = []
    while len(level) > 1:
        if position is not None:
            siblings.append(level[position ^ 1])
            position //= 2
        level = [branch(level[i], level[i + 1]) for i in range(0, len(level), 2)]
    return level[0], siblings


def index_layouts(leaves):
    validate_inventory(leaves)
    representatives = {}
    counts = Counter()
    for order in itertools.permutations(range(len(leaves))):
        root, _ = root_and_path(leaves, order)
        representatives.setdefault(root, order)
        counts[root] += 1
    return representatives, counts


def select_layout(script_pubkey, representatives):
    if len(script_pubkey) != 34 or script_pubkey[:2] != P2MR_PREFIX:
        return None
    return representatives.get(script_pubkey[2:])


def recover_with_record(script_pubkey, leaves, record):
    # Local backup format: one version byte, one count byte, then one stable
    # inventory index per leaf in depth-first order. Version 1 means balanced.
    validate_inventory(leaves)
    order = tuple(record[2:])
    if record[:2] != bytes([1, len(leaves)]) or sorted(order) != list(range(len(leaves))):
        return None
    root, _ = root_and_path(leaves, order)
    return order if P2MR_PREFIX + root == script_pubkey else None


def trial(n):
    leaves = fixture_leaves(n)
    # Interleave the inventory so a wallet sorting by inventory index cannot
    # accidentally reconstruct all of the enrolled trees in this experiment.
    issued = tuple(range(0, n, 2)) + tuple(range(1, n, 2))
    root = enrolled_root([leaves[index] for index in issued])
    output = P2MR_PREFIX + root
    started = time.process_time_ns()
    representatives, counts = index_layouts(leaves)
    search_cpu_ns = time.process_time_ns() - started
    swaps = 2 ** (n - 1)
    require(sum(counts.values()) == math.factorial(n), 'incomplete enumeration')
    require(set(counts.values()) == {swaps}, 'unexpected layout multiplicity')
    require(len(representatives) == math.factorial(n) // swaps, 'unexpected root count')
    recovered = select_layout(output, representatives)
    require(recovered is not None, 'funded layout missing')
    require(select_layout(TAPROOT_PREFIX + root, representatives) is None, 'wrong witness version')
    require(select_layout(output + b'\x00', representatives) is None, 'trailing output byte')

    path_sizes = []
    for index, leaf in enumerate(leaves):
        _, path = root_and_path(leaves, recovered, index)
        opened = leaf
        for sibling in path:
            opened = branch(opened, sibling)
        require(P2MR_PREFIX + opened == output, 'membership check failed')
        path_sizes.append(len(b''.join(path)))

    record = bytes([1, n, *issued])
    require(recover_with_record(output, leaves, record) == issued, 'saved grouping failed')
    require(recover_with_record(output, leaves, record[:-1]) is None, 'truncated grouping accepted')
    require(recover_with_record(output, leaves, record + b'\x00') is None, 'trailing index accepted')
    wrong_leaf = list(leaves)
    wrong_leaf[-1] = hashlib.sha256(b'substituted commitment').digest()
    wrong_roots, _ = index_layouts(wrong_leaf)
    require(select_layout(output, wrong_roots) is None, 'substituted inventory matched')
    require(recover_with_record(output, wrong_leaf, record) is None, 'saved record accepted wrong leaf')

    unbalanced_checked = False
    inventory_order_matches = enrolled_root(leaves) == root
    if n >= 4:
        require(not inventory_order_matches, 'fixture did not distinguish grouping')
        require(recover_with_record(output, leaves, bytes([1, n, *range(n)])) is None,
                'well-formed record for another tree accepted')
        unbalanced_root = leaves[0]
        for leaf in leaves[1:]:
            unbalanced_root = branch(unbalanced_root, leaf)
        require(select_layout(P2MR_PREFIX + unbalanced_root, representatives) is None,
                'out-of-model tree reported as recovered')
        unbalanced_checked = True

    return {'leaves': n, 'output_script_hex': output.hex(), 'orders_tested': sum(counts.values()),
            'distinct_balanced_roots': len(counts), 'orders_per_root': counts[root],
            'inventory_order_matches_funding': inventory_order_matches,
            'paths_verified': len(path_sizes), 'sibling_hash_bytes_per_path': path_sizes,
            'saved_layout_hex': record.hex(), 'saved_layout_bytes': len(record),
            'unbalanced_control_checked': unbalanced_checked, 'search_process_cpu_ns': search_cpu_ns}


def main():
    rows = [trial(size) for size in SIZES]
    print(json.dumps({'result': 'PASS', 'verify_cmd': VERIFY_CMD, 'rows': rows,
                      'backup_scope': 'Layout bytes assume a separately restored inventory with stable indices. Sibling bytes exclude the leaf, control prefix, keys and scripts.',
                      'recovery_scope': 'A failed bounded search leaves the deposit unresolved. Distinct-leaf balanced fixtures only. The funding transaction, PQ spend validation and signer recovery are outside this test.'}, sort_keys=True))


if __name__ == '__main__':
    main()
