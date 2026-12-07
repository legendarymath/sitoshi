"""SIT-BIP-0002 wallet recovery when the T2613 topology field is unavailable.

Inputs are the complete descriptor's distinct 32-byte leaf commitments and the
exact scriptPubKey independently authenticated for the intended funding outpoint.
This profile covers binary TapBranch trees with a direct 52 20 <root> output.
The calling wallet retains the script and leaf version associated with each hash.
It must derive those commitments itself. A host-supplied list or output address
alone does not establish which outpoint or spending policy the owner intended.

For one through nine leaves, enumerate all unordered full binary trees over the
leaf set. At each node, placing the lowest-index leaf on one side enumerates each
unordered partition exactly once. For a match, reconstruct its tree, obtain the
bottom-up siblings for every leaf, and independently fold every opening against
the funded root before releasing the map. A missing match leaves recovery
unresolved. An interrupted search also leaves recovery unresolved. Neither
outcome authorizes signing. Binding to the original tree assumes collision
resistance of the tagged branch hash and authenticated descriptor leaf hashes.

This is an optional offline wallet operation. It adds zero bytes to the funding
output, spending witness and backup. The wallet can still use the T2613 field
when present. The nine-leaf ceiling bounds a single recovery request. Consensus
nodes do no search. The output of this procedure is a set of public paths.
Spending still requires the script, its authorization and the intended payment.
"""
import hashlib
import json
import math
import resource
import time
from functools import lru_cache


LIMIT = 9
CACHE_LEAVES = 5
TAG = hashlib.sha256(b'TapBranch').digest()
PREFIX = TAG + TAG


def require(condition, message):
    if not condition:
        raise ValueError(message)


def branch(a, b):
    lo, hi = (a, b) if a < b else (b, a)
    return hashlib.sha256(PREFIX + lo + hi).digest()


def tree_count(n):
    return math.prod(range(1, 2 * n - 2, 2))


@lru_cache(maxsize=512)
def partitions(mask):
    # The anchor belongs to the left set. Iterate nonempty right subsets.
    rest = mask ^ (mask & -mask)
    right = rest
    result = []
    while right:
        left = mask ^ right
        # Keep the smaller side in the inner loop. At the supported sizes it
        # always fits the cache, even when the larger side must be streamed.
        pair = (left, right) if left.bit_count() >= right.bit_count() else (right, left)
        result.append(pair)
        right = (right - 1) & rest
    return tuple(result)


class TreeSearch:
    def __init__(self, descriptor_leaves):
        require(1 <= len(descriptor_leaves) <= LIMIT, 'unsupported descriptor leaf count')
        require(all(isinstance(x, bytes) and len(x) == 32 for x in descriptor_leaves), 'invalid leaf commitment')
        require(len(set(descriptor_leaves)) == len(descriptor_leaves), 'duplicate leaf commitment')
        self.leaves = tuple(sorted(descriptor_leaves))
        self.full = (1 << len(self.leaves)) - 1
        self.cache = {}

    def roots(self, mask):
        if mask.bit_count() > CACHE_LEAVES:
            return self.generate(mask)
        if mask not in self.cache:
            self.cache[mask] = tuple(self.generate(mask))
        return self.cache[mask]

    def generate(self, mask):
        if mask.bit_count() == 1:
            yield self.leaves[mask.bit_length() - 1]
            return
        for large, small in partitions(mask):
            inner = self.roots(small)
            for a in self.roots(large):
                for b in inner:
                    yield branch(a, b)

    def tree_at(self, mask, ordinal):
        if mask.bit_count() == 1:
            require(ordinal == 0, 'invalid singleton ordinal')
            return self.leaves[mask.bit_length() - 1]
        for large, small in partitions(mask):
            inner_size = tree_count(small.bit_count())
            group = tree_count(large.bit_count()) * inner_size
            if ordinal < group:
                outer, inner = divmod(ordinal, inner_size)
                return self.tree_at(large, outer), self.tree_at(small, inner)
            ordinal -= group
        raise ValueError('tree ordinal out of range')

    def recover(self, funding_script):
        require(isinstance(funding_script, bytes) and len(funding_script) == 34 and funding_script[:2] == bytes.fromhex('5220'), 'expected direct v2 root')
        expected = funding_script[2:]
        for checked, candidate in enumerate(self.roots(self.full), 1):
            if candidate == expected:
                root, paths = openings(self.tree_at(self.full, checked - 1))
                require(root == expected and set(paths) == set(self.leaves), 'incomplete reconstruction')
                for leaf, siblings in paths.items():
                    digest = leaf
                    for sibling in siblings:
                        digest = branch(digest, sibling)
                    require(digest == expected, 'opening differs from funded root')
                return paths, checked
        require(checked == tree_count(len(self.leaves)), 'incomplete search')
        return None, checked


def openings(tree):
    if isinstance(tree, bytes):
        return tree, {tree: ()}
    left, a = openings(tree[0])
    right, b = openings(tree[1])
    paths = {leaf: path + (right,) for leaf, path in a.items()}
    paths.update({leaf: path + (left,) for leaf, path in b.items()})
    return branch(left, right), paths


def funding_fixture(tree):
    # Independent funding-side construction. Record siblings while walking
    # from the root down, then reverse at each leaf to get the witness order.
    def commit(node):
        if isinstance(node, bytes):
            return node
        children = sorted(commit(child) for child in node)
        return hashlib.sha256(b''.join([TAG, TAG] + children)).digest()

    paths = {}

    def walk(node, ancestors):
        if isinstance(node, bytes):
            paths[node] = tuple(reversed(ancestors))
            return
        left, right = node
        walk(left, ancestors + [commit(right)])
        walk(right, ancestors + [commit(left)])

    walk(tree, [])
    return bytes.fromhex('5220') + commit(tree), paths


def leaf_set(n):
    return [hashlib.sha256(b'Sitoshi/topology-loss/fixture/' + bytes([i])).digest() for i in range(n)]


def all_small_trees(leaves):
    # Independent oracle: insert each new labeled leaf above every node of
    # the old tree, including the root. Deleting the new leaf inverts insertion.
    def insert(node, leaf):
        yield node, leaf
        if isinstance(node, tuple):
            left, right = node
            for changed in insert(left, leaf):
                yield changed, right
            for changed in insert(right, leaf):
                yield left, changed

    trees = [leaves[0]]
    for leaf in leaves[1:]:
        trees = [changed for tree in trees for changed in insert(tree, leaf)]
    return trees


def exhaustive():
    counts = []
    for n in range(1, 7):
        leaves = leaf_set(n)
        search = TreeSearch(leaves)
        expected = {funding_fixture(tree)[0][2:] for tree in all_small_trees(leaves)}
        seen = set()
        for rank, digest in enumerate(search.roots(search.full)):
            require(digest not in seen, 'duplicate candidate')
            seen.add(digest)
            require(openings(search.tree_at(search.full, rank))[0] == digest, 'rank changed tree')
        require(seen == expected and len(seen) == tree_count(n), 'insertion oracle disagrees')
        counts.append(len(seen))
    return counts


def run_case(n, missing_leaf):
    leaves = leaf_set(n)
    # Construct the funded tree before giving the recovery wallet its inputs.
    # Uneven subtrees and interleaved labels exercise partition and path order.
    a, b, c, d, e, f, g, h = leaves[:8]
    tree = (((a, f), (c, h)), (e, (b, (g, d))))
    if n == 9:
        tree = (tree, leaves[8])
    script, expected_paths = funding_fixture(tree)
    descriptor = list(reversed(leaves))
    if missing_leaf:
        descriptor[0] = hashlib.sha256(b'unrelated descriptor leaf').digest()
    search = TreeSearch(descriptor)
    start = time.process_time_ns()
    paths, checked = search.recover(script)
    elapsed = time.process_time_ns() - start
    if missing_leaf:
        require(paths is None and checked == tree_count(n), 'wrong descriptor accepted or search cut short')
    else:
        require(paths == expected_paths, 'recovered siblings differ from funded paths')
    return {'leaves': n, 'descriptor_leaf_replaced': missing_leaf, 'funded_script_hex': script.hex(), 'candidates_checked': checked, 'exact_paths_returned': 0 if paths is None else len(paths), 'search_cpu_s': elapsed / 1e9, 'cached_subtree_digests': sum(map(len, search.cache.values()))}


def invalid_inputs():
    leaf = leaf_set(1)[0]
    actions = [lambda: TreeSearch([]), lambda: TreeSearch([leaf, leaf]), lambda: TreeSearch(leaf_set(10)), lambda: TreeSearch([leaf[:-1]]), lambda: TreeSearch([leaf]).recover(b'\x51\x20' + leaf), lambda: TreeSearch([leaf]).recover(b'\x52\x20' + leaf[:-1])]
    for action in actions:
        try:
            action()
        except ValueError:
            continue
        raise ValueError('invalid input accepted')
    return len(actions)


if __name__ == '__main__':
    coverage = exhaustive()
    invalid = invalid_inputs()
    rows = [run_case(n, damaged) for n in (8, 9) for damaged in (False, True)]
    print(json.dumps({'status': 'passed', 'schema': 'sitoshi-wallet-topology-loss/1', 'independent_tree_counts': coverage, 'invalid_inputs_rejected': invalid, 'recovery_cases': rows, 'linux_peak_process_RSS_KiB': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, 'scope': 'Synthetic distinct leaf commitments and independently constructed funding fixtures. CPU covers search through path checking. Peak RSS covers the entire Python process including oracle tests. This recovers public paths given the complete descriptor and trusted output. Physical verifier pricing remains open.'}, sort_keys=True))
