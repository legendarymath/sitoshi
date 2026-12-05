"""Wallet-side opening selection for the SIT-BIP-0102 R2 recovery review.

The caller supplies exact salts from a restored receive descriptor and the
child derivation for that descriptor. Indices are in one receive namespace,
with one selected deposit per index. The objective is opening count. The
transaction encoder, consensus ordering and deposit tags are outside this test.
The self-test uses public fixture keys and its own labeled child derivation.
"""

import hashlib
import hmac
import json
from functools import lru_cache
from typing import NamedTuple


class Opening(NamedTuple):
    start: int
    height: int
    seed: bytes


def expand(seed, height, children):
    layer = [seed]
    for _ in range(height):
        layer = [child for parent in layer for child in children(parent)]
    return layer


def plan_openings(selected_salts, available_parents, children):
    """Select the fewest backed-up openings that recover exactly these salts.

    available_parents maps (aligned start, height) to an available node seed.
    A singleton is always recoverable because the caller supplied its salt.
    A parent is usable only if every descendant is selected and every derived
    salt matches. Aligned binary intervals are disjoint or nested, so taking
    the largest usable interval at the first uncovered index minimizes count.
    """
    ordered = sorted(selected_salts)
    if any(i < 0 or len(selected_salts[i]) != 32 for i in ordered):
        raise ValueError('expected nonnegative receive indices and 32-byte salts')
    result = []
    cursor = 0
    while cursor < len(ordered):
        start = ordered[cursor]
        chosen = Opening(start, 0, selected_salts[start])
        remaining = len(ordered) - cursor
        for height in range(remaining.bit_length() - 1, 0, -1):
            width = 1 << height
            if start % width or ordered[cursor + width - 1] != start + width - 1:
                continue
            seed = available_parents.get((start, height))
            if seed is None or len(seed) != 32:
                continue
            recovered = expand(seed, height, children)
            if recovered == [selected_salts[i] for i in range(start, start + width)]:
                chosen = Opening(start, height, seed)
                break
        result.append(chosen)
        cursor += 1 << chosen.height
    return result


def fixture_children(seed):
    return tuple(hmac.digest(seed, b'Sitoshi/test/restore-child/' + branch, 'sha256')
                 for branch in (b'L', b'R'))


def fixture_inventory(height):
    parents = {}
    leaves = {}

    def visit(start, level, seed):
        if level == 0:
            leaves[start] = seed
            return
        parents[start, level] = seed
        left, right = fixture_children(seed)
        visit(start, level - 1, left)
        visit(start + (1 << (level - 1)), level - 1, right)

    visit(0, height, hashlib.sha256(b'Sitoshi/test/public-tree-root').digest())
    return parents, leaves


def oracle_count(selected, tree_slots, slots):
    """Exact-cover oracle using known fixture provenance, independent of seed bytes."""
    @lru_cache(maxsize=None)
    def minimum(remaining):
        if not remaining:
            return 0
        first_bit = remaining & -remaining
        first = first_bit.bit_length() - 1
        best = 1 + minimum(remaining ^ first_bit)
        width = 2
        while first + width <= slots and first % width == 0:
            interval = ((1 << width) - 1) << first
            if remaining & interval == interval and tree_slots & interval == interval:
                best = min(best, 1 + minimum(remaining ^ interval))
            width *= 2
        return best

    return minimum(selected)


def recover(openings):
    salts = {}
    for start, height, seed in openings:
        for offset, salt in enumerate(expand(seed, height, fixture_children)):
            index = start + offset
            if index in salts:
                raise ValueError('wallet openings overlap')
            salts[index] = salt
    return salts


def self_test():
    slots = 8
    parents, tree = fixture_inventory(3)
    scan_key = hashlib.sha256(b'Sitoshi/test/public-flat-scan-key').digest()
    flat = {i: hmac.digest(scan_key, i.to_bytes(4, 'big'), 'sha256') for i in range(slots)}
    assert all(flat[i] != tree[i] for i in range(slots))
    cases = 0
    savings_cases = 0
    for tree_slots in range(1 << slots):
        restored = {i: tree[i] if tree_slots & (1 << i) else flat[i] for i in range(slots)}
        for mask in range(1 << slots):
            selected = {i: salt for i, salt in restored.items() if mask & (1 << i)}
            openings = plan_openings(selected, parents, fixture_children)
            assert recover(openings) == selected, (tree_slots, mask, 'recovery')
            assert len(openings) == oracle_count(mask, tree_slots, slots), (tree_slots, mask, 'count')
            cases += 1
            savings_cases += len(openings) < len(selected)

    def pair_count(salts, inventory):
        selected = {i: salts[i] for i in (0, 1)}
        plan = plan_openings(selected, inventory, fixture_children)
        assert recover(plan) == selected
        return len(plan)

    wrong_parent = {(0, 1): parents[2, 1]}
    pair = {
        'tree_backup_with_matching_parent': pair_count(tree, parents),
        'same_tree_salts_with_leaf_only_backup': pair_count(tree, {}),
        'same_tree_salts_with_wrong_parent': pair_count(tree, wrong_parent),
        'flat_hmac_backup': pair_count(flat, {}),
        'flat_salts_with_unrelated_tree_inventory': pair_count(flat, parents),
    }
    assert pair == {
        'tree_backup_with_matching_parent': 1,
        'same_tree_salts_with_leaf_only_backup': 2,
        'same_tree_salts_with_wrong_parent': 2,
        'flat_hmac_backup': 2,
        'flat_salts_with_unrelated_tree_inventory': 2,
    }
    return {
        'scope': 'wallet inventory and recovery under a public fixture KDF',
        'receive_slots': slots,
        'source_mix_and_selection_cases': cases,
        'cases_using_fewer_openings_than_selected_deposits': savings_cases,
        'adjacent_pair_opening_counts': pair,
        'consensus_validator_exercised': False,
        'source_sha256': hashlib.sha256(__import__('pathlib').Path(__file__).read_bytes()).hexdigest(),
    }


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so all verification assertions execute')
    print(json.dumps(self_test(), sort_keys=True))
