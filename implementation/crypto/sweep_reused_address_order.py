"""Measure SIT-BIP-0102 opening bytes when distinct UTXOs reuse a receive address.

Both planners run before review and signing. Each input position identifies a
separate fixture UTXO. Equal receive slots mean equal salts under one ML-DSA
key. The wallet model permits an opening to appear more than once if it covers
separate inputs. A council-validator replay is needed to qualify that case.
The receipt counts CompactSize-prefixed opening items only.
"""

from collections import Counter, defaultdict, deque
from functools import lru_cache
import hashlib
from itertools import product
import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


def children(seed):
    # Public fixture KDF. The planner depends only on the recovered leaf order.
    return tuple(hashlib.sha256(b'Sitoshi wallet order fixture' + bytes([side]) + seed).digest()
                 for side in (0, 1))


def expand(seed, height):
    if height == 0:
        return (seed,)
    left, right = children(seed)
    return expand(left, height - 1) + expand(right, height - 1)


def inventories():
    root = hashlib.sha256(b'Sitoshi repeated receive address fixture').digest()
    salts = expand(root, 2)
    leaves = {(i,): salt for i, salt in enumerate(salts)}
    left, right = children(root)
    sources = {
        'leaves': [],
        'left_parent': [(0, 1, left)],
        'both_parents': [(0, 1, left), (2, 1, right)],
        'complete_tree': [(0, 1, left), (2, 1, right), (0, 2, root)],
        'unrelated_parent': [(0, 1, right)],
    }
    result = {}
    for name, candidates in sources.items():
        items = dict(leaves)
        for start, height, seed in candidates:
            span = tuple(range(start, start + (1 << height)))
            if expand(seed, height) == tuple(salts[i] for i in span):
                items[span] = bytes([height]) + seed
        # CompactSize uses a single byte at both fixture payload lengths.
        result[name] = {span: bytes([len(raw)]) + raw for span, raw in items.items()}
    require(result['unrelated_parent'] == result['leaves'], 'unrelated backup admitted')
    return result


def fixed_order(slots, items):
    # Shortest suffix decomposition of exactly this input order.
    best = {len(slots): (0, ())}
    for pos in reversed(range(len(slots))):
        choices = []
        for span, wire in items.items():
            end = pos + len(span)
            if slots[pos:end] == span:
                tail_bytes, tail = best[end]
                choices.append((len(wire) + tail_bytes, (span,) + tail))
        best[pos] = min(choices)
    return best[0][1]


def wallet_order(slots, items):
    # Available subtrees are nested or disjoint. Consume complete larger
    # subtrees first, retaining multiplicity for repeated receive addresses.
    remaining = Counter(slots)
    plan = []
    for span in sorted(items, key=lambda s: (-len(s), s)):
        copies = min(remaining[i] for i in span)
        for i in span:
            remaining[i] -= copies
        plan.extend([span] * copies)
    require(not any(remaining.values()), 'missing singleton backup')
    return tuple(plan)


def receipt(slots, plan, items, preserve_order=False):
    # Assign concrete input identities after planning. A set of receive
    # indices would silently discard the second payment to an address.
    queues = defaultdict(deque)
    for input_id, slot in enumerate(slots):
        queues[slot].append(input_id)
    input_ids = [queues[slot].popleft() for span in plan for slot in span]
    require(sorted(input_ids) == list(range(len(slots))), 'input lost or duplicated')
    if preserve_order:
        require(input_ids == list(range(len(slots))), 'fixed input order changed')
    return {'opening_item_bytes': len(b''.join(items[span] for span in plan)),
            'opening_spans': plan, 'input_ids': input_ids}


def cut_oracle(slots, items):
    # Independently enumerate every cut between adjacent fixed inputs.
    costs = []
    for mask in range(1 << (len(slots) - 1)):
        ends = [i for i in range(1, len(slots)) if mask & (1 << (i - 1))]
        points = [0, *ends, len(slots)]
        parts = [slots[a:b] for a, b in zip(points, points[1:])]
        if all(part in items for part in parts):
            costs.append(sum(len(items[part]) for part in parts))
    return min(costs)


def multiset_oracle(items):
    # Exact search over every possible next opening. It assumes no ordering
    # or preference for larger subtrees and also considers repeated openings.
    @lru_cache(maxsize=None)
    def optimum(counts):
        if not any(counts):
            return 0
        costs = []
        for span, wire in items.items():
            if all(counts[i] for i in span):
                rest = list(counts)
                for i in span:
                    rest[i] -= 1
                costs.append(len(wire) + optimum(tuple(rest)))
        return min(costs)
    return optimum


def main():
    sets = inventories()
    fixed_cases = 0
    free_cases = 0
    for items in sets.values():
        optimum = multiset_oracle(items)
        for size in range(1, 6):
            for slots in product(range(4), repeat=size):
                plan = fixed_order(slots, items)
                observed = receipt(slots, plan, items, preserve_order=True)
                require(observed['opening_item_bytes'] == cut_oracle(slots, items),
                        'fixed planner disagrees with exhaustive cuts')
                fixed_cases += 1
        for counts in product(range(3), repeat=4):
            if not any(counts):
                continue
            slots = tuple(i for i, n in enumerate(counts) for _ in range(n))
            observed = receipt(slots, wallet_order(slots, items), items)
            require(observed['opening_item_bytes'] == optimum(counts),
                    'wallet planner disagrees with exhaustive multiset search')
            free_cases += 1

    slots = (0, 0, 1, 1)
    comparison = {}
    for name in ('left_parent', 'leaves', 'unrelated_parent'):
        items = sets[name]
        comparison[name] = {
            'receive_index_order': receipt(slots, fixed_order(slots, items), items, True),
            'wallet_selected_order': receipt(slots, wallet_order(slots, items), items),
        }
    matched = comparison['left_parent']
    require(matched['wallet_selected_order']['opening_item_bytes'] <
            matched['receive_index_order']['opening_item_bytes'], 'fixture misses ordering effect')
    for name in ('leaves', 'unrelated_parent'):
        case = comparison[name]
        require(case['wallet_selected_order']['opening_item_bytes'] ==
                case['receive_index_order']['opening_item_bytes'], 'unexpected singleton saving')
    print(json.dumps({'fixed_order_oracle_cases': fixed_cases, 'multiset_oracle_cases': free_cases,
                      'receive_slots_by_input': slots, 'comparison': comparison,
                      'council_validator_exercised': False,
                      'scope': 'pre-signing wallet planner, distinct fixture UTXOs, opening items only'},
                     sort_keys=True))


if __name__ == '__main__':
    main()
