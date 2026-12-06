"""Count the 64-payment leaf placements that fit a 50,000-byte witness budget.

Each root commits to a complete 1,024-leaf binary tree. For a panel with r
roots, exactly 64/r payments spend from each root. Within a root the selected
subset is uniform without replacement. Selections at different roots are
independent. Transaction order can be arbitrary. The verifier is assumed to
obtain the authenticated root for each input from its prevout.

The archived packet comparison uses Turn 2203's 736 bytes per opening and
six bytes of framing. It gives the decoder the positions and root assignments.
The second comparison carries the positions explicitly, splits the openings
and proof into witness elements, and counts the SegWit marker and flag.
The Merkle fixtures use opaque opening bytes. They check authentication paths,
input association and serialization. They do not evaluate a Winternitz chain,
execute Script, establish ownership, or measure signature verification time.
"""

from collections import Counter, defaultdict
from hashlib import sha256, shake_256
from itertools import combinations
from math import comb
from random import Random
import json


DEPTH = 10
LEAVES = 1 << DEPTH
INPUTS = 64
OPENING = 23 * 32
LIMIT = 50_000
ROOT_COUNTS = (1, 2, 4, 8, 16, 32, 64)


def polynomial_rows(depth, limit):
    # Coefficient j counts subsets that need j sibling hashes. Packing the
    # coefficients into disjoint integer fields gives exact convolution. Even
    # a forest of limit independent draws has at most (2**depth)**limit ways.
    width = depth * limit + 2
    rows = [1, 1]
    for height in range(1, depth + 1):
        child = len(rows) - 1
        parent = [1]
        for k in range(1, min(limit, 1 << height) + 1):
            # One occupied child requires its empty sibling's hash. When both
            # children are occupied their paths join without another hash.
            value = (2 * rows[k]) << width if k <= child else 0
            for left in range(max(1, k - child), k // 2 + 1):
                right = k - left
                product = rows[left] * rows[right]
                value += product if left == right else 2 * product
            parent.append(value)
        rows = parent
    return rows, width


def unpack(value, width):
    mask = (1 << width) - 1
    result = {}
    index = 0
    while value:
        count = value & mask
        if count:
            result[index] = count
        value >>= width
        index += 1
    return result


def sibling_count(positions, depth):
    active = set(positions)
    count = 0
    for _ in range(depth):
        count += sum((index ^ 1) not in active for index in active)
        active = {index >> 1 for index in active}
    return count


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    return b'\xfe' + n.to_bytes(4, 'little')


def field(data):
    return compact(len(data)) + data


def packed_positions(entries):
    acc = 0
    for _, index in entries:
        acc = (acc << DEPTH) | index
    return acc.to_bytes(INPUTS * DEPTH // 8, 'big')


def witness_cost(nodes):
    # Each input carries a 512-byte and a 224-byte opening fragment. Input
    # zero also carries the position vector and all sibling-hash chunks.
    full, remainder = divmod(nodes, 16)
    chunks = full + int(remainder != 0)
    first_count = len(compact(3 + chunks))
    positions = INPUTS * DEPTH // 8
    cost = 2 + first_count + INPUTS - 1 + len(compact(positions)) + positions
    cost += INPUTS * (len(compact(512)) + len(compact(OPENING - 512)) + OPENING)
    cost += full * (len(compact(512)) + 512)
    if remainder:
        cost += len(compact(32 * remainder)) + 32 * remainder
    return cost


def archived_cost(nodes):
    return INPUTS * OPENING + 6 + 32 * nodes


def h(data):
    return sha256(data).digest()


def opening(root, index):
    return shake_256(b'Sitoshi/forest/fixture' + bytes([root]) + index.to_bytes(2, 'big')).digest(OPENING)


def leaf(root, index, data):
    return h(b'\x00' + bytes([root]) + index.to_bytes(2, 'big') + data)


def branch(left, right):
    return h(b'\x01' + left + right)


def build_tree(root):
    levels = [[leaf(root, i, opening(root, i)) for i in range(LEAVES)]]
    while len(levels[-1]) > 1:
        level = levels[-1]
        levels.append([branch(level[i], level[i + 1]) for i in range(0, len(level), 2)])
    return levels


def write_proof(tree, positions):
    # Preorder traversal emits one digest upon reaching an unoccupied subtree.
    def visit(height, index, subset):
        if not subset:
            yield tree[height][index]
        elif height:
            cut = ((index << 1) + 1) << (height - 1)
            yield from visit(height - 1, index << 1, [p for p in subset if p < cut])
            yield from visit(height - 1, (index << 1) + 1, [p for p in subset if p >= cut])
    return list(visit(DEPTH, 0, positions))


def verify_forest(root_order, roots, stacks):
    if len(stacks) != INPUTS or len(root_order) != INPUTS or len(stacks[0]) < 3:
        return False
    first = stacks[0]
    if len(first[2]) != INPUTS * DEPTH // 8 or any(len(s) != 2 for s in stacks[1:]):
        return False
    position_word = int.from_bytes(first[2], 'big')
    groups = defaultdict(dict)
    for i, (root, stack) in enumerate(zip(root_order, stacks)):
        if len(stack[0]) != 512 or len(stack[1]) != OPENING - 512:
            return False
        pos = (position_word >> (DEPTH * (INPUTS - 1 - i))) & (LEAVES - 1)
        if pos in groups[root]:
            return False
        groups[root][pos] = leaf(root, pos, stack[0] + stack[1])
    if set(groups) != set(roots):
        return False
    chunks = first[3:]
    if any(len(c) != 512 for c in chunks[:-1]):
        return False
    if chunks and (not 0 < len(chunks[-1]) <= 512 or len(chunks[-1]) % 32):
        return False
    stream = b''.join(chunks)
    cursor = 0
    for root in sorted(groups):
        # Independently discover the missing subtrees bottom-up. Their left
        # boundaries order them exactly as the writer's depth-first traversal.
        known = {(0, pos): digest for pos, digest in groups[root].items()}
        active = set(groups[root])
        missing = []
        for level in range(DEPTH):
            for pos in active:
                if (pos ^ 1) not in active:
                    missing.append((level, pos ^ 1))
            active = {pos >> 1 for pos in active}
        for key in sorted(missing, key=lambda pair: pair[1] << pair[0]):
            if cursor + 32 > len(stream):
                return False
            known[key] = stream[cursor:cursor + 32]
            cursor += 32
        active = set(groups[root])
        for level in range(DEPTH):
            active = {pos >> 1 for pos in active}
            for parent in active:
                known[level + 1, parent] = branch(known[level, 2 * parent], known[level, 2 * parent + 1])
        if known[DEPTH, 0] != roots[root]:
            return False
    return cursor == len(stream)


def fixture(trees, count, layout):
    take = INPUTS // count
    rng = Random(63481 + count)
    entries = []
    proof = []
    nodes = 0
    for root in range(count):
        if layout == 'aligned':
            positions = list(range(take))
        elif layout == 'spread':
            positions = list(range(0, LEAVES, LEAVES // take))
        else:
            positions = rng.sample(range(LEAVES), take)
        nodes += sibling_count(positions, DEPTH)
        proof.extend(write_proof(trees[root], positions))
        entries.extend((root, i) for i in positions)
    assert len(proof) == nodes
    rng.shuffle(entries)
    roots = {r: trees[r][-1][0] for r in range(count)}
    root_order = [r for r, _ in entries]
    stacks = []
    for r, i in entries:
        data = opening(r, i)
        stacks.append([data[:512], data[512:]])
    stacks[0].append(packed_positions(entries))
    stream = b''.join(proof)
    stacks[0].extend(stream[i:i + 512] for i in range(0, len(stream), 512))
    assert max(len(item) for stack in stacks for item in stack) <= 520
    assert verify_forest(root_order, roots, stacks)
    damaged = [stack.copy() for stack in stacks]
    damaged[0][0], damaged[1][0] = damaged[1][0], damaged[0][0]
    assert not verify_forest(root_order, roots, damaged)
    assert not verify_forest(root_order, roots, [stacks[0][:-1], *stacks[1:]])
    witness = b''.join(compact(len(s)) + b''.join(field(item) for item in s) for s in stacks)
    vin = b''.join(h(b'prev' + bytes([r]) + i.to_bytes(2, 'big')) + bytes(4) + b'\x00' + b'\xff' * 4 for r, i in entries)
    output_script = b'\x51\x20' + h(b'fixture destination')
    body = compact(INPUTS) + vin + compact(1) + (1000).to_bytes(8, 'little') + field(output_script)
    version = (2).to_bytes(4, 'little')
    lock = bytes(4)
    base = version + body + lock
    full = version + b'\x00\x01' + body + witness + lock
    witness_delta = len(full) - len(base)
    assert witness_delta == witness_cost(nodes)
    return {'siblings': nodes, 'archived_model_B': archived_cost(nodes), 'witness_with_marker_flag_B': witness_delta, 'stripped_tx_B': len(base), 'whole_tx_WU': 4 * len(base) + witness_delta, 'fixture_wtxid': h(h(full))[::-1].hex()}


def fit(dist, cost):
    total = sum(dist.values())
    passing = sum(count for nodes, count in dist.items() if cost(nodes) < LIMIT)
    return {'passing_layouts': str(passing), 'total_layouts': str(total), 'fraction_decimal': format(passing / total, '.12g'), 'min_B': cost(min(dist)), 'max_B': cost(max(dist))}


def main():
    small, small_width = polynomial_rows(3, 4)
    for k in range(1, 5):
        brute = Counter(sibling_count(p, 3) for p in combinations(range(8), k))
        assert unpack(small[k], small_width) == dict(brute)
    rows, width = polynomial_rows(DEPTH, INPUTS)
    trees = [build_tree(r) for r in range(max(ROOT_COUNTS))]
    results = []
    for roots in ROOT_COUNTS:
        take = INPUTS // roots
        dist = unpack(rows[take] ** roots, width)
        assert sum(dist.values()) == comb(LEAVES, take) ** roots
        fixtures = {layout: fixture(trees, roots, layout) for layout in ('aligned', 'spread', 'sample')}
        assert fixtures['aligned']['siblings'] == min(dist)
        assert fixtures['spread']['siblings'] == max(dist)
        assert fixtures['sample']['siblings'] in dist
        results.append({'roots': roots, 'payments_per_root': take, 'archived_framing_model': fit(dist, archived_cost), 'explicit_positions_chunked_witness': fit(dist, witness_cost), 'fixtures': fixtures})
    assert results[0]['fixtures']['aligned']['archived_model_B'] == 47238
    assert len(unpack(rows[1] ** INPUTS, width)) == 1
    print(json.dumps({'status': 'PASS', 'budget_test': 'strictly below 50000 bytes', 'opening_B': OPENING, 'panels': results, 'scope': 'Exact counts for the stated uniform-subset model. Fixture wire includes transaction-order position metadata. Root associations are supplied by prevouts. Actual wallet selection frequencies, on-chain authorization, verifier CPU and one-time-key recovery are outside this measurement.'}, sort_keys=True))


if __name__ == '__main__':
    main()
