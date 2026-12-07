"""SIT-BIP-0001 wallet construction note for SIT-BIP-0002.

Apply this procedure before funding a new output whose spending policies have
already been approved by the wallet. Take the exact leaf versions and scripts,
integer spend frequencies, the control-header length of the selected output
format, and a signer-supported maximum path depth. Keep every approved leaf,
including recovery leaves with zero expected traffic. Choose a complete binary
tree minimizing the sum of frequency times serialized control-item bytes,
subject to the depth limit. Persist the resulting descriptor before funding.
Changing the tree can change the funding output. Existing deposits continue to
require the paths for their original commitment.

For header length h and depth d the payload is h + 32*d bytes. Charge its
CompactSize prefix as well. Other witness items have fixed lengths for a given
leaf in this comparison. Each control-item byte contributes one serialized
witness WU. Assess consensus work floors separately. Use a fee or usage model
supplied by the wallet owner when interpreting a weighted result.

The two fixtures isolate a one-byte leaf-version header and a 33-byte header
including an internal key. A header-length experiment neither allocates a
witness version nor establishes the PQ security of an output with a key path.
The executable uses deliberately unspendable test leaves, authenticates their
Merkle paths, and measures control items. It does not fund a test output.
"""

import hashlib
import heapq
import json
from functools import lru_cache


GENERATOR_X = bytes.fromhex('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
LEAF_VERSION = b'\xc0'


def compact_size(n):
    if n < 0:
        raise ValueError('negative length')
    if n < 253:
        return bytes([n])
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([marker]) + n.to_bytes(width, 'little')
    raise ValueError('length exceeds uint64')


def item_cost(header_bytes, depth):
    payload_size = header_bytes + 32 * depth
    return len(compact_size(payload_size)) + payload_size


def optimize(frequencies, header_bytes, cap):
    # Moving a heavier leaf to a cheaper depth never raises cost. Canonical
    # prefix codes realize every sorted feasible length sequence in this order.
    order = sorted(range(len(frequencies)), key=lambda i: (-frequencies[i], i))
    if not order or min(frequencies) < 0 or not 0 <= cap <= 128:
        raise ValueError('invalid wallet tree parameters')

    @lru_cache(None)
    def visit(start, stop, depth):
        count = stop - start
        if count > 1 << (cap - depth):
            return None
        if count == 1:
            leaf = order[start]
            return frequencies[leaf] * item_cost(header_bytes, depth), leaf
        best = None
        for middle in range(start + 1, stop):
            left = visit(start, middle, depth + 1)
            right = visit(middle, stop, depth + 1)
            if left is None or right is None:
                continue
            cost = left[0] + right[0]
            if best is None or cost < best[0]:
                best = cost, (left[1], right[1])
        return best

    result = visit(0, len(order), 0)
    if result is None:
        raise ValueError('the approved leaves do not fit the depth limit')
    return result


def huffman(frequencies):
    queue = [(weight, i, i) for i, weight in enumerate(frequencies)]
    heapq.heapify(queue)
    serial = len(queue)
    while len(queue) > 1:
        a, _, left = heapq.heappop(queue)
        b, _, right = heapq.heappop(queue)
        heapq.heappush(queue, (a + b, serial, (left, right)))
        serial += 1
    return queue[0][2]


def tagged(tag, payload):
    prefix = hashlib.sha256(tag).digest()
    return hashlib.sha256(prefix + prefix + payload).digest()


def branch(left, right):
    return tagged(b'TapBranch', min(left, right) + max(left, right))


def fixture_leaf(i):
    label = hashlib.sha256(b'Sitoshi tree-cost fixture ' + bytes([i])).digest()
    script = b'\x6a\x20' + label
    return tagged(b'TapLeaf', LEAF_VERSION + compact_size(len(script)) + script)


def commit(tree):
    if isinstance(tree, int):
        return fixture_leaf(tree), {tree: ()}
    left, left_paths = commit(tree[0])
    right, right_paths = commit(tree[1])
    if left_paths.keys() & right_paths.keys():
        raise ValueError('duplicate leaf in construction')
    paths = {i: path + (right,) for i, path in left_paths.items()}
    paths.update({i: path + (left,) for i, path in right_paths.items()})
    return branch(left, right), paths


def audit_item(item, header, leaf, expected_root):
    # Independent decoder for the one- and three-byte prefixes in the panel.
    if item[0] < 253:
        size, start = item[0], 1
    elif item[0] == 253:
        size, start = int.from_bytes(item[1:3], 'little'), 3
        assert size >= 253
    else:
        raise ValueError('outside fixture length range')
    payload = item[start:]
    assert size == len(payload) and payload.startswith(header)
    path = payload[len(header):]
    assert len(path) % 32 == 0
    node = fixture_leaf(leaf)
    for offset in range(0, len(path), 32):
        node = branch(node, path[offset:offset + 32])
    assert node == expected_root
    return len(path) // 32


def measure(tree, frequencies, header):
    root, paths = commit(tree)
    assert set(paths) == set(range(len(frequencies)))
    lengths, depths = [], []
    for i in range(len(frequencies)):
        payload = header + b''.join(paths[i])
        item = compact_size(len(payload)) + payload
        depths.append(audit_item(item, header, i, root))
        lengths.append(len(item))
    return {
        'depths_in_fixture_order': depths,
        'control_item_B_in_fixture_order': lengths,
        'maximum_depth': max(depths),
        'weighted_item_B': sum(w * n for w, n in zip(frequencies, lengths)),
        'tree_root_hex': root.hex(),
    }


@lru_cache(None)
def all_shape_depths(count):
    # Independent oracle. Enumerate ordered full tree shapes, retaining even
    # duplicate depth profiles. At each shape assign high counts to short paths.
    if count == 1:
        return (tuple([0]),)
    shapes = []
    for left_count in range(1, count):
        for left in all_shape_depths(left_count):
            for right in all_shape_depths(count - left_count):
                shapes.append(tuple(d + 1 for d in left + right))
    return tuple(shapes)


def exercise(name, frequencies, header):
    count = len(frequencies)
    shapes = all_shape_depths(count)
    ordered = sorted(frequencies, reverse=True)
    minimum_at_depth = {}
    for depths in shapes:
        # Construct actual items to price the oracle independently of item_cost.
        sizes = []
        for depth in sorted(depths):
            payload = header + bytes(32 * depth)
            sizes.append(len(compact_size(len(payload)) + payload))
        total = sum(w * n for w, n in zip(ordered, sizes))
        depth = max(depths)
        minimum_at_depth[depth] = min(total, minimum_at_depth.get(depth, total))

    control = measure(huffman(frequencies), frequencies, header)
    rows = []
    for cap in range((count - 1).bit_length(), count):
        predicted, tree = optimize(frequencies, len(header), cap)
        row = measure(tree, frequencies, header)
        expected = min(cost for d, cost in minimum_at_depth.items() if d <= cap)
        assert predicted == row['weighted_item_B'] == expected
        assert row['maximum_depth'] <= cap
        rows.append(dict(cap=cap, **row))

    # The proposed crossover must hold in the stricter comparison: the byte-
    # optimized tree also has to fit a shorter maximum path than Huffman's.
    shorter = next(row for row in rows if row['cap'] == control['maximum_depth'] - 1)
    assert shorter['weighted_item_B'] < control['weighted_item_B']
    return {
        'fixture': name, 'header_B': len(header), 'spend_counts': frequencies,
        'modeled_spends': sum(frequencies), 'tree_shapes_checked': len(shapes),
        'huffman_control': control, 'optimum_by_depth_cap': rows,
        'weighted_bytes_saved_at_shorter_cap': control['weighted_item_B'] - shorter['weighted_item_B'],
    }


def main():
    assert compact_size(252) == b'\xfc' and compact_size(253) == b'\xfd\xfd\x00'
    # A hard recovery limit must never silently prune a zero-frequency leaf.
    _, tree = optimize([0, 9, 1], 1, 2)
    assert set(commit(tree)[1]) == {0, 1, 2}
    try:
        optimize([0, 9, 1], 1, 1)
    except ValueError:
        pass
    else:
        raise AssertionError('infeasible depth cap accepted')
    weights = [800, 400, 200, 100, 33, 20, 16, 16]
    panels = [exercise('internal-key-header', weights, LEAF_VERSION + GENERATOR_X),
              exercise('leaf-version-header', [1600] + weights, LEAF_VERSION)]
    assert [p['tree_shapes_checked'] for p in panels] == [429, 1430]
    print(json.dumps({'status': 'passed', 'panels': panels,
                      'scope': 'Exact control-item serialization. Synthetic spend counts. No verifier timing, charged-weight result or activation decision.'}, sort_keys=True))


if __name__ == '__main__':
    main()
