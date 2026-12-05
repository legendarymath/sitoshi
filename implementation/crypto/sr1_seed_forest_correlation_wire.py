"""Measure a seed-tree realization of the mask correlations considered in Turn 1152.

Each leaf expands to L bits. Tree i supplies u_i = XOR(all leaves) and one
sender column per level, the XOR of leaves whose corresponding index bit is 1.
A receiver missing leaf h takes leaves with the opposite index bit to h. Its
column equals the sender column XOR h_j*u_i. One L-bit string per additional
tree changes every column to the same u_0. A final L-bit string masks a fixture
witness. The receiver has only the wire bytes and the public profile.

This is an honest-correlation experiment. The tree digest binds leaf openings.
It does not establish malicious-sender consistency, zero knowledge, HMAC gate
satisfaction, or a Fiat-Shamir security level. The fixture has the bit length
of the Turn 1152 circuit. No wallet seed or secret wallet material is used.
"""
import hashlib
import json
import platform
import statistics
import sys
import time

BITS = 113491
WIDTH = (BITS + 7) // 8
LAST_MASK = (1 << (BITS % 8)) - 1 if BITS % 8 else 255
SELECTOR_BITS = 224
LIMIT = 29999
SEED = 32
PREFIX = b'Sitoshi/SR1/forest-wire/v1\x00'


def digest(tag, data):
    return hashlib.sha256(PREFIX + tag + data).digest()


def expand(tag, data, size):
    return hashlib.shake_256(PREFIX + tag + data).digest(size)


def word(data):
    if len(data) != WIDTH or data[-1] & ~LAST_MASK:
        raise ValueError('noncanonical mask vector')
    return int.from_bytes(data, 'little')


def vector(tag, data):
    raw = bytearray(expand(tag, data, WIDTH))
    raw[-1] &= LAST_MASK
    return word(raw)


def context(depth, tree):
    return bytes([depth]) + tree.to_bytes(2, 'big')


def children(ctx, node, seed):
    pair = expand(b'branch', ctx + node.to_bytes(2, 'big') + seed, 2 * SEED)
    return pair[:SEED], pair[SEED:]


def make_tree(ctx, depth, root):
    base = 1 << depth
    nodes = [b''] * (2 * base)
    nodes[1] = root
    for node in range(1, base):
        nodes[2 * node], nodes[2 * node + 1] = children(ctx, node, nodes[node])
    return nodes


def leaf(ctx, index, seed):
    data = ctx + index.to_bytes(2, 'big') + seed
    return digest(b'leaf', data), vector(b'mask', data)


def selectors(depth, count, commitment, corrections):
    transcript = bytes([depth, count]) + commitment + corrections
    size = (depth * count + 7) // 8
    value = int.from_bytes(expand(b'select', transcript, size), 'little')
    return [(value >> (depth * i)) & ((1 << depth) - 1) for i in range(count)]


def make_packet(depth, count, fixture):
    trees, sums, sender, leaf_lists = [], [], [], []
    base = 1 << depth
    for i in range(count):
        ctx = context(depth, i)
        nodes = make_tree(ctx, depth, digest(b'fixture-root', fixture + ctx))
        total, columns, hashes = 0, [0] * depth, []
        for index, seed in enumerate(nodes[base:]):
            hashed, mask = leaf(ctx, index, seed)
            hashes.append(hashed)
            total ^= mask
            for bit in range(depth):
                if index & (1 << bit):
                    columns[bit] ^= mask
        trees.append(nodes)
        sums.append(total)
        sender.append(columns)
        leaf_lists.append(hashes)
    commitment = digest(b'forest', b''.join(b''.join(row) for row in leaf_lists))
    witness = vector(b'fixture-witness', fixture)
    corrections = b''.join((u ^ sums[0]).to_bytes(WIDTH, 'little') for u in sums[1:])
    corrections += (witness ^ sums[0]).to_bytes(WIDTH, 'little')
    choices = selectors(depth, count, commitment, corrections)
    openings = bytearray()
    for nodes, hashes, choice in zip(trees, leaf_lists, choices):
        node = base + choice
        for _ in range(depth):
            openings.extend(nodes[node ^ 1])
            node //= 2
        openings.extend(hashes[choice])
    return commitment + corrections + openings, sender, witness


def opened_leaves(ctx, depth, hidden, siblings):
    base = 1 << depth
    nodes = [None] * (2 * base)
    node = base + hidden
    for level in range(depth):
        nodes[node ^ 1] = siblings[level * SEED:(level + 1) * SEED]
        node //= 2
    for node in range(1, base):
        if nodes[node] is not None:
            nodes[2 * node], nodes[2 * node + 1] = children(ctx, node, nodes[node])
    return nodes[base:]


def receive(depth, count, packet):
    opening_size = (depth + 1) * SEED
    start = SEED + count * WIDTH
    if len(packet) != start + count * opening_size:
        raise ValueError('wire length')
    commitment, corrections = packet[:SEED], packet[SEED:start]
    fields = [word(corrections[i:i + WIDTH]) for i in range(0, len(corrections), WIDTH)]
    choices = selectors(depth, count, commitment, corrections)
    leaf_hashes, receiver = bytearray(), []
    for i, hidden in enumerate(choices):
        opening = packet[start + i * opening_size:start + (i + 1) * opening_size]
        ctx = context(depth, i)
        leaves = opened_leaves(ctx, depth, hidden, opening[:-SEED])
        columns = [0] * depth
        for index, seed in enumerate(leaves):
            if index == hidden:
                if seed is not None:
                    raise ValueError('hidden seed disclosed')
                leaf_hashes.extend(opening[-SEED:])
                continue
            if seed is None:
                raise ValueError('incomplete opening')
            hashed, mask = leaf(ctx, index, seed)
            leaf_hashes.extend(hashed)
            for bit in range(depth):
                if (index ^ hidden) & (1 << bit):
                    columns[bit] ^= mask
        # Change each selected column first to u_0, then to the fixture witness.
        delta = (fields[i - 1] if i else 0) ^ fields[-1]
        for bit in range(depth):
            if hidden & (1 << bit):
                columns[bit] ^= delta
        receiver.append(columns)
    if digest(b'forest', leaf_hashes) != commitment:
        raise ValueError('forest commitment')
    return choices, receiver


def measure(depth):
    count = SELECTOR_BITS // depth
    assert count * depth == SELECTOR_BITS
    fixture = digest(b'fixture', b'Turn 1152 wire experiment')
    before = time.thread_time_ns()
    packet, sender, witness = make_packet(depth, count, fixture)
    sender_ns = time.thread_time_ns() - before
    samples = []
    for _ in range(3):
        before = time.thread_time_ns()
        choices, receiver = receive(depth, count, packet)
        samples.append(time.thread_time_ns() - before)
        for i, choice in enumerate(choices):
            for bit in range(depth):
                expected = witness if choice & (1 << bit) else 0
                if receiver[i][bit] ^ sender[i][bit] != expected:
                    raise AssertionError('correlation mismatch')
    bad_padding = bytearray(packet)
    bad_padding[SEED + WIDTH - 1] |= 128
    bad_opening = packet[:-1] + bytes([packet[-1] ^ 1])
    for candidate, expected_reason in ((bad_padding, 'noncanonical mask vector'),
                                       (bad_opening, 'forest commitment'),
                                       (packet + b'\x00', 'wire length')):
        try:
            receive(depth, count, candidate)
        except ValueError as exc:
            if str(exc) != expected_reason:
                raise
        else:
            raise AssertionError('control accepted: ' + expected_reason)
    parts = {'forest_digest': SEED, 'tree_alignment': (count - 1) * WIDTH,
             'witness_correction': WIDTH, 'sibling_seeds': depth * count * SEED,
             'hidden_leaf_digests': count * SEED}
    assert sum(parts.values()) == len(packet)
    return {'depth': depth, 'trees': count, 'expanded_sender_leaves': count << depth,
            'wire_bytes': len(packet), 'wire_parts_bytes': parts,
            'fits_29999': len(packet) <= LIMIT, 'checked_columns': count * depth,
            'checked_bits_per_column': BITS, 'sender_thread_ns': sender_ns,
            'receiver_thread_ns': samples, 'receiver_median_thread_ns': statistics.median(samples),
            'packet_sha256': hashlib.sha256(packet).hexdigest(),
            'rejected_controls': ['nonzero_padding', 'hidden_digest_flip', 'trailing_byte']}


def layout_bound():
    # For unequal depths with the same sum, the sibling-seed charge is fixed.
    # The deepest tree has at least ceil(sum(depths)/count) levels.
    feasible = []
    for count in range(1, SELECTOR_BITS + 1):
        size = SEED + count * WIDTH + (SELECTOR_BITS + count) * SEED
        if size <= LIMIT:
            deepest = (SELECTOR_BITS + count - 1) // count
            feasible.append({'trees': count, 'wire_bytes': size,
                             'minimum_deepest_tree_depth': deepest,
                             'minimum_leaves_in_that_tree': 1 << deepest})
    return feasible


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    results = [measure(d) for d in (7, 8)]
    print(json.dumps({'status': 'PASS', 'python': sys.version.split()[0],
                      'machine': platform.machine(), 'profiles': results,
                      'analytical_layouts_fitting_cap_in_this_encoding': layout_bound(),
                      'selector_bits': SELECTOR_BITS, 'complete_proof_bytes': None,
                      'quantum_soundness_bits': None,
                      'scope': 'Fixed public profiles; byte totals exclude HMAC gate checks, blinding, spend binding and transaction framing. Timing uses public deterministic test roots and one host thread.'}, sort_keys=True))
