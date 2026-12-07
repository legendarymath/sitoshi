"""Lossless relay experiment for pure SLH-DSA-SHA2-128s with empty context.

Both formats take the same authenticated public key and ordered message list as
side information. Each includes a format marker and count. The compact format
sends R and FORS per row. At each hypertree layer it then sends WOTS signatures
in sorted (tree, leaf) order, followed by missing siblings in (tree, height,
parent) order. The receiver expands ordinary FIPS 205 signatures. Stock liboqs
checks every expanded signature. No consensus or cross-key sharing is assumed.
"""
import hashlib
import io
import json
import os
import statistics
import time

import oqs

N = 16
HEIGHT = 9
LAYERS = 7
FORS_TREES = 14
FORS_HEIGHT = 12
FORS_BYTES = FORS_TREES * (1 + FORS_HEIGHT) * N
PREFIX = N + FORS_BYTES
WOTS = 35 * N
LAYER_BYTES = WOTS + HEIGHT * N
SIG_BYTES = PREFIX + LAYERS * LAYER_BYTES
LIMIT = 32


def require(condition, message):
    if not condition:
        raise ValueError(message)


def take(stream, size):
    data = stream.read(size)
    require(len(data) == size, 'truncated record')
    return data


def u32(value):
    return value.to_bytes(4, 'big')


def family():
    for name in oqs.get_enabled_sig_mechanisms():
        canon = ''.join(c for c in name.lower() if c.isalnum())
        if canon in ('slhdsapuresha2128s', 'slhdsasha2128s'):
            return name
    raise RuntimeError('Pure FIPS 205 SLH-DSA-SHA2-128s is required')


def message_indices(pk, message, randomizer):
    inner = hashlib.sha256(randomizer + pk + b'\x00\x00' + message).digest()
    digest = hashlib.sha256(randomizer + pk[:N] + inner + u32(0)).digest()
    digits = int.from_bytes(digest[:21], 'big')
    indices = [(digits >> (FORS_HEIGHT * i)) & 4095 for i in reversed(range(FORS_TREES))]
    tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(digest[28:30], 'big') & 511
    return indices, (tree, leaf)


class PublicHash:
    def __init__(self, pk):
        self.seeded = hashlib.sha256(pk[:N] + bytes(64 - N))

    def node(self, layer, tree, kind, keypair, first, second, payload):
        address = bytes([layer]) + tree.to_bytes(8, 'big') + bytes([kind])
        h = self.seeded.copy()
        h.update(address + u32(keypair) + u32(first) + u32(second) + payload)
        return h.digest()[:N]


def fors_root(h, position, indices, data):
    tree, leaf = position
    roots = bytearray()
    stream = io.BytesIO(data)
    for number, digit in enumerate(indices):
        index = (number << FORS_HEIGHT) + digit
        node = h.node(0, tree, 3, leaf, 0, index, take(stream, N))
        for height in range(1, FORS_HEIGHT + 1):
            sibling = take(stream, N)
            children = sibling + node if index & 1 else node + sibling
            index >>= 1
            node = h.node(0, tree, 3, leaf, height, index, children)
        roots.extend(node)
    return h.node(0, tree, 4, leaf, 0, 0, roots)


def wots_leaf(h, layer, position, message, signature):
    tree, leaf = position
    digits = [int(d, 16) for d in message.hex()]
    checksum = sum(15 - d for d in digits)
    digits.extend(int(d, 16) for d in format(checksum, '03x'))
    ends = bytearray()
    for chain, digit in enumerate(digits):
        value = signature[chain * N:(chain + 1) * N]
        for step in range(digit, 15):
            value = h.node(layer, tree, 0, leaf, chain, step, value)
        ends.extend(value)
    return h.node(layer, tree, 1, leaf, 0, 0, ends)


def remember(table, key, value):
    require(table.setdefault(key, value) == value, 'inconsistent shared node')


def grouped(positions):
    trees = {}
    for tree, leaf in sorted(set(positions)):
        trees.setdefault(tree, []).append(leaf)
    return trees


def advance(positions):
    return [(tree >> HEIGHT, tree & 511) for tree, leaf in positions]


def header(marker, count):
    require(1 <= count <= LIMIT, 'batch size outside experiment')
    return marker + count.to_bytes(2, 'big')


def pack(pk, messages, signatures):
    require(len(pk) == 2 * N and len(messages) == len(signatures), 'batch shape')
    out = bytearray(header(b'SMP1', len(messages)))
    positions = []
    for msg, sig in zip(messages, signatures):
        require(len(sig) == SIG_BYTES, 'signature length')
        out.extend(sig[:PREFIX])
        positions.append(message_indices(pk, msg, sig[:N])[1])
    for layer in range(LAYERS):
        start = PREFIX + layer * LAYER_BYTES
        chains, siblings = {}, {}
        for (tree, leaf), sig in zip(positions, signatures):
            remember(chains, (tree, leaf), sig[start:start + WOTS])
            for level in range(HEIGHT):
                off = start + WOTS + level * N
                remember(siblings, (tree, level, (leaf >> level) ^ 1), sig[off:off + N])
        for position in sorted(chains):
            out.extend(chains[position])
        for tree, leaves in grouped(positions).items():
            active = set(leaves)
            for level in range(HEIGHT):
                parents = sorted({i >> 1 for i in active})
                for parent in parents:
                    for child in (2 * parent, 2 * parent + 1):
                        if child not in active:
                            out.extend(siblings[tree, level, child])
                active = set(parents)
        positions = advance(positions)
    return bytes(out)


def expand(pk, messages, wire):
    require(len(pk) == 2 * N, 'public key length')
    stream = io.BytesIO(wire)
    require(take(stream, 6) == header(b'SMP1', len(messages)), 'header mismatch')
    h = PublicHash(pk)
    rows, positions, roots = [], [], []
    for msg in messages:
        prefix = take(stream, PREFIX)
        digits, pos = message_indices(pk, msg, prefix[:N])
        rows.append(bytearray(prefix))
        positions.append(pos)
        roots.append(fors_root(h, pos, digits, prefix[N:]))
    for layer in range(LAYERS):
        signed_roots = {}
        for pos, root in zip(positions, roots):
            remember(signed_roots, pos, root)
        chains = {pos: take(stream, WOTS) for pos in sorted(signed_roots)}
        path_nodes, tree_roots = {}, {}
        for tree, leaves in grouped(positions).items():
            active = {i: wots_leaf(h, layer, (tree, i), signed_roots[tree, i], chains[tree, i]) for i in leaves}
            for level in range(HEIGHT):
                parents = sorted({i >> 1 for i in active})
                following = {}
                for parent in parents:
                    left, right = 2 * parent, 2 * parent + 1
                    for child in (left, right):
                        if child not in active:
                            active[child] = take(stream, N)
                        path_nodes[tree, level, child] = active[child]
                    following[parent] = h.node(layer, tree, 2, 0, level + 1, parent, active[left] + active[right])
                active = following
            tree_roots[tree] = active[0]
        for row, (tree, leaf) in zip(rows, positions):
            row.extend(chains[tree, leaf])
            for level in range(HEIGHT):
                row.extend(path_nodes[tree, level, (leaf >> level) ^ 1])
        roots = [tree_roots[tree] for tree, leaf in positions]
        positions = advance(positions)
    require(all(root == pk[N:] for root in roots), 'wrong reconstructed public root')
    require(stream.read(1) == b'', 'trailing bytes')
    return [bytes(row) for row in rows]


def check_all(verifier, pk, messages, signatures):
    require(len(messages) == len(signatures), 'message count')
    for msg, sig in zip(messages, signatures):
        require(verifier.verify(msg, sig, pk), 'stock verification failed')


def receiver(verifier, pk, messages, wire, compact):
    if compact:
        signatures = expand(pk, messages, wire)
    else:
        stream = io.BytesIO(wire)
        require(take(stream, 6) == header(b'RAW1', len(messages)), 'raw header')
        signatures = [take(stream, SIG_BYTES) for msg in messages]
        require(stream.read(1) == b'', 'raw trailing bytes')
    check_all(verifier, pk, messages, signatures)
    return signatures


def require_rejection(verifier, pk, messages, wire):
    try:
        receiver(verifier, pk, messages, wire, True)
    except ValueError:
        return
    raise AssertionError('damaged compact reply accepted')


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    name = family()
    panels = []
    with oqs.Signature(name) as signer, oqs.Signature(name) as verifier:
        pk = signer.generate_keypair()
        messages = [hashlib.sha256(b'Sitoshi shared SLH relay fixture v1' + u32(i)).digest() for i in range(LIMIT)]
        signatures = [signer.sign(msg) for msg in messages]
        check_all(verifier, pk, messages, signatures)
        for count in (1, 4, 16, 32):
            msgs, sigs = messages[:count], signatures[:count]
            raw = header(b'RAW1', count) + b''.join(sigs)
            compact = pack(pk, msgs, sigs)
            require(len(compact) == len(raw) if count == 1 else len(compact) < len(raw), 'wire size control')
            samples = {'raw': [], 'compact': []}
            for repeat in range(4):
                for mode in (('raw', 'compact') if repeat % 2 == 0 else ('compact', 'raw')):
                    wire = raw if mode == 'raw' else compact
                    start = time.thread_time_ns()
                    restored = receiver(verifier, pk, msgs, wire, mode == 'compact')
                    elapsed = time.thread_time_ns() - start
                    require(restored == sigs, 'stock signature byte mismatch')
                    samples[mode].append(elapsed)
            panels.append({'messages': count, 'raw_B': len(raw), 'compact_B': len(compact), 'saved_B': len(raw) - len(compact), 'receiver_thread_ns': samples, 'median_paired_extra_receiver_ns': statistics.median(c - r for c, r in zip(samples['compact'], samples['raw']))})
        duplicate = pack(pk, [messages[0]] * 2, [signatures[0]] * 2)
        require(receiver(verifier, pk, [messages[0]] * 2, duplicate, True) == [signatures[0]] * 2, 'same-position control')
        changed = bytearray(compact)
        changed[6 + N] ^= 1
        for bad in (compact[:-1], compact + b'\x00', bytes(changed)):
            require_rejection(verifier, pk, messages, bad)
        require_rejection(verifier, pk, list(reversed(messages)), compact)
        require_rejection(verifier, pk[:N] + bytes(x ^ 1 for x in pk[N:]), messages, compact)
    print(json.dumps({'status': 'verified', 'algorithm': name, 'cpu': cpu, 'panels': panels, 'fixture_public_key_hex': pk.hex(), 'same_position_control': 'passed', 'negative_controls': 5, 'scope': 'Fresh shared key and synthetic ordered payment digests. Reply bytes exclude common key and messages. Python expansion and stock verification on one pinned host thread. No Bitcoin transaction, block CPU or hardware-wallet result.'}))


if __name__ == '__main__':
    main()
