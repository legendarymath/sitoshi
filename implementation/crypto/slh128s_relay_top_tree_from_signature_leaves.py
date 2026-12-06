"""Recover the top XMSS authentication paths of pure SLH-DSA-SHA2-128s payments.

The receiver already has the ordered payment digests and public keys. Every packet
has the same two-byte framing and carries every signature prefix verbatim. Only
nodes of the final XMSS authentication path participate in the relay comparison.
"""
import hashlib
import itertools
import json
import os
import platform
import statistics
import time
from collections import defaultdict

import oqs

N = 16
HEIGHT = 9
LAYERS = 7
FORS_TREES = 14
FORS_HEIGHT = 12
WOTS_LEN = 35
SIG_BYTES = 7856
PREFIX_BYTES = SIG_BYTES - HEIGHT * N
COUNT = 64
DICT, CHILDREN, LEAVES = range(3)
MODES = ('address_dictionary', 'disclosed_children', 'signature_leaves')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def word(x):
    return x.to_bytes(4, 'big')


def address_hash(pk):
    # SHA2-128s uses the 22-byte compressed address and a padded public seed.
    seeded = hashlib.sha256(pk[:N] + bytes(64 - N))

    def digest(layer, tree, kind, keypair, height_or_chain, index_or_step, data):
        addr = (bytes([layer]) + tree.to_bytes(8, 'big') + bytes([kind])
                + word(keypair) + word(height_or_chain) + word(index_or_step))
        state = seeded.copy()
        state.update(addr + data)
        return state.digest()[:N]

    return digest


def indices(pk, msg, prefix):
    # Pure FIPS 205 interface, empty context. The 30-byte H_msg result fits
    # in the first MGF1-SHA256 block. R is the first signature field.
    r = prefix[:N]
    inner = hashlib.sha256(r + pk + b'\x00\x00' + msg).digest()
    out = hashlib.sha256(r + pk[:N] + inner + word(0)).digest()
    md = int.from_bytes(out[:21], 'big')
    tree = int.from_bytes(out[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(out[28:30], 'big') & 511
    return md, tree, leaf


def top_position(tree):
    return tree >> 45


def parent(fn, layer, tree, kind, keypair, height, child, node, sibling):
    pair = sibling + node if child & 1 else node + sibling
    return fn(layer, tree, kind, keypair, height + 1, child >> 1, pair)


def signature_leaf(prefix, parsed, fn):
    md, tree, leaf = parsed
    off = N
    roots = bytearray()
    for i in range(FORS_TREES):
        digit = (md >> (FORS_HEIGHT * (FORS_TREES - 1 - i))) & 4095
        child = (i << FORS_HEIGHT) + digit
        node = fn(0, tree, 3, leaf, 0, child, prefix[off:off + N])
        off += N
        for height in range(FORS_HEIGHT):
            node = parent(fn, 0, tree, 3, leaf, height, child, node, prefix[off:off + N])
            child >>= 1
            off += N
        roots.extend(node)
    message = fn(0, tree, 4, leaf, 0, 0, roots)
    for layer in range(LAYERS):
        digits = [d for b in message for d in (b >> 4, b & 15)]
        checksum = sum(15 - d for d in digits)
        digits.extend([(checksum >> 8) & 15, (checksum >> 4) & 15, checksum & 15])
        endpoints = bytearray()
        for chain, start in enumerate(digits):
            node = prefix[off:off + N]
            off += N
            for step in range(start, 15):
                node = fn(layer, tree, 0, leaf, chain, step, node)
            endpoints.extend(node)
        node = fn(layer, tree, 1, leaf, 0, 0, endpoints)
        if layer == LAYERS - 1:
            require(off == PREFIX_BYTES and tree == 0 and leaf == top_position(parsed[1]), 'top position')
            return node
        child = leaf
        for height in range(HEIGHT):
            node = parent(fn, layer, tree, 2, 0, height, child, node, prefix[off:off + N])
            off += N
            child >>= 1
        message = node
        leaf = tree & 511
        tree >>= HEIGHT
    raise AssertionError('missing top layer')


def layout(keys, parsed, mode):
    # Node identifiers at a given height are (full public key, horizontal index).
    wanted = [set() for _ in range(HEIGHT)]
    occupied = {(pk, top_position(p[1])) for pk, p in zip(keys, parsed)}
    for pk, pos in occupied:
        for level in range(HEIGHT):
            wanted[level].add((pk, (pos >> level) ^ 1))
    known = occupied if mode == LEAVES else set()
    wires = []
    for level in range(HEIGHT):
        wires.append(sorted(wanted[level] - known))
        known = known | wanted[level]
        if mode == DICT:
            known = set()
        else:
            known = {(pk, j >> 1) for pk, j in known if j % 2 == 0 and (pk, j + 1) in known}
    return wires, occupied


def encode(keys, msgs, sigs, mode):
    parsed = [indices(k, m, s) for k, m, s in zip(keys, msgs, sigs)]
    wires, _ = layout(keys, parsed, mode)
    values = {}
    for pk, p, sig in zip(keys, parsed, sigs):
        for level in range(HEIGHT):
            address = (level, pk, (top_position(p[1]) >> level) ^ 1)
            start = PREFIX_BYTES + level * N
            node = sig[start:start + N]
            require(values.setdefault(address, node) == node, 'inconsistent source path')
    body = b''.join(s[:PREFIX_BYTES] for s in sigs)
    proof = b''.join(values[level, pk, j] for level, row in enumerate(wires) for pk, j in row)
    return bytes([mode, len(sigs)]) + body + proof


def decode(keys, msgs, packet):
    require(len(packet) >= 2 and len(keys) == len(msgs) == packet[1] == COUNT, 'framing')
    mode = packet[0]
    require(mode in (DICT, CHILDREN, LEAVES), 'mode')
    pos = 2 + COUNT * PREFIX_BYTES
    require(len(packet) >= pos, 'short prefix area')
    prefixes = [packet[i:i + PREFIX_BYTES] for i in range(2, pos, PREFIX_BYTES)]
    parsed = [indices(k, m, s) for k, m, s in zip(keys, msgs, prefixes)]
    wires, _ = layout(keys, parsed, mode)
    require(len(packet) == pos + N * sum(map(len, wires)), 'incorrect proof length')
    hashes = {pk: address_hash(pk) for pk in set(keys)}
    nodes = {}
    if mode == LEAVES:
        for pk, p, prefix in zip(keys, parsed, prefixes):
            address = (pk, top_position(p[1]))
            leaf = signature_leaf(prefix, p, hashes[pk])
            require(nodes.setdefault(address, leaf) == leaf, 'inconsistent computed leaf')
    levels = []
    for height, row in enumerate(wires):
        for address in row:
            nodes[address] = packet[pos:pos + N]
            pos += N
        levels.append(nodes)
        parents = {}
        if mode != DICT:
            for (pk, j), left in nodes.items():
                if j % 2 == 0 and (pk, j + 1) in nodes:
                    parents[pk, j >> 1] = hashes[pk](6, 0, 2, 0, height + 1, j >> 1, left + nodes[pk, j + 1])
        nodes = parents
    if mode == LEAVES:
        for pk in set(keys):
            require(nodes.get((pk, 0)) == pk[N:], 'top root mismatch')
    return [prefix + b''.join(levels[h][pk, (top_position(p[1]) >> h) ^ 1] for h in range(HEIGHT))
            for pk, p, prefix in zip(keys, parsed, prefixes)]


def measure(alg, nkeys, verifier):
    keys, msgs, sigs = [], [], []
    for k in range(nkeys):
        with oqs.Signature(alg) as signer:
            pk = bytes(signer.generate_keypair())
            require(len(pk) == 32 and pk not in keys, 'public key')
            for i in range(k, COUNT, nkeys):
                msg = hashlib.sha256(b'Sitoshi/SLH/top-frontier/payment' + word(nkeys) + word(i)).digest()
                sig = bytes(signer.sign(msg))
                require(len(sig) == SIG_BYTES and verifier.verify(msg, sig, pk), 'source signature')
                keys.append(pk)
                msgs.append(msg)
                sigs.append(sig)
    parsed = [indices(k, m, s) for k, m, s in zip(keys, msgs, sigs)]
    _, occupied = layout(keys, parsed, LEAVES)
    packets = [encode(keys, msgs, sigs, mode) for mode in range(3)]
    sizes = list(map(len, packets))
    # The compressed trie for u occupied leaves in k trees has u-k binary
    # forks. Both children of each fork appear in the address dictionary and
    # both can be computed in the signature-leaf mode. Unary siblings stay.
    require(sizes[DICT] - sizes[LEAVES] == 2 * N * (len(occupied) - nkeys), 'fork identity')
    require(sizes[LEAVES] <= sizes[CHILDREN] <= sizes[DICT], 'size ordering')
    for bad in (packets[LEAVES][:-1], packets[LEAVES] + b'\x00', bytes([3]) + packets[LEAVES][1:]):
        try:
            decode(keys, msgs, bad)
        except ValueError:
            continue
        raise AssertionError('bad framing accepted')
    # Invert a FORS secret element without changing R or the packet layout.
    bad = bytearray(packets[LEAVES])
    bad[2 + N] ^= 1
    try:
        decode(keys, msgs, bytes(bad))
    except ValueError as exc:
        require(str(exc) in ('inconsistent computed leaf', 'top root mismatch'), 'wrong rejection')
    else:
        raise AssertionError('corrupted prefix accepted')
    samples = defaultdict(list)
    for order in itertools.permutations(range(3)):
        for mode in order:
            before = time.thread_time_ns()
            recovered = decode(keys, msgs, packets[mode])
            valid = all(verifier.verify(m, s, k) for k, m, s in zip(keys, msgs, recovered))
            elapsed = time.thread_time_ns() - before
            require(valid and recovered == sigs, 'wire identity or native verification')
            samples[mode].append(elapsed)
    return {'keys': nkeys, 'distinct_key_leaf_pairs': len(occupied),
            'raw_with_same_framing_B': 2 + sum(map(len, sigs)),
            'packet_B': dict(zip(MODES, sizes)), 'saving_over_disclosed_children_B': sizes[CHILDREN] - sizes[LEAVES],
            'saving_over_dictionary_B': sizes[DICT] - sizes[LEAVES],
            'decode_and_native_verify_thread_ns': {MODES[m]: samples[m] for m in range(3)},
            'median_paired_leaf_over_children': statistics.median(a / b for a, b in zip(samples[LEAVES], samples[CHILDREN]))}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    names = oqs.get_enabled_sig_mechanisms()
    accepted = {'SLHDSAPURESHA2128S', 'SLHDSASHA2128S'}
    alg = next((x for x in names if ''.join(c for c in x.upper() if c.isalnum()) in accepted), None)
    require(alg is not None, 'pure FIPS 205 SHA2-128s unavailable')
    with oqs.Signature(alg) as verifier:
        panels = [measure(alg, n, verifier) for n in (1, 8, 64)]
    require(panels[-1]['saving_over_dictionary_B'] == 0, 'independent-key control')
    print(json.dumps({'status': 'PASS', 'algorithm': alg, 'cpu': cpu, 'machine': platform.machine(),
                      'python': platform.python_version(), 'liboqs': oqs.oqs_version(), 'panels': panels,
                      'scope': 'Top authentication paths only. Fresh keys and signatures on each run. Public keys, payment digests and order are external to every packet. Python reconstruction plus native liboqs verification on a pinned host thread. Canonical signature bytes are restored. No block-weight or device timing result.'}, sort_keys=True))


if __name__ == '__main__':
    main()
