"""Measure incremental SLH-DSA relay savings from computing disclosed parents.

Reference: NIST FIPS 205, Algorithms 19 and 24, and section 11.2.1.
https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf

The receiver already has the ordered public keys and payment digests. All modes
use a one-byte header. Mode 0 carries the canonical signatures. Modes 1 and 2
carry every R and FORS signature literally. They share WOTS signatures and
XMSS authentication nodes only at exact addresses under the same public key.
Mode 2 additionally omits a requested parent if BOTH of its children are also
requested. Computing parents needs no WOTS verification or secret material.
These packets are a relay experiment. Bitcoin transaction weight is unchanged.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import statistics
import time

import oqs


N = 16
LAYERS = 7
HEIGHT = 9
WOTS_BYTES = 35 * N
PREFIX = N + 14 * 13 * N
LAYER_BYTES = WOTS_BYTES + HEIGHT * N
SIG_BYTES = PREFIX + LAYERS * LAYER_BYTES
MAX_BATCH = 64


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def mechanism():
    for name in oqs.get_enabled_sig_mechanisms():
        if ''.join(c for c in name.upper() if c.isalnum()) == 'SLHDSAPURESHA2128S':
            return name
    raise RuntimeError('The liboqs FIPS 205 pure SHA2-128s mechanism is required')


def layer_positions(pk, msg, randomizer):
    # Pure SLH-DSA with empty context. All 30 bytes of H_msg fit in MGF1 block 0.
    inner = hashlib.sha256(randomizer + pk + b'\x00\x00' + msg).digest()
    output = hashlib.sha256(randomizer + pk[:N] + inner + bytes(4)).digest()
    tree = int.from_bytes(output[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(output[28:30], 'big') & 511
    for _ in range(LAYERS):
        yield tree, leaf
        tree, leaf = tree >> HEIGHT, tree & 511


def plan(keys, msgs, prefixes):
    routes = []
    wots_ids = set()
    nodes = set()
    for pk, msg, prefix in zip(keys, msgs, prefixes, strict=True):
        route = []
        for layer, (tree, leaf) in enumerate(layer_positions(pk, msg, prefix[:N])):
            wots_id = (pk, layer, tree, leaf)
            path = tuple((h, pk, layer, tree, (leaf >> h) ^ 1) for h in range(HEIGHT))
            route.append((wots_id, path))
            wots_ids.add(wots_id)
            nodes.update(path)
        routes.append(route)
    # Height first gives a bottom-up order even with several independent keys.
    ordered_nodes = sorted(nodes)
    children = {}
    for node in ordered_nodes:
        h, pk, layer, tree, index = node
        if h:
            left = (h - 1, pk, layer, tree, 2 * index)
            right = (h - 1, pk, layer, tree, 2 * index + 1)
            if left in nodes and right in nodes:
                children[node] = (left, right)
    return routes, sorted(wots_ids), ordered_nodes, children


def parent(node, left, right):
    h, pk, layer, tree, index = node
    # Compressed SHA2 TREE address. Key-pair word is zero for this address type.
    address = bytes([layer]) + tree.to_bytes(8, 'big') + b'\x02' + bytes(4)
    address += h.to_bytes(4, 'big') + index.to_bytes(4, 'big')
    return hashlib.sha256(pk[:N] + bytes(64 - N) + address + left + right).digest()[:N]


def insert_equal(table, key, value):
    return table.setdefault(key, value) == value


def dimensions(keys, msgs):
    require(1 <= len(keys) <= MAX_BATCH and len(keys) == len(msgs), 'batch size')
    require(all(len(k) == 2 * N for k in keys), 'public key size')
    require(all(len(m) == 32 for m in msgs), 'payment digest size')


def encode(keys, msgs, sigs):
    dimensions(keys, msgs)
    require(len(sigs) == len(keys) and all(len(s) == SIG_BYTES for s in sigs), 'signature size')
    raw = b'\x00' + b''.join(sigs)
    prefixes = [s[:PREFIX] for s in sigs]
    routes, ordered_wots, ordered_nodes, children = plan(keys, msgs, prefixes)
    wots, nodes = {}, {}
    for sig, route in zip(sigs, routes, strict=True):
        offset = PREFIX
        for wots_id, path in route:
            if not insert_equal(wots, wots_id, sig[offset:offset + WOTS_BYTES]):
                return raw, raw, raw, 0
            offset += WOTS_BYTES
            for node in path:
                if not insert_equal(nodes, node, sig[offset:offset + N]):
                    return raw, raw, raw, 0
                offset += N
        require(offset == len(sig), 'signature layout')
    common = b''.join(prefixes) + b''.join(wots[key] for key in ordered_wots)
    dictionary = b'\x01' + common + b''.join(nodes[key] for key in ordered_nodes)
    for node, (left, right) in children.items():
        # Preserve exact transport bytes even for an unconventional input.
        if parent(node, nodes[left], nodes[right]) != nodes[node]:
            return raw, dictionary, raw, 0
    derived = b'\x02' + common + b''.join(nodes[key] for key in ordered_nodes if key not in children)
    return raw, dictionary, derived, len(children)


class Reader:
    def __init__(self, packet):
        self.packet = packet
        self.offset = 0

    def take(self, count):
        end = self.offset + count
        require(end <= len(self.packet), 'truncated packet')
        piece = self.packet[self.offset:end]
        self.offset = end
        return piece

    def finish(self):
        require(self.offset == len(self.packet), 'trailing bytes')


def decode(keys, msgs, packet):
    dimensions(keys, msgs)
    count = len(keys)
    require(1 <= len(packet) <= 1 + count * SIG_BYTES, 'packet size')
    reader = Reader(packet)
    mode = reader.take(1)[0]
    require(mode in (0, 1, 2), 'unknown encoding')
    if mode == 0:
        sigs = [reader.take(SIG_BYTES) for _ in keys]
    else:
        prefixes = [reader.take(PREFIX) for _ in keys]
        routes, ordered_wots, ordered_nodes, children = plan(keys, msgs, prefixes)
        wots = {key: reader.take(WOTS_BYTES) for key in ordered_wots}
        nodes = {}
        for node in ordered_nodes:
            if mode == 2 and node in children:
                left, right = children[node]
                nodes[node] = parent(node, nodes[left], nodes[right])
            else:
                nodes[node] = reader.take(N)
        sigs = []
        for prefix, route in zip(prefixes, routes, strict=True):
            parts = [prefix]
            for wots_id, path in route:
                parts.append(wots[wots_id])
                parts.extend(nodes[node] for node in path)
            sigs.append(b''.join(parts))
    reader.finish()
    return sigs


def generate(alg):
    groups = {}
    for label, nkeys in [('shared', 1), ('mixed', 8), ('independent', MAX_BATCH)]:
        rows = [None] * MAX_BATCH
        public_keys = set()
        for k in range(nkeys):
            with oqs.Signature(alg) as signer:
                pk = signer.generate_keypair()
                require(pk not in public_keys, 'fixture key collision')
                public_keys.add(pk)
                for i in range(k, MAX_BATCH, nkeys):
                    msg = hashlib.sha256(b'Sitoshi SLH parent relay fixture v1' + i.to_bytes(4, 'big')).digest()
                    sig = signer.sign(msg)
                    rows[i] = [pk.hex(), msg.hex(), sig.hex()]
        groups[label] = rows
    return {'mechanism': alg, 'groups': groups}


def authenticate(verifier, keys, msgs, sigs):
    return all(verifier.verify(m, s, k) for k, m, s in zip(keys, msgs, sigs, strict=True))


def reject_framing(keys, msgs, packet):
    try:
        decode(keys, msgs, packet)
    except ValueError:
        return
    raise RuntimeError('invalid framing accepted')


def measure(label, rows, verifier):
    keys, msgs, sigs = [list(map(bytes.fromhex, col)) for col in zip(*rows, strict=True)]
    require(len(keys) == MAX_BATCH and len(set(msgs)) == MAX_BATCH, 'distinct payments')
    require(len(set(keys)) == {'shared': 1, 'mixed': 8, 'independent': 64}[label], 'key grouping')
    raw, dictionary, derived, count = encode(keys, msgs, sigs)
    packets = (raw, dictionary, derived)
    require([p[0] for p in packets] == [0, 1, 2], 'unexpected encoder fallback')
    require(len(dictionary) - len(derived) == count * N, 'incremental savings')
    if label == 'independent':
        require(count == 0 and len(raw) == len(derived) == len(dictionary), 'independent-key control')
    if label == 'shared':
        require(count > 0, 'fixture did not exercise parent reconstruction')
        # Two copies require equal bytes at every shared address. A conflicting
        # copy must round-trip literally, irrespective of its validity as a spend.
        changed = bytearray(sigs[0]); changed[PREFIX] ^= 1
        fallback = encode(keys[:1] * 2, msgs[:1] * 2, [sigs[0], bytes(changed)])
        require(all(p[0] == 0 for p in fallback[:3]), 'conflict fallback')
        require(decode(keys[:1] * 2, msgs[:1] * 2, fallback[2]) == [sigs[0], bytes(changed)], 'fallback replay')
    for packet in packets:
        restored = decode(keys, msgs, packet)
        require(restored == sigs and authenticate(verifier, keys, msgs, restored), 'interop')
        reject_framing(keys, msgs, packet[:-1]); reject_framing(keys, msgs, packet + b'\x00')
        # Change a FORS opening. R and the address plan remain intact.
        corrupt = bytearray(packet); corrupt[1 + N] ^= 1
        altered = decode(keys, msgs, bytes(corrupt))
        require(not verifier.verify(msgs[0], altered[0], keys[0]), 'altered FORS opening accepted')
    reject_framing(keys, msgs, b'\xff')
    orders = [(0, 1, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0), (1, 0, 2), (0, 2, 1)]
    timings = [[] for _ in packets]
    for order in orders:
        for i in order:
            start = time.thread_time_ns()
            restored = decode(keys, msgs, packets[i])
            ok = authenticate(verifier, keys, msgs, restored)
            elapsed = time.thread_time_ns() - start
            require(ok, 'timed verification'); timings[i].append(elapsed)
    return {'packet_B_raw_dictionary_derived': [len(p) for p in packets],
            'derived_parents': count, 'incremental_B': len(dictionary) - len(derived),
            'decode_plus_verify_thread_ns_by_mode': timings,
            'median_paired_derived_over_dictionary': statistics.median(a / b for a, b in zip(timings[2], timings[1], strict=True)),
            'packet_sha256': [hashlib.sha256(p).hexdigest() for p in packets]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--generate', type=Path, help='write only public, replayable fixtures')
    mode.add_argument('--replay', type=Path)
    args = parser.parse_args()
    alg = mechanism()
    if args.generate:
        with args.generate.open('x', encoding='utf8') as output:
            json.dump(generate(alg), output, sort_keys=True, separators=(',', ':'))
        return
    cpu = min(os.sched_getaffinity(0)); os.sched_setaffinity(0, {cpu})
    payload = args.replay.read_bytes()
    fixture = json.loads(payload)
    require(fixture['mechanism'] == alg and set(fixture['groups']) == {'shared', 'mixed', 'independent'}, 'fixture schema')
    with oqs.Signature(alg) as verifier:
        results = {k: measure(k, fixture['groups'][k], verifier) for k in ('shared', 'mixed', 'independent')}
    print(json.dumps({'status': 'PASS', 'scope': 'Python relay decoder plus native liboqs verification on one host thread. Keys, digests and order supplied externally. No block-weight or device result.', 'cpu': cpu, 'mechanism': alg, 'fixture_sha256': hashlib.sha256(payload).hexdigest(), 'results': results}, sort_keys=True))


if __name__ == '__main__':
    main()
