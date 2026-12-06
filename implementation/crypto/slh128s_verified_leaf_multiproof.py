"""SLH-DSA-SHA2-128s transport experiment. Ordered public keys and exact messages are external.

Wire: one mode byte, all R||FORS prefixes in payment order, then seven layers.
Within a layer visit (public key, tree) in lexicographic order and leaves in
ascending order. Send bottom WOTS signatures in payment order within a leaf,
one WOTS per occupied leaf at higher layers, then 16-byte Merkle nodes sorted
by (height, index). Mode 1 sends every distinct authentication node. Mode 2
sends only siblings outside the subtrees being reconstructed. Node coordinates
and record counts are derived. No persistent cache or changed signing operation.
"""
import concurrent.futures
import hashlib
import json
import multiprocessing
import os
import platform
import struct
import time
from collections import defaultdict

N = 16
A = 12
K = 14
H = 9
D = 7
WOTS = 35 * N
PREFIX = N + K * (A + 1) * N
LAYER = WOTS + H * N
SIG = PREFIX + D * LAYER
PANELS = (16, 64, 256, 1024)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def mechanism(oqs):
    names = oqs.get_enabled_sig_mechanisms()
    for name in names:
        normal = ''.join(c for c in name.lower() if c.isalnum())
        if normal in ('slhdsapuresha2128s', 'slhdsasha2128s', 'slhdsasha2128spure'):
            return name
    raise RuntimeError('pure FIPS 205 SHA2-128s unavailable: ' + repr([x for x in names if '128s' in x.lower()]))


def message_digest(pk, msg, r):
    seed = pk[:N]
    inner = hashlib.sha256(r + pk + b'\x00\x00' + msg).digest()
    # The entire 30-byte H_msg expansion fits in MGF1 counter zero.
    out = hashlib.sha256(r + seed + inner + bytes(4)).digest()
    tree = int.from_bytes(out[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(out[28:30], 'big') & 511
    return int.from_bytes(out[:21], 'big'), tree, leaf


def address(layer, tree, kind, keypair, word1, word2):
    return struct.pack('>BQBIII', layer, tree, kind, keypair, word1, word2)


def thash(base, addr, value):
    ctx = base.copy()
    ctx.update(addr + value)
    return ctx.digest()[:N]


def fors_root(base, md, tree, keypair, prefix):
    roots = bytearray()
    offset = N
    for k in range(K):
        leaf = (md >> (A * (K - 1 - k))) & ((1 << A) - 1)
        pos = (k << A) + leaf
        node = thash(base, address(0, tree, 3, keypair, 0, pos), prefix[offset:offset + N])
        offset += N
        for level in range(1, A + 1):
            sibling = prefix[offset:offset + N]
            offset += N
            pair = sibling + node if pos & 1 else node + sibling
            pos >>= 1
            node = thash(base, address(0, tree, 3, keypair, level, pos), pair)
        roots.extend(node)
    return thash(base, address(0, tree, 4, keypair, 0, 0), roots)


def wots_leaf(base, layer, tree, leaf, message, signature):
    digits = [v for b in message for v in (b >> 4, b & 15)]
    checksum = sum(15 - v for v in digits)
    digits.extend((checksum >> 8, (checksum >> 4) & 15, checksum & 15))
    ends = bytearray()
    for chain, start in enumerate(digits):
        value = signature[chain * N:(chain + 1) * N]
        for step in range(start, 15):
            value = thash(base, address(layer, tree, 0, leaf, chain, step), value)
        ends.extend(value)
    return thash(base, address(layer, tree, 1, leaf, 0, 0), ends)


def groups(meta, positions):
    trees = defaultdict(lambda: defaultdict(list))
    for i, ((pk, _), (tree, leaf)) in enumerate(zip(meta, positions)):
        trees[pk, tree][leaf].append(i)
    return sorted(trees.items())


def next_positions(positions):
    return [(tree >> H, tree & 511) for tree, _ in positions]


def coordinates(leaves, mode):
    live = set(leaves)
    result = []
    for height in range(H):
        siblings = {index ^ 1 for index in live}
        needed = siblings if mode == 1 else siblings - live
        result.extend((height, index) for index in sorted(needed))
        live = {index >> 1 for index in live}
    return result


def put(table, key, value):
    previous = table.setdefault(key, value)
    require(previous == value, 'inconsistent bytes at a shared tree coordinate')


def encode(meta, signatures, mode):
    require(mode in (1, 2) and len(meta) == len(signatures), 'encoder inputs')
    require(all(len(sig) == SIG for sig in signatures), 'signature length')
    wire = bytearray([mode])
    positions = []
    for (pk, msg), sig in zip(meta, signatures):
        wire.extend(sig[:PREFIX])
        positions.append(message_digest(pk, msg, sig[:N])[1:])
    node_count = 0
    wots_count = 0
    for layer in range(D):
        start = PREFIX + layer * LAYER
        for _, leaves in groups(meta, positions):
            paths = {}
            for leaf, members in sorted(leaves.items()):
                first = signatures[members[0]][start:start + WOTS]
                for i in members:
                    sig = signatures[i]
                    wots = sig[start:start + WOTS]
                    if layer == 0 or i == members[0]:
                        wire.extend(wots)
                        wots_count += 1
                    else:
                        require(wots == first, 'upper WOTS records disagree')
                    for height in range(H):
                        offset = start + WOTS + height * N
                        put(paths, (height, (leaf >> height) ^ 1), sig[offset:offset + N])
            for coordinate in coordinates(leaves, mode):
                wire.extend(paths[coordinate])
                node_count += 1
        positions = next_positions(positions)
    return bytes(wire), (wots_count, node_count)


class Reader:
    def __init__(self, wire):
        self.wire = wire
        self.pos = 0

    def take(self, size):
        end = self.pos + size
        require(end <= len(self.wire), 'truncated section')
        data = self.wire[self.pos:end]
        self.pos = end
        return data


def decode(meta, wire):
    require(1 <= len(meta) <= max(PANELS) and all(len(pk) == 2 * N for pk, _ in meta), 'manifest')
    require(len(wire) <= 1 + SIG * len(meta), 'oversized section')
    reader = Reader(wire)
    mode = reader.take(1)[0]
    require(mode in (1, 2), 'unknown mode')
    bases = {pk: hashlib.sha256(pk[:N] + bytes(64 - N)) for pk in {pk for pk, _ in meta}}
    restored = []
    values = []
    positions = []
    for pk, msg in meta:
        prefix = reader.take(PREFIX)
        md, tree, leaf = message_digest(pk, msg, prefix[:N])
        positions.append((tree, leaf))
        restored.append(bytearray(prefix))
        values.append(fors_root(bases[pk], md, tree, leaf, prefix))
    for layer in range(D):
        for (pk, tree), leaves in groups(meta, positions):
            base = bases[pk]
            nodes = {}
            for leaf, members in sorted(leaves.items()):
                for i in members:
                    if layer == 0 or i == members[0]:
                        signature = reader.take(WOTS)
                        put(nodes, (0, leaf), wots_leaf(base, layer, tree, leaf, values[i], signature))
                    else:
                        require(values[i] == values[members[0]], 'upper WOTS signs different child roots')
                    restored[i].extend(signature)
            for coordinate in coordinates(leaves, mode):
                put(nodes, coordinate, reader.take(N))
            live = set(leaves)
            for height in range(H):
                live = {index >> 1 for index in live}
                for parent in live:
                    pair = nodes[height, parent * 2] + nodes[height, parent * 2 + 1]
                    digest = thash(base, address(layer, tree, 2, 0, height + 1, parent), pair)
                    put(nodes, (height + 1, parent), digest)
            root = nodes[H, 0]
            for leaf, members in leaves.items():
                path = b''.join(nodes[level, (leaf >> level) ^ 1] for level in range(H))
                for i in members:
                    restored[i].extend(path)
                    values[i] = root
        positions = next_positions(positions)
    require(reader.pos == len(wire), 'trailing data')
    require(all(value == pk[N:] for value, (pk, _) in zip(values, meta)), 'public root mismatch')
    return [bytes(sig) for sig in restored]


def sign_batch(job):
    import oqs
    method, shared, start, stop = job
    rows = []
    for i in range(start, stop):
        msg = hashlib.sha256(b'Sitoshi/verified-leaf/v1' + i.to_bytes(4, 'big')).digest()
        if shared is None:
            with oqs.Signature(method) as signer:
                pk = signer.generate_keypair()
                sig = signer.sign(msg)
        else:
            pk, secret = shared
            with oqs.Signature(method, secret_key=secret) as signer:
                sig = signer.sign(msg)
        rows.append((pk, msg, sig))
    return rows


def timed(function, *args):
    start = time.thread_time_ns()
    result = function(*args)
    return result, (time.thread_time_ns() - start) / 1e6


def stock_check(verifier, meta, signatures):
    return all(verifier.verify(msg, sig, pk) for (pk, msg), sig in zip(meta, signatures))


def rejection_controls(meta, wire):
    def changed(index):
        mutated = bytearray(wire)
        mutated[index] ^= 1
        return bytes(mutated)
    wrong_message = [(meta[0][0], meta[0][1] + b'!')] + meta[1:]
    cases = [(meta, wire[:-1]), (meta, wire + b'x'), (meta, changed(1)),
             (meta, changed(1 + len(meta) * PREFIX)), (meta, changed(-1)), (wrong_message, wire)]
    for manifest, bad in cases:
        try:
            decode(manifest, bad)
        except ValueError:
            continue
        raise AssertionError('negative control accepted')
    return len(cases)


def replay(layout, rows, verifier):
    for n in PANELS:
        panel = rows[:n]
        meta = [(pk, msg) for pk, msg, _ in panel]
        originals = [sig for _, _, sig in panel]
        require(len({pk for pk, _ in meta}) == (1 if layout == 'shared' else n), 'ownership control')
        dictionary, (wd, nd) = encode(meta, originals, 1)
        frontier, (wf, nf) = encode(meta, originals, 2)
        require(wd == wf and len(dictionary) - len(frontier) == N * (nd - nf), 'apples-to-apples wire accounting')
        require(decode(meta, dictionary) == originals, 'dictionary round trip')
        recovered, decode_ms = timed(decode, meta, frontier)
        require(recovered == originals, 'frontier round trip')
        accepted, stock_ms = timed(stock_check, verifier, meta, recovered)
        require(accepted, 'stock verification failed')
        if layout == 'independent':
            require(len(frontier) == len(dictionary) == 1 + n * SIG, 'independent owners shared tree material')
        controls = rejection_controls(meta, frontier) if n == PANELS[0] else 0
        print(json.dumps(dict(layout=layout, payments=n, raw_section_B=1 + n * SIG,
              dictionary_B=len(dictionary), frontier_B=len(frontier), WOTS_records=wf,
              dictionary_nodes=nd, frontier_nodes=nf, verified_leaf_saving_B=len(dictionary)-len(frontier),
              python_unpack_and_root_check_cpu_ms=decode_ms, stock_verify_recovered_cpu_ms=stock_ms,
              stock_accepts=n, byte_exact=n, negative_controls=controls)), flush=True)


def main():
    import oqs
    method = mechanism(oqs)
    with oqs.Signature(method) as signer:
        pk = signer.generate_keypair()
        shared = (pk, signer.export_secret_key())
    with oqs.Signature(method) as verifier:
        smoke = sign_batch((method, shared, 0, 1))
        manifest = [(smoke[0][0], smoke[0][1])]
        original = [smoke[0][2]]
        require(stock_check(verifier, manifest, original), 'single-payment stock control')
        require(decode(manifest, encode(manifest, original, 2)[0]) == original, 'FIPS 205 interoperability')
        cores = sorted(os.sched_getaffinity(0))
        print(json.dumps(dict(method=method, architecture=platform.machine(), timed_cpu=cores[0],
              timing='one warm observation per panel per implementation; externally supplied manifest excluded')), flush=True)
        for layout, wallet in [('shared', shared), ('independent', None)]:
            jobs = [(method, wallet, i, min(i + 8, max(PANELS))) for i in range(0, max(PANELS), 8)]
            with concurrent.futures.ProcessPoolExecutor(max_workers=min(32, len(cores)), mp_context=multiprocessing.get_context('spawn')) as pool:
                rows = [row for batch in pool.map(sign_batch, jobs) for row in batch]
            os.sched_setaffinity(0, {cores[0]})
            try:
                replay(layout, rows, verifier)
            finally:
                os.sched_setaffinity(0, cores)
    print('PASS: both codecs round-tripped every original signature and stock liboqs verified each recovered frontier signature', flush=True)


if __name__ == '__main__':
    main()
