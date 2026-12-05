"""Measure Merkle-parent omission in already signed FIPS 205 SHA2-128s batches.

Both encodings receive ordered (public key, message) pairs from the caller.
Both carry R, FORS, every bottom WOTS signature, and the first upper WOTS
signature for each (public key, layer, tree, leaf). The encoder checks equality
before sharing an upper WOTS signature. Both carry each required authentication
node once by coordinate. Mode 1 additionally omits nodes derivable from pairs
of children. No proof system, changes to signing, or Bitcoin framing are used.
All fixtures use fresh test keys and the pure empty-context signing interface.
"""
import hashlib
import json
import os
import platform
import statistics
import struct
import time
from concurrent.futures import ProcessPoolExecutor

import oqs

ALG = 'SLH_DSA_PURE_SHA2_128S'
N = 16
HEIGHT = 9
LAYERS = 7
FORS = 14 * 13 * N
WOTS = 35 * N
SIG = N + FORS + LAYERS * (WOTS + HEIGHT * N)
LIMIT = 1024
HEADER = struct.Struct('>4sBH')
MAGIC = b'SHAU'


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def coordinates(pk, message, randomizer):
    # H_msg, SHA2-128s. Only the first MGF1 block is needed for 30 bytes.
    check(len(pk) == 2 * N and len(randomizer) == N, 'bad public input')
    inner = sha(randomizer + pk + b'\x00\x00' + message)
    digest = sha(randomizer + pk[:N] + inner + bytes(4))
    tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(digest[28:30], 'big') & 511
    for layer in range(LAYERS):
        yield (pk, layer, tree, leaf)
        leaf, tree = tree & 511, tree >> HEIGHT


def path(site):
    pk, layer, tree, leaf = site
    return [(pk, layer, tree, h, (leaf >> h) ^ 1) for h in range(HEIGHT)]


def children(parent):
    pk, layer, tree, h, i = parent
    return ((pk, layer, tree, h - 1, 2 * i),
            (pk, layer, tree, h - 1, 2 * i + 1))


def parent_hash(parent, left, right):
    pk, layer, tree, h, i = parent
    # SHA2 compressed TREE address. Key-pair address bytes are zero for TREE.
    address = struct.pack('>BQ B III', layer, tree, 2, 0, h, i)
    return sha(pk[:N] + bytes(64 - N) + address + left + right)[:N]


def plan(required, mode):
    if mode == 0:
        return sorted(required), []
    levels = [set() for _ in range(HEIGHT)]
    for key in required:
        levels[key[3]].add(key)
    derivable = set()
    for h in range(HEIGHT - 1):
        for pk, layer, tree, _, i in levels[h]:
            if i & 1 or (pk, layer, tree, h, i + 1) not in levels[h]:
                continue
            parent = (pk, layer, tree, h + 1, i // 2)
            derivable.add(parent)
            levels[h + 1].add(parent)
    # Discard computations that do not contribute to any required node.
    needed = required & derivable
    by_height = [[] for _ in range(HEIGHT)]
    for key in needed:
        by_height[key[3]].append(key)
    for h in range(HEIGHT - 1, 0, -1):
        for parent in by_height[h]:
            for child in children(parent):
                if child in derivable and child not in needed:
                    needed.add(child)
                    by_height[h - 1].append(child)
    return sorted(required - derivable), [k for level in by_height for k in level]


class Reader:
    def __init__(self, data):
        self.data = memoryview(data)
        self.pos = 0

    def take(self, size):
        end = self.pos + size
        check(end <= len(self.data), 'truncated stream')
        value = bytes(self.data[self.pos:end])
        self.pos = end
        return value

    def finish(self):
        check(self.pos == len(self.data), 'trailing bytes')


def encode(rows, mode):
    check(mode in (0, 1) and 1 <= len(rows) <= LIMIT, 'invalid batch')
    wire = bytearray(HEADER.pack(MAGIC, mode, len(rows)))
    upper, nodes = {}, {}
    for pk, message, signature in rows:
        check(len(signature) == SIG, 'signature length')
        src = Reader(signature)
        r = src.take(N)
        wire.extend(r + src.take(FORS))
        for site in coordinates(pk, message, r):
            wots = src.take(WOTS)
            if site[1] == 0:
                wire.extend(wots)
            elif site not in upper:
                upper[site] = wots
                wire.extend(wots)
            else:
                check(upper[site] == wots, 'upper WOTS disagreement')
            for node in path(site):
                value = src.take(N)
                check(nodes.setdefault(node, value) == value, 'authentication node disagreement')
        src.finish()
    literals, operations = plan(set(nodes), mode)
    for node in literals:
        wire.extend(nodes[node])
    return bytes(wire), {'required_nodes': len(nodes), 'literal_nodes': len(literals),
                         'parent_hash_calls': len(operations)}


def decode(wire, public):
    src = Reader(wire)
    magic, mode, count = HEADER.unpack(src.take(HEADER.size))
    check(magic == MAGIC and mode in (0, 1), 'bad header')
    check(1 <= count <= LIMIT and count == len(public), 'public input count')
    upper, required, templates = {}, set(), []
    for pk, message in public:
        r = src.take(N)
        prefix = r + src.take(FORS)
        layers = []
        for site in coordinates(pk, message, r):
            if site[1] == 0:
                wots = src.take(WOTS)
            else:
                if site not in upper:
                    upper[site] = src.take(WOTS)
                wots = upper[site]
            keys = path(site)
            required.update(keys)
            layers.append((wots, keys))
        templates.append((prefix, layers))
    literals, operations = plan(required, mode)
    nodes = {key: src.take(N) for key in literals}
    src.finish()
    for parent in operations:
        left, right = children(parent)
        nodes[parent] = parent_hash(parent, nodes[left], nodes[right])
    out = []
    for prefix, layers in templates:
        raw = bytearray(prefix)
        for wots, keys in layers:
            raw.extend(wots)
            for key in keys:
                raw.extend(nodes[key])
        out.append(bytes(raw))
    return out


def sign_fixture(job):
    index, shared = job
    message = sha(b'Sitoshi/SLH128s/auth-node-study/' + struct.pack('>I', index))
    if shared is None:
        with oqs.Signature(ALG) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(message)
    else:
        pk, sk = shared
        with oqs.Signature(ALG, secret_key=sk) as signer:
            sig = signer.sign(message)
    return pk, message, sig


def must_reject_encoding(wire, public):
    try:
        decode(wire, public)
    except ValueError:
        return
    raise RuntimeError('malformed encoding accepted')


def trial(rows, verifier, shared):
    public = [(pk, msg) for pk, msg, _ in rows]
    expected = [sig for _, _, sig in rows]
    check(len(set(msg for _, msg in public)) == len(rows), 'duplicate messages')
    check(len(set(pk for pk, _ in public)) == (1 if shared else len(rows)), 'key layout')
    def verify(sigs):
        return all(verifier.verify(msg, sig, pk) for (pk, msg), sig in zip(public, sigs, strict=True))
    check(verify(expected), 'original signature rejected')
    encodings = [encode(rows, mode) for mode in (0, 1)]
    timings = [[], []]
    raw_times = []
    for repetition in range(3):
        start = time.thread_time_ns()
        check(verify(expected), 'raw verification failed')
        raw_times.append(time.thread_time_ns() - start)
        for mode in ((0, 1) if repetition % 2 == 0 else (1, 0)):
            wire, _ = encodings[mode]
            start = time.thread_time_ns()
            rebuilt = decode(wire, public)
            check(verify(rebuilt), 'rebuilt signature rejected')
            elapsed = time.thread_time_ns() - start
            check(rebuilt == expected, 'signature bytes changed')
            timings[mode].append(elapsed)
    base, pruned = [wire for wire, _ in encodings]
    before, after = [stats for _, stats in encodings]
    saved = len(base) - len(pruned)
    check(saved == N * (before['literal_nodes'] - after['literal_nodes']), 'wire accounting')
    if shared and len(rows) == LIMIT:
        check(saved > 0, 'largest batch failed to exercise parent omission')
    if not shared:
        check(saved == 0 and after['parent_hash_calls'] == 0, 'cross-key sharing')
    must_reject_encoding(pruned[:-1], public)
    must_reject_encoding(pruned + b'\x00', public)
    damaged = pruned[:-1] + bytes([pruned[-1] ^ 1])
    check(not verify(decode(damaged, public)), 'corrupted literal survived verification')
    return {'signatures': len(rows), 'raw_signature_bytes': sum(map(len, expected)),
            'dictionary_bytes': len(base), 'pruned_bytes': len(pruned),
            'incremental_bytes_saved': saved, 'authentication_nodes': after,
            'raw_liboqs_median_thread_ns': statistics.median(raw_times),
            'dictionary_decode_and_verify_median_thread_ns': statistics.median(timings[0]),
            'pruned_decode_and_verify_median_thread_ns': statistics.median(timings[1]),
            'pruned_wire_sha256': sha(pruned).hex()}


def main():
    available = os.sched_getaffinity(0)
    with oqs.Signature(ALG) as signer:
        pk = signer.generate_keypair()
        shared = (pk, signer.export_secret_key())
    workers = min(12, len(available))
    jobs = [(i, shared) for i in range(LIMIT)] + [(LIMIT + i, None) for i in range(64)]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        rows = list(pool.map(sign_fixture, jobs, chunksize=8))
    cpu = min(available)
    os.sched_setaffinity(0, {cpu})
    try:
        with oqs.Signature(ALG) as verifier:
            repeated = [trial(rows[:n], verifier, True) for n in (16, 64, 256, LIMIT)]
            independent = trial(rows[LIMIT:], verifier, False)
    finally:
        os.sched_setaffinity(0, available)
    print(json.dumps({'status': 'PASS', 'algorithm': ALG, 'liboqs': oqs.oqs_version(),
                      'machine': platform.machine(), 'verification_cpu': cpu,
                      'fixture_generation_workers': workers, 'shared_key': repeated,
                      'independent_keys': independent,
                      'scope': 'Fresh random test keys. Ordered public keys and signed messages supplied externally. Timings include Python reconstruction and one liboqs check per signature. Byte totals cover the batch encoding only.'}, sort_keys=True))


if __name__ == '__main__':
    main()
