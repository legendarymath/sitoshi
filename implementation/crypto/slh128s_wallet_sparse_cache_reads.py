"""Measure logical public-cache reads for the SHA2-128s top XMSS tree.

The wallet derives its selected height-three subtree locally. Untrusted storage
supplies nodes outside that subtree. Check the resulting root against the
wallet's trusted public key before returning the authentication path.
"""
import hashlib
import json
import os
import struct
import tempfile
from collections import defaultdict

import oqs


N = 16
CUT = 3
HEIGHT = 9
TOP_LAYER = 6


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def scheme_name():
    for name in oqs.get_enabled_sig_mechanisms():
        normalized = ''.join(ch for ch in name.lower() if ch.isalnum())
        if normalized in {'slhdsapuresha2128s', 'slhdsasha2128s'}:
            return name
    raise RuntimeError('FIPS 205 pure SLH-DSA-SHA2-128s is required')


class TopTree:
    def __init__(self, public_seed):
        self.prefix = hashlib.sha256(public_seed + bytes(64 - N))

    def digest(self, kind, keypair, field1, field2, value):
        address = struct.pack('>BQBIII', TOP_LAYER, 0, kind, keypair, field1, field2)
        ctx = self.prefix.copy()
        ctx.update(address)
        ctx.update(value)
        return ctx.digest()[:N]

    def leaf(self, secret_seed, index):
        endpoints = bytearray()
        for chain in range(35):
            value = self.digest(5, index, chain, 0, secret_seed)
            for step in range(15):
                value = self.digest(0, index, chain, step, value)
            endpoints.extend(value)
        return self.digest(1, index, 0, 0, endpoints)

    def parent(self, height, index, left, right):
        return self.digest(2, 0, height, index, left + right)

    def subtree(self, secret_seed, start, height):
        check(start % (1 << height) == 0, 'unaligned subtree')
        nodes = {(0, i): self.leaf(secret_seed, i) for i in range(start, start + (1 << height))}
        for level in range(1, height + 1):
            first = start >> level
            for i in range(first, first + (1 << (height - level))):
                nodes[level, i] = self.parent(level, i, nodes[level - 1, 2*i], nodes[level - 1, 2*i + 1])
        return nodes


def signature_top_index(public_key, message, signature):
    # Pure FIPS 205 external interface, empty context. H_msg's first MGF1
    # block contains 21 FORS bytes followed by the 7-byte tree field.
    randomizer = signature[:N]
    inner = hashlib.sha256(randomizer + public_key + b'\x00\x00' + message).digest()
    block = hashlib.sha256(randomizer + public_key[:N] + inner + bytes(4)).digest()
    tree = int.from_bytes(block[21:28], 'big') & ((1 << 54) - 1)
    return tree >> 45


class CacheLayout:
    def __init__(self, storage, levels, nodes):
        self.storage = storage
        self.offset = {}
        for level in levels:
            for i in range(1 << (HEIGHT - level)):
                self.offset[level, i] = storage.tell()
                storage.write(nodes[level, i])
        storage.flush()
        self.size = os.fstat(storage.fileno()).st_size

    def cover(self, level, i):
        if (level, i) in self.offset:
            yield level, i
        else:
            yield from self.cover(level - 1, 2*i)
            yield from self.cover(level - 1, 2*i + 1)

    def read(self, index):
        required = []
        for level in range(CUT, HEIGHT):
            required.extend(self.cover(level, (index >> level) ^ 1))
        check(len(required) == len(set(required)), 'overlapping sibling subtrees')
        ordered = sorted(required, key=self.offset.__getitem__)
        values = {}
        calls = transferred = pos = 0
        while pos < len(ordered):
            end = pos + 1
            while end < len(ordered) and self.offset[ordered[end]] == self.offset[ordered[end-1]] + N:
                end += 1
            length = N * (end - pos)
            raw = os.pread(self.storage.fileno(), length, self.offset[ordered[pos]])
            check(len(raw) == length, 'short cache read')
            for j, node in enumerate(ordered[pos:end]):
                values[node] = raw[N*j:N*(j+1)]
            transferred += len(raw)
            calls += 1
            pos = end
        return values, transferred, calls


class RootMismatch(ValueError):
    pass


def authenticated_path(tree, index, local_cut_root, values, trusted_root):
    def rebuild(level, i):
        if (level, i) in values:
            return values[level, i]
        check(level > CUT, 'missing public cache node')
        return tree.parent(level, i, rebuild(level - 1, 2*i), rebuild(level - 1, 2*i + 1))

    running = local_cut_root
    path = []
    for level in range(CUT, HEIGHT):
        i = index >> level
        sibling = rebuild(level, i ^ 1)
        path.append(sibling)
        left, right = (sibling, running) if i & 1 else (running, sibling)
        running = tree.parent(level + 1, i >> 1, left, right)
    if running != trusted_root:
        raise RootMismatch('cache path disagrees with wallet public root')
    return b''.join(path)


def signed_fixtures(signer, public_key, secret_seed, tree, key_number):
    fixtures = []
    for payment in range(3):
        message = hashlib.sha256(b'sitoshi/slh-cache/payment/' + bytes([key_number, payment])).digest()
        sig = signer.sign(message)
        check(len(sig) == 7856 and signer.verify(message, sig, public_key), 'native signature')
        index = signature_top_index(public_key, message, sig)
        start = (index >> CUT) << CUT
        local = tree.subtree(secret_seed, start, CUT)
        lower = b''.join(local[h, (index >> h) ^ 1] for h in range(CUT))
        fixtures.append((message, sig, index, lower, local[CUT, index >> CUT]))
    return fixtures


def run():
    name = scheme_name()
    panels = defaultdict(list)
    verified = damaged = positions = 0
    for key_number in range(2):
        with oqs.Signature(name) as signer:
            pk = signer.generate_keypair()
            sk = signer.export_secret_key()
            check(len(pk) == 32 and len(sk) == 64 and sk[32:] == pk, 'native key format')
            tree = TopTree(pk[:N])
            nodes = tree.subtree(sk[:N], 0, HEIGHT)
            check(nodes[HEIGHT, 0] == pk[N:], 'independent top tree disagrees with liboqs')
            fixtures = signed_fixtures(signer, pk, sk[:N], tree, key_number)
            for mask in range(1 << (HEIGHT - CUT - 1)):
                levels = [CUT] + [h for h in range(CUT+1, HEIGHT) if mask & (1 << (h-CUT-1))]
                with tempfile.TemporaryFile() as storage:
                    layout = CacheLayout(storage, levels, nodes)
                    for slot in range(1 << (HEIGHT-CUT)):
                        index = slot << CUT
                        values, transferred, calls = layout.read(index)
                        upper = authenticated_path(tree, index, nodes[CUT, slot], values, pk[N:])
                        expected = b''.join(nodes[h, (index >> h) ^ 1] for h in range(CUT, HEIGHT))
                        check(upper == expected, 'cache path differs from full-tree reference')
                        panels[tuple(levels)].append((layout.size, transferred, calls))
                        positions += 1
                    for message, sig, index, lower, local_root in fixtures:
                        values, _, _ = layout.read(index)
                        upper = authenticated_path(tree, index, local_root, values, pk[N:])
                        rebuilt = sig[:-HEIGHT*N] + lower + upper
                        check(rebuilt == sig and signer.verify(message, rebuilt, pk), 'native payment replay')
                        verified += 1
                        target = next(iter(values))
                        original = values[target]
                        values[target] = bytes([original[0] ^ 1]) + original[1:]
                        try:
                            authenticated_path(tree, index, local_root, values, pk[N:])
                        except RootMismatch:
                            damaged += 1
                        else:
                            raise RuntimeError('damaged payment path accepted')
    rows = []
    for levels, samples in sorted(panels.items()):
        sizes, reads, calls = zip(*samples)
        check(len(set(sizes)) == len(set(reads)) == 1, 'storage or read size varies by position')
        rows.append({'levels': levels, 'stored_B': sizes[0], 'read_B': reads[0], 'pread_calls_min': min(calls), 'pread_calls_max': max(calls)})
    endpoints = {tuple(r['levels']): (r['stored_B'], r['read_B']) for r in rows}
    check(endpoints[(3,)] == (1024, 1008), 'base layout accounting')
    check(endpoints[tuple(range(3, 9))] == (2016, 96), 'full layout accounting')
    check((len(rows), positions, verified, damaged) == (32, 4096, 192, 192), 'incomplete panel')
    frontier = [r for r in rows if not any(s['stored_B'] <= r['stored_B'] and s['read_B'] <= r['read_B'] and (s['stored_B'], s['read_B']) != (r['stored_B'], r['read_B']) for s in rows)]
    print(json.dumps({'status': 'PASS', 'scheme': name, 'fresh_keys': 2, 'distinct_native_signatures': 6, 'layout_position_checks': positions, 'native_layout_replays': verified, 'damaged_reads_rejected': damaged, 'layouts': rows, 'storage_read_frontier': frontier, 'scope': 'Logical bytes returned by Linux pread on packed public nodes. Frontier covers complete stored levels above a height-three cut. Lower subtree is wallet-derived. Synthetic payment digests. Physical flash traffic, RAM, latency and leakage are unmeasured.'}))


if __name__ == '__main__':
    run()
