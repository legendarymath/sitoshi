"""Measure public subtree checkpoints for the final XMSS layer of SLH-DSA-SHA2-128s.

A cache contains one level of the public tree in left-to-right order. A helper
uses it to supply upper authentication siblings. The wallet computes the lower
siblings with its secret seed and checks the entire path against its enrolled
root. The zero-cache control regenerates every sibling. The timed wallet also
regenerates the target WOTS+ public leaf in every mode, giving each mode the
same root check. No signer counters or one-time secrets enter the cache.
"""
import hashlib
import hmac
import json
import os
import platform
import random
import statistics
import struct
import time

import oqs

ALG = 'SLH_DSA_PURE_SHA2_128S'
N = 16
HEIGHT = 9
TOP_LAYER = 6
CUTS = (9, 8, 6, 3, 0)
ROUNDS = 7
CLOCK = time.thread_time_ns


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def row_size(cut):
    require(cut in CUTS, 'unknown cache format')
    return 0 if cut == HEIGHT else N * (1 << (HEIGHT - cut))


def address(kind, keypair, field1, field2):
    # SHA2 compressed ADRS: layer, tree, type, then three big-endian words.
    return struct.pack('>BQBIII', TOP_LAYER, 0, kind, keypair, field1, field2)


class PublicTree:
    def __init__(self, public_key):
        require(len(public_key) == 2 * N, 'public key length')
        self.root = public_key[N:]
        self.prefix = hashlib.sha256(public_key[:N] + bytes(64 - N))

    def digest(self, addr, value):
        ctx = self.prefix.copy()
        ctx.update(addr)
        ctx.update(value)
        return ctx.digest()[:N]

    def parent(self, height, index, left, right):
        return self.digest(address(2, 0, height, index), left + right)

    def from_row(self, row, cut, height, index):
        if height == cut:
            return row[N * index:N * (index + 1)]
        left = self.from_row(row, cut, height - 1, 2 * index)
        right = self.from_row(row, cut, height - 1, 2 * index + 1)
        return self.parent(height, index, left, right)

    def upper_path(self, row, cut, leaf_index):
        require(len(row) == row_size(cut), 'cache row length')
        require(0 <= leaf_index < 1 << HEIGHT, 'leaf index')
        return b''.join(self.from_row(row, cut, height, (leaf_index >> height) ^ 1)
                        for height in range(cut, HEIGHT))


class WalletTree:
    def __init__(self, secret_key, public_key):
        require(len(secret_key) == 4 * N and secret_key[2 * N:] == public_key,
                'SLH-DSA key layout or enrollment mismatch')
        self.public = PublicTree(public_key)
        self.seed = secret_key[:N]

    def leaf(self, index):
        endpoints = bytearray()
        for chain in range(35):
            value = self.public.digest(address(5, index, chain, 0), self.seed)
            for step in range(15):
                value = self.public.digest(address(0, index, chain, step), value)
            endpoints.extend(value)
        return self.public.digest(address(1, index, 0, 0), endpoints)

    def subtree(self, height, index):
        if height == 0:
            return self.leaf(index)
        left = self.subtree(height - 1, 2 * index)
        right = self.subtree(height - 1, 2 * index + 1)
        return self.public.parent(height, index, left, right)

    def prepare(self, cut):
        if cut == HEIGHT:
            return b''
        row = b''.join(self.subtree(cut, i) for i in range(1 << (HEIGHT - cut)))
        require(len(row) == row_size(cut), 'generated cache length')
        require(self.public.from_row(row, cut, HEIGHT, 0) == self.public.root,
                'generated row does not match enrollment')
        return row

    def checked_path(self, leaf_index, cut, supplied):
        require(cut in CUTS and 0 <= leaf_index < 1 << HEIGHT, 'wallet parameters')
        require(len(supplied) == N * (HEIGHT - cut), 'upper path length')
        node = self.leaf(leaf_index)
        path = bytearray()
        for height in range(HEIGHT):
            index = leaf_index >> height
            if height < cut:
                sibling = self.subtree(height, index ^ 1)
            else:
                start = N * (height - cut)
                sibling = supplied[start:start + N]
            path.extend(sibling)
            left, right = (sibling, node) if index & 1 else (node, sibling)
            node = self.public.parent(height + 1, index >> 1, left, right)
        require(hmac.compare_digest(node, self.public.root), 'root mismatch')
        return bytes(path)


def top_index(public_key, message, signature):
    # FIPS 205 pure mode with empty context. H_msg uses 21 FORS bytes, then
    # seven bytes for the 54-bit tree index. The last XMSS layer uses its high nine bits.
    r = signature[:N]
    inner = hashlib.sha256(r + public_key + b'\x00\x00' + message).digest()
    mgf_block = hashlib.sha256(r + public_key[:N] + inner + bytes(4)).digest()
    tree_index = int.from_bytes(mgf_block[21:28], 'big') & ((1 << 54) - 1)
    return tree_index >> 45


def rejects(call, expected):
    try:
        call()
    except ValueError as exc:
        require(str(exc) == expected, 'wrong rejection reason: ' + str(exc))
        return
    raise ValueError('accepted control: ' + expected)


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
    with oqs.Signature(ALG) as signer:
        pk = signer.generate_keypair()
        sk = signer.export_secret_key()
        fixtures = []
        for payment in range(4):
            msg = hashlib.sha256(b'Sitoshi/SLH/top-subtree/payment/' + bytes([payment])).digest()
            sig = signer.sign(msg)
            require(len(sig) == 7856 and signer.verify(msg, sig, pk), 'liboqs fixture')
            fixtures.append((msg, sig, top_index(pk, msg, sig)))

    wallet = WalletTree(sk, pk)
    helper = PublicTree(pk)
    banks = {}
    setup = {}
    for cut in CUTS:
        start = CLOCK()
        banks[cut] = wallet.prepare(cut)
        setup[cut] = CLOCK() - start if cut != HEIGHT else 0

    exact = 0
    with oqs.Signature(ALG) as verifier:
        for msg, sig, index in fixtures:
            for cut in CUTS:
                upper = helper.upper_path(banks[cut], cut, index)
                path = wallet.checked_path(index, cut, upper)
                rebuilt = sig[:-HEIGHT * N] + path
                require(rebuilt == sig and verifier.verify(msg, rebuilt, pk), 'liboqs path mismatch')
                exact += 1

    # A new wallet object receives only the canonical secret key and enrolled
    # public key. It uses no helper, cache or record of earlier payments.
    restored = WalletTree(sk, pk)
    for _, sig, index in fixtures:
        require(restored.checked_path(index, HEIGHT, b'') == sig[-HEIGHT * N:], 'cold restore')

    index = fixtures[0][2]
    upper = helper.upper_path(banks[0], 0, index)
    for height in range(HEIGHT):
        damaged = bytearray(upper)
        damaged[N * height] ^= 1
        rejects(lambda: wallet.checked_path(index, 0, damaged), 'root mismatch')
    rejects(lambda: wallet.checked_path(index, 0, upper[:-1]), 'upper path length')
    rejects(lambda: wallet.checked_path(index, 0, upper + b'\x00'), 'upper path length')
    rejects(lambda: helper.upper_path(banks[8][:-1], 8, index), 'cache row length')
    rejects(lambda: helper.upper_path(banks[8] + b'\x00', 8, index), 'cache row length')
    with oqs.Signature(ALG) as other:
        other_pk = other.generate_keypair()
        foreign = WalletTree(other.export_secret_key(), other_pk)
        foreign_row = foreign.prepare(8)
    rejects(lambda: wallet.checked_path(index, 8, helper.upper_path(foreign_row, 8, index)),
            'root mismatch')

    # Interleave formats on identical signatures. Each lookup starts from the
    # serialized row; no decoded parent nodes survive between lookups.
    rng = random.Random(2394)
    times = {cut: [] for cut in CUTS}
    for _ in range(ROUNDS):
        for _, sig, index in fixtures:
            order = list(CUTS)
            rng.shuffle(order)
            for cut in order:
                start = CLOCK()
                upper = helper.upper_path(banks[cut], cut, index) if cut != HEIGHT else b''
                middle = CLOCK()
                path = wallet.checked_path(index, cut, upper)
                end = CLOCK()
                require(path == sig[-HEIGHT * N:], 'timed path mismatch')
                times[cut].append((middle - start, end - middle, end - start))

    rows = []
    for cut in CUTS:
        panels = times[cut]
        median = statistics.median
        paired_savings = [base[2] - test[2] for base, test in zip(times[HEIGHT], panels)]
        saved = median(paired_savings)
        rows.append({'cut_height': cut, 'persisted_public_B': len(banks[cut]),
                     'upper_path_payload_B': N * (HEIGHT - cut),
                     'wallet_wots_public_leaves_per_lookup': 1 << cut,
                     'setup_including_root_check_ns': setup[cut], 'paired_samples': len(panels),
                     'median_helper_ns': median(p[0] for p in panels) if cut != HEIGHT else 0,
                     'median_wallet_ns': median(p[1] for p in panels),
                     'median_combined_ns': median(p[2] for p in panels),
                     'median_paired_combined_ns_saved': saved,
                     'paired_combined_wins': sum(x > 0 for x in paired_savings),
                     'estimated_setup_payback_lookups': int(-(-setup[cut] // saved)) if saved > 0 else None})
    print(json.dumps({'status': 'PASS', 'algorithm': ALG, 'cpu': cpu,
                      'arch': platform.machine(), 'python': platform.python_version(),
                      'liboqs': oqs.oqs_version(), 'payment_top_indices': [f[2] for f in fixtures],
                      'exact_liboqs_reconstructions': exact, 'cold_restores': len(fixtures),
                      'changed_siblings_rejected': HEIGHT, 'foreign_row_rejected': True,
                      'framing_controls_rejected': 4, 'rows': rows,
                      'scope': 'Synthetic payment digests. One-core Python/OpenSSL top-tree path construction and root check. Host and wallet run in one process. Payload excludes transport framing. Setup payback uses the measured setup and paired median CPU saving. Device RAM, leakage, transport latency and end-to-end signer speed remain unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
