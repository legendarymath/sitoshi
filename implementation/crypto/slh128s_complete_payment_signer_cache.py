"""Measure complete FIPS 205 SHA2-128s signing with an optional public top-tree cache.

Run on the Core pod. Uses disposable liboqs keys. The cache format is local to this
experiment. Published output contains no private key, signing coins or cache contents.
"""
import hashlib
import hmac
import json
import os
import platform
import statistics
import struct
import sys
import time

import oqs


N = 16
HEIGHT = 9
LAYERS = 7
CUT = 4
WIDTH = 1 << HEIGHT
GROUP = 1 << CUT
HEADER = b'STC1' + bytes([CUT])
CACHE_BYTES = len(HEADER) + N * (WIDTH // GROUP)
ADDR = struct.Struct('>BQBIII')
WORD = struct.Struct('>I')


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def algorithm():
    names = oqs.get_enabled_sig_mechanisms()
    for name in names:
        norm = ''.join(c for c in name.lower() if c.isalnum())
        if norm in {'slhdsapuresha2128s', 'slhdsasha2128spure', 'slhdsasha2128s'}:
            return name
    raise RuntimeError('FIPS 205 pure SHA2-128s is required. Enabled SLH names: ' + str([x for x in names if 'slh' in x.lower()]))


def fold(nodes, target, base, height, parent):
    # base is the absolute index of nodes[0] at this height. target is local.
    require(nodes and len(nodes) & (len(nodes) - 1) == 0, 'invalid tree width')
    path = []
    while len(nodes) > 1:
        if target is not None:
            path.append(nodes[target ^ 1])
            target >>= 1
        height += 1
        base >>= 1
        nodes = [parent(height, base + j // 2, nodes[j] + nodes[j + 1]) for j in range(0, len(nodes), 2)]
    return nodes[0], b''.join(path)


def wots_digits(message):
    digits = [v for octet in message for v in (octet >> 4, octet & 15)]
    checksum = sum(15 - v for v in digits)
    return digits + [checksum >> 8, (checksum >> 4) & 15, checksum & 15]


class Signer:
    def __init__(self, secret, public):
        require(len(secret) == 64 and len(public) == 32 and secret[32:] == public, 'unexpected FIPS key layout')
        self.secret_seed = secret[:16]
        self.secret_prf = secret[16:32]
        self.public_seed = public[:16]
        self.root = public[16:]
        self.seeded = hashlib.sha256(self.public_seed + bytes(64 - N))

    def tweak(self, layer, tree, kind, keypair, field1, field2, data):
        state = self.seeded.copy()
        state.update(ADDR.pack(layer, tree, kind, keypair, field1, field2))
        state.update(data)
        return state.digest()[:N]

    def wots_leaf(self, layer, tree, leaf, digits):
        endpoints = bytearray()
        signature = bytearray()
        for chain in range(35):
            value = self.tweak(layer, tree, 5, leaf, chain, 0, self.secret_seed)
            selected = digits[chain] if digits is not None else -1
            for step in range(15):
                if step == selected:
                    signature.extend(value)
                value = self.tweak(layer, tree, 0, leaf, chain, step, value)
            if selected == 15:
                signature.extend(value)
            endpoints.extend(value)
        return self.tweak(layer, tree, 1, leaf, 0, 0, endpoints), bytes(signature)

    def xmss_span(self, layer, tree, start, count, target=None, digits=None):
        nodes = []
        signature = b''
        for index in range(start, start + count):
            node, part = self.wots_leaf(layer, tree, index, digits if index == target else None)
            nodes.append(node)
            if index == target:
                signature = part
        def parent(height, index, pair):
            return self.tweak(layer, tree, 2, 0, height, index, pair)
        local = None if target is None else target - start
        root, path = fold(nodes, local, start, 0, parent)
        return root, signature + path

    def upper_path(self, roots, target):
        def parent(height, index, pair):
            return self.tweak(LAYERS - 1, 0, 2, 0, height, index, pair)
        return fold(roots, target, 0, CUT, parent)

    def enroll(self):
        roots = [self.xmss_span(LAYERS - 1, 0, j, GROUP)[0] for j in range(0, WIDTH, GROUP)]
        require(self.upper_path(roots, None)[0] == self.root, 'enrollment differs from the stock public root')
        return HEADER + b''.join(roots)

    def xmss_top(self, leaf, digits, cache):
        if cache is not None and len(cache) == CACHE_BYTES and cache.startswith(HEADER):
            roots = [cache[j:j + N] for j in range(len(HEADER), len(cache), N)]
            group = leaf // GROUP
            root, upper = self.upper_path(roots, group)
            if hmac.compare_digest(root, self.root):
                local_root, lower = self.xmss_span(LAYERS - 1, 0, group * GROUP, GROUP, leaf, digits)
                require(hmac.compare_digest(local_root, roots[group]), 'local subtree differs from authenticated entry')
                return root, lower + upper, 'cached'
        root, signature = self.xmss_span(LAYERS - 1, 0, 0, WIDTH, leaf, digits)
        return root, signature, 'uncached' if cache is None else 'fallback'

    def fors(self, digest, tree, keypair):
        # FIPS 205 base_2b reads the 14 consecutive 12-bit indices MSB first.
        packed = int.from_bytes(digest, 'big')
        roots = bytearray()
        signature = bytearray()
        def parent(height, index, pair):
            return self.tweak(0, tree, 3, keypair, height, index, pair)
        for number in range(14):
            selected = (packed >> (12 * (13 - number))) & 4095
            base = number << 12
            nodes = []
            for offset in range(4096):
                index = base + offset
                value = self.tweak(0, tree, 6, keypair, 0, index, self.secret_seed)
                if offset == selected:
                    signature.extend(value)
                nodes.append(self.tweak(0, tree, 3, keypair, 0, index, value))
            root, path = fold(nodes, selected, base, 0, parent)
            roots.extend(root)
            signature.extend(path)
        return self.tweak(0, tree, 4, keypair, 0, 0, roots), bytes(signature)

    def sign(self, message, coins, cache):
        require(len(coins) == N, 'signing randomness must be n bytes')
        framed = b'\x00\x00' + message  # pure SLH-DSA, empty context
        randomizer = hmac.digest(self.secret_prf, coins + framed, 'sha256')[:N]
        inner = hashlib.sha256(randomizer + self.public_seed + self.root + framed).digest()
        # SHA2-128s needs 30 MGF1 bytes, all in counter block zero.
        digest = hashlib.sha256(randomizer + self.public_seed + inner + WORD.pack(0)).digest()[:30]
        tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
        leaf = int.from_bytes(digest[28:], 'big') & (WIDTH - 1)
        root, fors_sig = self.fors(digest[:21], tree, leaf)
        signature = bytearray(randomizer + fors_sig)
        mode = None
        for layer in range(LAYERS):
            digits = wots_digits(root)
            if layer == LAYERS - 1:
                require(tree == 0, 'top-tree index must be zero')
                root, part, mode = self.xmss_top(leaf, digits, cache)
            else:
                root, part = self.xmss_span(layer, tree, 0, WIDTH, leaf, digits)
            signature.extend(part)
            leaf, tree = tree & (WIDTH - 1), tree >> HEIGHT
        require(root == self.root and len(signature) == 7856, 'signer final root or length mismatch')
        return bytes(signature), mode


def timed(function, *args):
    start = time.thread_time_ns()
    result = function(*args)
    return result, time.thread_time_ns() - start


def main():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    name = algorithm()
    cases = []
    enrollment_ns = []
    controls = []
    previous_cache = None
    for key_index in range(2):
        with oqs.Signature(name) as stock:
            public = stock.generate_keypair()
            signer = Signer(stock.export_secret_key(), public)
            cache, ns = timed(signer.enroll)
            require(len(cache) == CACHE_BYTES == 517, 'incorrect cache framing')
            enrollment_ns.append(ns)
            for sample in range(4):
                # Synthetic wallet digest; transaction construction is outside the timed region.
                message = hashlib.sha256(b'Sitoshi/SLH/payment-fixture/v1' + bytes([key_index, sample]) + os.urandom(32)).digest()
                coins = os.urandom(N)
                order = ('cached', 'uncached') if (key_index + sample) % 2 else ('uncached', 'cached')
                signed = {}
                times = {}
                for mode in order:
                    (signature, used), elapsed = timed(signer.sign, message, coins, cache if mode == 'cached' else None)
                    require(used == mode, 'unexpected signing path')
                    signed[mode] = signature
                    times[mode] = elapsed
                require(signed['cached'] == signed['uncached'], 'cache changed signature bytes')
                wrong = bytes([message[0] ^ 1]) + message[1:]
                require(stock.verify(message, signed['cached'], public), 'independent liboqs verification failed')
                require(not stock.verify(wrong, signed['cached'], public), 'changed payment accepted')
                native, native_ns = timed(stock.sign, message)
                require(len(native) == len(signed['cached']) and stock.verify(message, native, public), 'native signing control failed')
                cases.append({'key': key_index, 'sample': sample, 'order': order, 'cached_ns': times['cached'], 'uncached_ns': times['uncached'], 'paired_saved_ns': times['uncached'] - times['cached'], 'native_sign_ns': native_ns, 'signature_B': len(native)})
                if sample == 0:
                    edited = bytearray(cache)
                    edited[len(HEADER) + N] ^= 1
                    bad = [('edited', bytes(edited)), ('truncated', cache[:-1])]
                    if previous_cache is not None:
                        bad.append(('foreign', previous_cache))
                    for label, record in bad:
                        (recovered, used), recovery_ns = timed(signer.sign, message, coins, record)
                        require(used == 'fallback' and recovered == signed['uncached'] and stock.verify(message, recovered, public), 'fallback failed: ' + label)
                        controls.append({'key': key_index, 'case': label, 'full_sign_ns': recovery_ns})
            previous_cache = cache
    require(len(cases) == 8 and len(controls) == 5, 'incomplete panel')
    medians = {field: statistics.median(row[field] for row in cases) for field in ('uncached_ns', 'cached_ns', 'paired_saved_ns', 'native_sign_ns')}
    savings = [row['paired_saved_ns'] / row['uncached_ns'] for row in cases]
    print(json.dumps({'status': 'passed', 'algorithm': name, 'liboqs': oqs.oqs_version(), 'python': sys.version.split()[0], 'arch': platform.machine(), 'core': core, 'clock': 'thread_time_ns', 'cache_B': CACHE_BYTES, 'enrollment_ns': enrollment_ns, 'cases': cases, 'fallback_cases': controls, 'medians': medians, 'median_paired_fraction_saved': statistics.median(savings), 'faster_pairs': sum(v > 0 for v in savings), 'scope': 'Complete Python reference signatures on synthetic payment digests. Native liboqs signing is a separate control. Enrollment, flash I/O, and verification are outside the paired signing timer.'}, sort_keys=True))


if __name__ == '__main__':
    main()
