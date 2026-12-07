"""Measure a reusable public XMSS subtree cache in complete SLH-DSA-SHA2-128s signatures.

Run with the repository's liboqs Python environment. This is a host reference
signer for disposable benchmark keys. Python execution does not model MCU RAM,
constant-time signing or physical leakage.
"""
import hashlib
import hmac
import json
import os
import re
import statistics
import struct
import time

import oqs


N = 16
HEIGHT = 9
CUT = 4
LAYERS = 7
FORS_HEIGHT = 12
FORS_TREES = 14
ADDRESS = struct.Struct('>BQBIII')
ZERO = bytes(4)


def sha(data):
    return hashlib.sha256(data).digest()


def tree(height, index, leaf, parent):
    if height == 0:
        return leaf(index)
    left = tree(height - 1, 2 * index, leaf, parent)
    right = tree(height - 1, 2 * index + 1, leaf, parent)
    return parent(height, index, left + right)


def ascend(value, index, height, sibling_node, parent):
    path = bytearray()
    for level in range(height):
        sibling = sibling_node(level, index ^ 1)
        path.extend(sibling)
        pair = sibling + value if index & 1 else value + sibling
        index >>= 1
        value = parent(level + 1, index, pair)
    return value, bytes(path)


def digits(message):
    result = [v for b in message for v in (b >> 4, b & 15)]
    checksum = sum(15 - v for v in result)
    return result + [(checksum >> shift) & 15 for shift in (8, 4, 0)]


class Signer:
    def __init__(self, secret, public):
        if len(secret) != 4 * N or len(public) != 2 * N or secret[2*N:] != public:
            raise ValueError('unexpected SLH-DSA key encoding')
        self.secret_seed = secret[:N]
        self.secret_prf = secret[N:2*N]
        self.public_seed = public[:N]
        self.public_root = public[N:]
        self.prefix = hashlib.sha256(self.public_seed + bytes(64 - N))
        self.top_wots_leaves = 0

    def mix(self, address, data):
        ctx = self.prefix.copy()
        ctx.update(address)
        ctx.update(data)
        return ctx.digest()[:N]

    def wots(self, layer, tree_id, index, message_digits=None):
        endpoints = bytearray()
        signature = bytearray()
        if layer == LAYERS - 1:
            self.top_wots_leaves += 1
        for chain in range(35):
            secret_address = ADDRESS.pack(layer, tree_id, 5, index, chain, 0)
            value = self.mix(secret_address, self.secret_seed)
            target = message_digits[chain] if message_digits is not None else -1
            if target == 0:
                signature.extend(value)
            for step in range(15):
                addr = ADDRESS.pack(layer, tree_id, 0, index, chain, step)
                value = self.mix(addr, value)
                if step + 1 == target:
                    signature.extend(value)
            endpoints.extend(value)
        pk_address = ADDRESS.pack(layer, tree_id, 1, index, 0, 0)
        return bytes(signature), self.mix(pk_address, endpoints)

    def xmss_parent(self, layer, tree_id):
        def parent(height, index, pair):
            return self.mix(ADDRESS.pack(layer, tree_id, 2, 0, height, index), pair)
        return parent

    def enroll(self):
        layer = LAYERS - 1
        parent = self.xmss_parent(layer, 0)
        def leaf(index):
            return self.wots(layer, 0, index)[1]
        nodes = [tree(CUT, i, leaf, parent) for i in range(1 << (HEIGHT - CUT))]
        root = tree(HEIGHT - CUT, 0, nodes.__getitem__,
                    lambda h, i, pair: parent(h + CUT, i, pair))
        if root != self.public_root:
            raise ValueError('enrollment root mismatch')
        return b''.join(nodes)

    def xmss(self, message, layer, tree_id, index, cache=None):
        parent = self.xmss_parent(layer, tree_id)
        def leaf(i):
            return self.wots(layer, tree_id, i)[1]
        def ordinary_node(h, i):
            return tree(h, i, leaf, parent)
        wots_sig, current = self.wots(layer, tree_id, index, digits(message))
        if cache is None:
            root, path = ascend(current, index, HEIGHT, ordinary_node, parent)
        else:
            if layer != LAYERS - 1 or tree_id != 0 or len(cache) != N << (HEIGHT - CUT):
                raise ValueError('cache framing')
            def cached_node(i):
                return cache[i*N:(i+1)*N]
            def upper_parent(h, i, pair):
                return parent(h + CUT, i, pair)
            cut_node, bottom = ascend(current, index, CUT, ordinary_node, parent)
            cut_index = index >> CUT
            if cut_node != cached_node(cut_index):
                raise ValueError('selected cache node')
            def upper_sibling(h, i):
                return tree(h, i, cached_node, upper_parent)
            root, upper = ascend(cut_node, cut_index, HEIGHT - CUT, upper_sibling, upper_parent)
            path = bottom + upper
        if layer == LAYERS - 1 and root != self.public_root:
            raise ValueError('top root mismatch')
        return wots_sig + path, root

    def fors(self, digest, tree_id, keypair):
        packed = int.from_bytes(digest, 'big')
        roots = bytearray()
        signature = bytearray()
        def secret(i):
            return self.mix(ADDRESS.pack(0, tree_id, 6, keypair, 0, i), self.secret_seed)
        def parent(h, i, data):
            return self.mix(ADDRESS.pack(0, tree_id, 3, keypair, h, i), data)
        def leaf(i):
            return parent(0, i, secret(i))
        def sibling(h, i):
            return tree(h, i, leaf, parent)
        for j in range(FORS_TREES):
            shift = (FORS_TREES - 1 - j) * FORS_HEIGHT
            local_index = (packed >> shift) & ((1 << FORS_HEIGHT) - 1)
            index = (j << FORS_HEIGHT) + local_index
            opened = secret(index)
            root, path = ascend(parent(0, index, opened), index, FORS_HEIGHT, sibling, parent)
            roots.extend(root)
            signature.extend(opened + path)
        return bytes(signature), self.mix(ADDRESS.pack(0, tree_id, 4, keypair, 0, 0), roots)

    def sign(self, payment, cache=None):
        # Pure SLH-DSA, empty context, deterministic signing option.
        message = bytes(2) + payment
        randomizer = hmac.digest(self.secret_prf, self.public_seed + message, 'sha256')[:N]
        inner = sha(randomizer + self.public_seed + self.public_root + message)
        digest = sha(randomizer + self.public_seed + inner + ZERO)[:30]
        tree_id = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
        index = int.from_bytes(digest[28:], 'big') & 511
        fors_sig, root = self.fors(digest[:21], tree_id, index)
        result = bytearray(randomizer + fors_sig)
        for layer in range(LAYERS):
            top = layer == LAYERS - 1
            part, root = self.xmss(root, layer, tree_id, index, cache if top else None)
            result.extend(part)
            index, tree_id = tree_id & 511, tree_id >> HEIGHT
        return bytes(result)


def timed(function, *args):
    start = time.process_time_ns()
    value = function(*args)
    return value, time.process_time_ns() - start


def check_bad_cache(signer, cache, selected, expected_error):
    try:
        signer.xmss(bytes(N), LAYERS - 1, 0, selected, cache)
    except ValueError as error:
        if str(error) == expected_error:
            return
        raise
    raise AssertionError('accepted a damaged or unrelated enrollment')


def run():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    aliases = {'slhdsapuresha2128s', 'slhdsasha2128s', 'slhdsasha2128spure'}
    names = [a for a in oqs.get_enabled_sig_mechanisms()
             if re.sub('[^a-z0-9]', '', a.lower()) in aliases]
    if len(names) != 1:
        raise RuntimeError(f'expected one pure FIPS 205 SHA2-128s implementation, found {names}')
    with oqs.Signature(names[0]) as stock:
        public = stock.generate_keypair()
        secret = stock.export_secret_key()
        signer = Signer(secret, public)
        cache, enroll_ns = timed(signer.enroll)
        assert len(cache) == 512 and signer.top_wots_leaves == 512
        # Fresh signer instances model a wallet restored from just its normal key.
        # The only optional state crossing this boundary is the serialized public cache.
        rows = []
        for panel in range(4):
            payment = sha(b'Sitoshi SLH top tree payment' + bytes([panel]))
            durations, leaves, signatures = {}, {}, {}
            order = ('cold', 'cached') if panel % 2 == 0 else ('cached', 'cold')
            for mode in order:
                fresh = Signer(secret, public)
                sig, duration = timed(fresh.sign, payment, cache if mode == 'cached' else None)
                assert len(sig) == 7856 and stock.verify(payment, sig, public)
                assert not stock.verify(payment + bytes(1), sig, public)
                durations[mode] = duration
                leaves[mode] = fresh.top_wots_leaves
                signatures[mode] = sig
            assert signatures['cold'] == signatures['cached']
            assert leaves == {'cold': 512, 'cached': 16}
            rows.append(dict(panel=panel, order=list(order), sign_cpu_ns=durations,
                             top_wots_leaves=leaves, signature_B=len(signatures['cold'])))
        selected = 37
        for cut_index, reason in ((selected >> CUT, 'selected cache node'),
                                  ((selected >> CUT) ^ 1, 'top root mismatch')):
            broken = bytearray(cache)
            broken[cut_index*N] ^= 1
            check_bad_cache(signer, bytes(broken), selected, reason)
        check_bad_cache(signer, cache[:-1], selected, 'cache framing')
        with oqs.Signature(names[0]) as another:
            pk2 = another.generate_keypair()
            other = Signer(another.export_secret_key(), pk2)
            check_bad_cache(signer, other.enroll(), selected, 'selected cache node')
        savings = [r['sign_cpu_ns']['cold'] - r['sign_cpu_ns']['cached'] for r in rows]
        # With four samples, twice the median remains an exact integer.
        twice_median = sum(sorted(savings)[1:3])
        break_even = ((2*enroll_ns + twice_median - 1) // twice_median
                      if twice_median > 0 else None)
        print(json.dumps(dict(status='verified', algorithm=names[0], pinned_cpu=cpu,
              public_cache_B=len(cache), enrollment_cpu_ns=enroll_ns, panels=rows,
              faster_pairs=sum(s > 0 for s in savings), median_paired_saving_ns=statistics.median(savings),
              estimated_signatures_to_repay_enrollment_cpu=break_even,
              stock_verified_signatures=2*len(rows), damaged_or_unrelated_cache_cases=4,
              scope='Complete deterministic Python signing on one host. Enrollment is additional work after stock key generation. Cache bytes exclude storage framing. Physical-device timing, peak RAM and leakage remain unmeasured.')))


if __name__ == '__main__':
    run()
