"""Measure payment-specific XMSS path retention during SLH-DSA-SHA2-128s restore.

Run with the Sitoshi liboqs Python environment on Linux. Both signers receive
an independently generated stock public key, its 48-byte recovery seed and the
same payment. They compare the entire public key before the first output write.
The baseline computes only the missing sibling subtrees when it needs the top
path again. It does not rebuild the target leaf on that second pass.
"""
import hashlib
import hmac
import io
import json
import os
import statistics
import struct
import time

import oqs


N = 16
XMSS_HEIGHT = 9
LAYERS = 7
FORS_HEIGHT = 12
FORS_TREES = 14
LAST_LAYER = LAYERS - 1
MASK = (1 << XMSS_HEIGHT) - 1
U32 = struct.Struct('>I').pack
STEPS = tuple(U32(i) for i in range(16))
CHAINS = tuple(U32(i) for i in range(35))
ZERO = U32(0)


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def address(layer, tree, kind, keypair=0):
    return bytes([layer]) + tree.to_bytes(8, 'big') + bytes([kind]) + U32(keypair)


def tree_node(height, index, leaf, parent):
    if height == 0:
        return leaf(index)
    left = tree_node(height - 1, 2 * index, leaf, parent)
    right = tree_node(height - 1, 2 * index + 1, leaf, parent)
    return parent(height, index, left, right)


def siblings(height, index, leaf, parent):
    return [tree_node(h, (index >> h) ^ 1, leaf, parent) for h in range(height)]


def ascend(index, value, path, parent):
    for h, sibling in enumerate(path, start=1):
        if index & 1:
            value = parent(h, index >> 1, sibling, value)
        else:
            value = parent(h, index >> 1, value, sibling)
        index >>= 1
    return value


def wots_digits(message):
    digits = [v for byte in message for v in (byte >> 4, byte & 15)]
    checksum = sum(15 - digit for digit in digits)
    return digits + [checksum >> 8, (checksum >> 4) & 15, checksum & 15]


class Signer:
    def __init__(self, seed):
        check(len(seed) == 3 * N, 'recovery seed length')
        self.secret = seed[:N]
        self.prf = seed[N:2 * N]
        self.public_seed = seed[2 * N:]
        self.midstate = hashlib.sha256(self.public_seed + bytes(64 - N))
        self.upper_public_leaves = 0

    def digest(self, addr, data):
        state = self.midstate.copy()
        state.update(addr)
        state.update(data)
        return state.digest()[:N]

    def wots(self, layer, tree, index, message=None, need_public=True):
        # A selected lower-layer leaf produces its signature and its public
        # value in one walk. A top-layer signature stops each chain early.
        secret_addr = address(layer, tree, 5, index)
        chain_addr = address(layer, tree, 0, index)
        digits = None if message is None else wots_digits(message)
        signature = bytearray()
        endpoints = bytearray()
        for i, chain in enumerate(CHAINS):
            value = self.digest(secret_addr + chain + ZERO, self.secret)
            stop = 15 if digits is None else digits[i]
            prefix = chain_addr + chain
            for step in range(stop):
                value = self.digest(prefix + STEPS[step], value)
            if digits is not None:
                signature.extend(value)
            if need_public:
                for step in range(stop, 15):
                    value = self.digest(prefix + STEPS[step], value)
                endpoints.extend(value)
        pub = None
        if need_public:
            pub = self.digest(address(layer, tree, 1, index) + ZERO + ZERO, endpoints)
            if layer == LAST_LAYER:
                self.upper_public_leaves += 1
        return bytes(signature), pub

    def xmss_functions(self, layer, tree):
        prefix = address(layer, tree, 2)

        def leaf(i):
            return self.wots(layer, tree, i)[1]

        def parent(h, i, left, right):
            return self.digest(prefix + U32(h) + U32(i), left + right)

        return leaf, parent

    def fors(self, md, tree, keypair):
        sk_addr = address(0, tree, 6, keypair) + ZERO
        node_addr = address(0, tree, 3, keypair)

        def secret(i):
            return self.digest(sk_addr + U32(i), self.secret)

        def leaf(i):
            return self.digest(node_addr + ZERO + U32(i), secret(i))

        def parent(h, i, left, right):
            return self.digest(node_addr + U32(h) + U32(i), left + right)

        message = int.from_bytes(md, 'big')
        roots = bytearray()
        signature = bytearray()
        for t in range(FORS_TREES):
            shift = (FORS_TREES - 1 - t) * FORS_HEIGHT
            digit = (message >> shift) & ((1 << FORS_HEIGHT) - 1)
            index = (t << FORS_HEIGHT) + digit
            path = siblings(FORS_HEIGHT, index, leaf, parent)
            opening = secret(index)
            signature.extend(opening)
            signature.extend(b''.join(path))
            value = self.digest(node_addr + ZERO + U32(index), opening)
            roots.extend(ascend(index, value, path, parent))
        pk = self.digest(address(0, tree, 4, keypair) + ZERO + ZERO, roots)
        return bytes(signature), pk

    def restore_sign(self, pin, payment, retain, emit):
        if len(pin) != 32 or not hmac.compare_digest(pin[:N], self.public_seed):
            return False
        # Pure SLH-DSA, empty context, deterministic signing with opt_rand = PK.seed.
        message = bytes(2) + payment
        randomizer = hmac.digest(self.prf, self.public_seed + message, 'sha256')[:N]
        inner = hashlib.sha256(randomizer + pin + message).digest()
        digest = hashlib.sha256(randomizer + self.public_seed + inner + ZERO).digest()[:30]
        tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
        index = int.from_bytes(digest[28:], 'big') & MASK
        top_index = tree >> ((LAST_LAYER - 1) * XMSS_HEIGHT)
        upper_leaf, upper_parent = self.xmss_functions(LAST_LAYER, 0)
        top_path = None
        if retain:
            path = siblings(XMSS_HEIGHT, top_index, upper_leaf, upper_parent)
            root = ascend(top_index, upper_leaf(top_index), path, upper_parent)
            top_path = b''.join(path)
            del path
        else:
            root = tree_node(XMSS_HEIGHT, 0, upper_leaf, upper_parent)
        if not hmac.compare_digest(root, pin[N:]):
            return False
        emit(randomizer)
        fors_signature, value = self.fors(digest[:21], tree, index)
        emit(fors_signature)
        for layer in range(LAST_LAYER):
            leaf, parent = self.xmss_functions(layer, tree)
            path = siblings(XMSS_HEIGHT, index, leaf, parent)
            wots_signature, public_leaf = self.wots(layer, tree, index, value)
            emit(wots_signature)
            emit(b''.join(path))
            value = ascend(index, public_leaf, path, parent)
            index = tree & MASK
            tree >>= XMSS_HEIGHT
        check((tree, index) == (0, top_index), 'upper address changed')
        upper_signature, _ = self.wots(LAST_LAYER, 0, index, value, need_public=False)
        emit(upper_signature)
        if top_path is None:
            top_path = b''.join(siblings(XMSS_HEIGHT, index, upper_leaf, upper_parent))
        check(len(top_path) == 144, 'upper path length')
        emit(top_path)
        return True


def trial(seed, pin, payment, retain):
    output = io.BytesIO()
    start = time.process_time_ns()
    signer = Signer(seed)
    accepted = signer.restore_sign(pin, payment, retain, output.write)
    elapsed = time.process_time_ns() - start
    check(accepted, 'stock public key did not match reconstructed key')
    return output.getvalue(), elapsed, signer.upper_public_leaves


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    names = oqs.get_enabled_sig_mechanisms()
    mechanism = next(name for name in names if name.upper().replace('-', '_') == 'SLH_DSA_PURE_SHA2_128S')
    rows = []
    for fixture in range(2):
        payment = hashlib.sha256(b'Sitoshi restore path comparison' + U32(fixture)).digest()
        with oqs.Signature(mechanism) as stock:
            pin = stock.generate_keypair()
            sk = stock.export_secret_key()
            check(len(sk) == 64 and sk[32:] == pin, 'stock key layout')
            order = (False, True) if fixture == 0 else (True, False)
            results = {mode: trial(sk[:48], pin, payment, mode) for mode in order}
            baseline, base_ns, base_leaves = results[False]
            retained, keep_ns, keep_leaves = results[True]
            check(len(retained) == 7856 and baseline == retained, 'wire mismatch')
            check((base_leaves, keep_leaves) == (1023, 512), 'upper leaf accounting')
            check(stock.verify(payment, retained, pin), 'stock verification failed')
            check(not stock.verify(payment + b'!', retained, pin), 'changed payment accepted')
            changed = retained[:-1] + bytes([retained[-1] ^ 1])
            check(not stock.verify(payment, changed, pin), 'changed upper sibling accepted')
            wrong_pin = pin[:-1] + bytes([pin[-1] ^ 1])
            sink = io.BytesIO()
            rejected = not Signer(sk[:48]).restore_sign(wrong_pin, payment, True, sink.write)
            check(rejected and sink.tell() == 0, 'signature bytes emitted for wrong funded root')
            rows.append({'fixture': fixture, 'first_mode': 'retain' if order[0] else 'discard',
                         'signature_B': len(retained), 'retained_path_B': XMSS_HEIGHT * N,
                         'discard_upper_leaves': base_leaves, 'retain_upper_leaves': keep_leaves,
                         'discard_cpu_ms': base_ns / 1e6, 'retain_cpu_ms': keep_ns / 1e6,
                         'paired_saved_cpu_ms': (base_ns - keep_ns) / 1e6})
    print(json.dumps({'status': 'PASS', 'mechanism': mechanism, 'cpu': cpu,
                      'liboqs': oqs.oqs_version(), 'rows': rows,
                      'median_paired_saved_cpu_ms': statistics.median(r['paired_saved_cpu_ms'] for r in rows),
                      'scope': 'Two fresh stock keys, one payment each, paired Python host CPU time. The 144 bytes count serialized sibling hashes. Python allocations, device RAM, physical leakage and native one-page latency are unmeasured.'}))


if __name__ == '__main__':
    main()
