"""Forward-only signature writer for the pure FIPS 205 SHA2-128s profile.

Research fixture for a public, fixed-length spending digest and empty context.
The host stages the result in a temporary file for an independent native check.
The signing routine receives only a callback for one signature element.
"""

import hashlib
import hmac
import json
import struct
import tempfile
import time

import oqs


N = 16
FORS_HEIGHT = 12
FORS_TREES = 14
XMSS_HEIGHT = 9
LAYERS = 7
WOTS_CHAINS = 35
SIG_BYTES = N * (1 + FORS_TREES * (1 + FORS_HEIGHT) + LAYERS * (WOTS_CHAINS + XMSS_HEIGHT))
ADDRESS = struct.Struct('>BQBIII')
WOTS_HASH, WOTS_PK, TREE, FORS_TREE, FORS_ROOTS, WOTS_PRF, FORS_PRF = range(7)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def native_profile():
    for name in oqs.get_enabled_sig_mechanisms():
        normalized = ''.join(ch for ch in name.lower() if ch.isalnum())
        if normalized in {'slhdsapuresha2128s', 'slhdsasha2128s', 'slhdsasha2128spure'}:
            return name
    raise RuntimeError('FIPS 205 pure SHA2-128s unavailable in this liboqs build')


def wots_digits(message):
    require(len(message) == N, 'WOTS message width')
    digits = [d for byte in message for d in (byte >> 4, byte & 15)]
    checksum = sum(15 - digit for digit in digits)
    return digits + [checksum >> 8, (checksum >> 4) & 15, checksum & 15]


class TreeHasher:
    def __init__(self, backup):
        require(len(backup) == 3 * N, 'backup width')
        self.secret_seed = backup[:N]
        self.prf_key = backup[N:2 * N]
        self.public_seed = backup[2 * N:]
        self.prefix = hashlib.sha256(self.public_seed + bytes(64 - N))
        self.max_subtree_stack_entries = 0

    def begin(self, address):
        state = self.prefix.copy()
        state.update(address)
        return state

    def node(self, address, payload):
        state = self.begin(address)
        state.update(payload)
        return state.digest()[:N]

    def wots_leaf(self, layer, tree, index, digits=None, emit=None):
        endpoints = self.begin(ADDRESS.pack(layer, tree, WOTS_PK, index, 0, 0))
        for chain in range(WOTS_CHAINS):
            start = ADDRESS.pack(layer, tree, WOTS_PRF, index, chain, 0)
            value = self.node(start, self.secret_seed)
            for step in range(16):
                if digits is not None and step == digits[chain]:
                    emit(value)
                if step < 15:
                    address = ADDRESS.pack(layer, tree, WOTS_HASH, index, chain, step)
                    value = self.node(address, value)
            endpoints.update(value)
        return endpoints.digest()[:N]

    def subtree(self, start, height, leaf, parent):
        # The aligned interval can be reduced as each right child arrives.
        stack = []
        for index in range(start, start + (1 << height)):
            value = leaf(index)
            level = 0
            while stack and stack[-1][0] == level:
                _, left = stack.pop()
                level += 1
                value = parent(level, index >> level, left, value)
            stack.append((level, value))
            self.max_subtree_stack_entries = max(self.max_subtree_stack_entries, len(stack))
        require(len(stack) == 1 and stack[0][0] == height, 'subtree reduction')
        return stack[0][1]

    def emit_path(self, index, height, value, leaf, parent, emit):
        # Disjoint sibling subtrees give the authentication nodes in wire order.
        for level in range(height):
            position = index >> level
            sibling_start = (position ^ 1) << level
            sibling = self.subtree(sibling_start, level, leaf, parent)
            emit(sibling)
            left, right = (sibling, value) if position & 1 else (value, sibling)
            value = parent(level + 1, position >> 1, left, right)
        return value

    def fors(self, tree, keypair, indices, emit):
        roots = self.begin(ADDRESS.pack(0, tree, FORS_ROOTS, keypair, 0, 0))

        def secret(index):
            return self.node(ADDRESS.pack(0, tree, FORS_PRF, keypair, 0, index), self.secret_seed)

        def leaf_from_secret(index, value):
            return self.node(ADDRESS.pack(0, tree, FORS_TREE, keypair, 0, index), value)

        def leaf(index):
            return leaf_from_secret(index, secret(index))

        def parent(height, index, left, right):
            return self.node(ADDRESS.pack(0, tree, FORS_TREE, keypair, height, index), left + right)

        for number, local_index in enumerate(indices):
            index = (number << FORS_HEIGHT) + local_index
            value = secret(index)
            emit(value)
            root = self.emit_path(index, FORS_HEIGHT, leaf_from_secret(index, value), leaf, parent, emit)
            roots.update(root)
        return roots.digest()[:N]

    def xmss(self, layer, tree, index, message, emit):
        def leaf(position):
            return self.wots_leaf(layer, tree, position)

        def parent(height, position, left, right):
            return self.node(ADDRESS.pack(layer, tree, TREE, 0, height, position), left + right)

        signed_leaf = self.wots_leaf(layer, tree, index, wots_digits(message), emit)
        return self.emit_path(index, XMSS_HEIGHT, signed_leaf, leaf, parent, emit)

    def sign(self, public_key, message, emit):
        require(len(public_key) == 2 * N and public_key[:N] == self.public_seed, 'enrollment mismatch')
        require(len(message) == 32, 'fixture expects a 32-byte digest')
        framed = b'\x00\x00' + message
        randomizer = hmac.digest(self.prf_key, self.public_seed + framed, 'sha256')[:N]
        emit(randomizer)
        inner = hashlib.sha256(randomizer + public_key + framed).digest()
        # The 30 digest bytes fit in the first SHA-256 MGF1 block.
        digest = hashlib.sha256(randomizer + self.public_seed + inner + bytes(4)).digest()[:30]
        bits = int.from_bytes(digest[:21], 'big')
        indices = [(bits >> (FORS_HEIGHT * i)) & 4095 for i in reversed(range(FORS_TREES))]
        tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
        index = int.from_bytes(digest[28:], 'big') & 511
        root = self.fors(tree, index, indices, emit)
        for layer in range(LAYERS):
            root = self.xmss(layer, tree, index, root, emit)
            index = tree & 511
            tree >>= XMSS_HEIGHT
        require(hmac.compare_digest(root, public_key[N:]), 'restored signer did not reach enrolled root')


def main():
    profile = native_profile()
    print('Testing forward-only signing with ' + profile, flush=True)
    with oqs.Signature(profile) as enrollment:
        public_key = bytes(enrollment.generate_keypair())
        expanded = bytes(enrollment.export_secret_key())
        require(len(expanded) == 4 * N and expanded[2 * N:] == public_key, 'native key layout')
        backup = expanded[:3 * N]
    del expanded
    signer = TreeHasher(backup)
    message = hashlib.sha256(b'Sitoshi SLH-DSA streaming signer fixture').digest()
    writes = 0
    wire_hash = hashlib.sha256()
    with tempfile.TemporaryFile() as staging:
        def emit(element):
            nonlocal writes
            require(len(element) == N, 'writer received an element of unexpected width')
            require(staging.write(element) == N, 'short staging write')
            wire_hash.update(element)
            writes += 1

        started = time.process_time_ns()
        signer.sign(public_key, message, emit)
        signing_ns = time.process_time_ns() - started
        require(staging.tell() == writes * N == SIG_BYTES == 7856, 'signature framing')
        staging.seek(0)
        signature = staging.read()
    require(hashlib.sha256(signature).digest() == wire_hash.digest(), 'staged signature differs')
    with oqs.Signature(profile) as verifier:
        accepted = bool(verifier.verify(message, signature, public_key))
        changed = bytes([message[0] ^ 1]) + message[1:]
        accepted_changed = bool(verifier.verify(changed, signature, public_key))
    require(accepted and not accepted_changed, 'native verification controls')
    print(json.dumps({
        'profile': profile, 'message_hex': message.hex(), 'public_key_hex': public_key.hex(),
        'signature_sha256': wire_hash.hexdigest(), 'signature_B': len(signature),
        'signature_element_writes': writes, 'each_write_B': N, 'backup_B': len(backup),
        'max_pending_entries_in_one_subtree_stack': signer.max_subtree_stack_entries,
        'host_sign_process_ns_including_sink': signing_ns,
        'native_accepts_intended_digest': accepted, 'native_accepts_changed_digest': accepted_changed,
        'scope': 'Fresh disposable enrollment per run. Stack entries count only pending subtree nodes. Host timings include the staged-output callback. Total device RAM, signing side channels, device latency and Bitcoin transaction authorization require separate evidence.'
    }, indent=2))
    print('PASS forward-only signing from backup and independent native verification')


if __name__ == '__main__':
    main()
