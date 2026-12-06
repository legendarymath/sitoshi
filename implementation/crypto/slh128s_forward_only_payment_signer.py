"""Generate pure SLH-DSA-SHA2-128s signatures into a write-only, paged sink.

Research implementation for generated test keys. Python runtime allocations,
secret-dependent work and filesystem behavior are outside the output-page bound.
The stock verifier reads the finished file separately, after signing has returned.
"""

import hashlib
import hmac
import json
import platform
import struct
import sys
import tempfile
import time

import oqs


ALG = 'SLH_DSA_PURE_SHA2_128S'
N = 16
FORS_HEIGHT = 12
FORS_TREES = 14
XMSS_HEIGHT = 9
LAYERS = 7
WOTS_LEN = 35
SIG_BYTES = 7856
PAGE = 128
ADDRESS = struct.Struct('>BQBIII')
WOTS_HASH, WOTS_PK, TREE, FORS_TREE, FORS_ROOTS, WOTS_PRF, FORS_PRF = range(7)


def require(condition, message):
    if not condition:
        raise ValueError(message)


class SignaturePages:
    def __init__(self, output):
        self.output = output
        self.page = bytearray(PAGE)
        self.used = 0
        self.fragments = 0
        self.writes = []

    def put(self, fragment):
        require(len(fragment) == N, 'wrong signature fragment width')
        require(self.fragments < SIG_BYTES // N, 'signature overrun')
        self.page[self.used:self.used + N] = fragment
        self.used += N
        self.fragments += 1
        if self.used == PAGE:
            self.flush()

    def flush(self):
        if self.used:
            count = self.output.write(memoryview(self.page)[:self.used])
            require(count == self.used, 'short staging write')
            self.writes.append(count)
            self.used = 0

    def finish(self):
        require(self.fragments * N == SIG_BYTES, 'incomplete signature')
        self.flush()
        require(self.writes == [PAGE] * (SIG_BYTES // PAGE) + [SIG_BYTES % PAGE],
                'unexpected write boundaries')


class AddressHash:
    def __init__(self, public_seed):
        self.prefix = hashlib.sha256(public_seed + bytes(64 - N))

    def begin(self, layer, tree, kind, keypair=0, height=0, index=0):
        state = self.prefix.copy()
        state.update(ADDRESS.pack(layer, tree, kind, keypair, height, index))
        return state

    def value(self, layer, tree, kind, keypair, height, index, data):
        state = self.begin(layer, tree, kind, keypair, height, index)
        state.update(data)
        return state.digest()[:N]


def open_path(index, height, current, leaf, parent, put):
    # A depth-first sibling subtree keeps one left root per recursion level.
    # Subtree indices are absolute within the addressed tree or FORS forest.
    def subtree(level, pos):
        if level == 0:
            return leaf(pos)
        left = subtree(level - 1, 2 * pos)
        right = subtree(level - 1, 2 * pos + 1)
        return parent(level, pos, left, right)

    for level in range(height):
        pos = index >> level
        sibling = subtree(level, pos ^ 1)
        put(sibling)
        left, right = (sibling, current) if pos & 1 else (current, sibling)
        current = parent(level + 1, pos >> 1, left, right)
    return current


def fors_sign(hashes, secret_seed, tree, keypair, digest, put):
    def secret(pos):
        return hashes.value(0, tree, FORS_PRF, keypair, 0, pos, secret_seed)

    def leaf(pos):
        return hashes.value(0, tree, FORS_TREE, keypair, 0, pos, secret(pos))

    def parent(level, pos, left, right):
        return hashes.value(0, tree, FORS_TREE, keypair, level, pos, left + right)

    packed = int.from_bytes(digest, 'big')
    roots = hashes.begin(0, tree, FORS_ROOTS, keypair)
    mask = (1 << FORS_HEIGHT) - 1
    for number in range(FORS_TREES):
        shift = FORS_HEIGHT * (FORS_TREES - 1 - number)
        pos = (number << FORS_HEIGHT) | ((packed >> shift) & mask)
        selected = secret(pos)
        put(selected)
        current = hashes.value(0, tree, FORS_TREE, keypair, 0, pos, selected)
        roots.update(open_path(pos, FORS_HEIGHT, current, leaf, parent, put))
    return roots.digest()[:N]


def wots_digits(message):
    digits = [digit for b in message for digit in (b >> 4, b & 15)]
    checksum = sum(15 - digit for digit in digits)
    return digits + [(checksum >> shift) & 15 for shift in (8, 4, 0)]


def xmss_sign(hashes, secret_seed, layer, tree, index, message, put):
    def wots_leaf(pos, signing_digits=None):
        public_key = hashes.begin(layer, tree, WOTS_PK, pos)
        for chain in range(WOTS_LEN):
            value = hashes.value(layer, tree, WOTS_PRF, pos, chain, 0, secret_seed)
            selected = signing_digits[chain] if signing_digits is not None else -1
            if selected == 0:
                put(value)
            for step in range(15):
                value = hashes.value(layer, tree, WOTS_HASH, pos, chain, step, value)
                if selected == step + 1:
                    put(value)
            public_key.update(value)
        return public_key.digest()[:N]

    def parent(level, pos, left, right):
        return hashes.value(layer, tree, TREE, 0, level, pos, left + right)

    current = wots_leaf(index, wots_digits(message))
    return open_path(index, XMSS_HEIGHT, current, wots_leaf, parent, put)


def sign_into(secret_key, public_key, payment, sink):
    require(len(secret_key) == 4 * N and len(public_key) == 2 * N,
            'unexpected stock key dimensions')
    secret_seed, prf_seed = secret_key[:N], secret_key[N:2 * N]
    require(secret_key[2 * N:] == public_key, 'expanded key public part differs')
    public_seed = public_key[:N]
    hashes = AddressHash(public_seed)
    # Pure mode, empty context, deterministic opt_rand = PK.seed.
    message = bytes(2) + payment
    rand = hmac.digest(prf_seed, public_seed + message, 'sha256')[:N]
    inner = hashlib.sha256(rand + public_key + message).digest()
    # SHA2-128s needs only counter zero of MGF1 for its 30-byte digest.
    digest = hashlib.sha256(rand + public_seed + inner + bytes(4)).digest()[:30]
    tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
    index_mask = (1 << XMSS_HEIGHT) - 1
    index = int.from_bytes(digest[28:], 'big') & index_mask
    sink.put(rand)
    root = fors_sign(hashes, secret_seed, tree, index, digest[:21], sink.put)
    for layer in range(LAYERS):
        root = xmss_sign(hashes, secret_seed, layer, tree, index, root, sink.put)
        index, tree = tree & index_mask, tree >> XMSS_HEIGHT
    require(hmac.compare_digest(root, public_key[N:]), 'public root mismatch')
    sink.finish()


def exercise(signer, secret_key, public_key, payment):
    # Private temporary storage. Nothing is exported during signature generation.
    with tempfile.TemporaryFile(mode='w+b', buffering=0) as staged:
        sink = SignaturePages(staged)
        start_cpu = time.thread_time_ns()
        start_wall = time.perf_counter_ns()
        sign_into(secret_key, public_key, payment, sink)
        elapsed = time.perf_counter_ns() - start_wall
        cpu = time.thread_time_ns() - start_cpu
        staged.seek(0)
        signature = staged.read(SIG_BYTES + 1)
        require(len(signature) == SIG_BYTES, 'staged file length mismatch')
        verify_start = time.thread_time_ns()
        valid = signer.verify(payment, signature, public_key)
        verify_cpu = time.thread_time_ns() - verify_start
        require(valid, 'stock liboqs rejected staged signature')
        changed = bytes([payment[0] ^ 1]) + payment[1:]
        require(not signer.verify(changed, signature, public_key), 'payment binding failed')
        return {'signature_sha256': hashlib.sha256(signature).hexdigest(),
                'public_key_sha256': hashlib.sha256(public_key).hexdigest(),
                'payment_hex': payment.hex(), 'file_bytes': len(signature),
                'fragments': sink.fragments, 'write_bytes': sink.writes,
                'sign_thread_ns': cpu, 'sign_elapsed_ns': elapsed,
                'stock_verify_thread_ns': verify_cpu}


def main():
    rows = []
    for number in range(2):
        payment = hashlib.sha256(b'Sitoshi forward-output payment fixture' + bytes([number])).digest()
        with oqs.Signature(ALG) as signer:
            public_key = signer.generate_keypair()
            secret_key = signer.export_secret_key()
            first = exercise(signer, secret_key, public_key, payment)
            rows.append(first)
            if number == 0:
                replay = exercise(signer, secret_key, public_key, payment)
                require(first['signature_sha256'] == replay['signature_sha256'],
                        'deterministic replay differs')
                rows.append(replay)
    require(rows[0]['public_key_sha256'] != rows[-1]['public_key_sha256'], 'duplicate keys')
    print(json.dumps({'status': 'PASS', 'algorithm': ALG, 'python': sys.version.split()[0],
                      'machine': platform.machine(), 'liboqs': oqs.oqs_version(),
                      'output_page_bytes': PAGE, 'runs': rows,
                      'scope': 'Host Python reference signer with private file staging. Timings exclude keygen and stock verification. The page bound excludes hash state, subtree roots, the interpreter, OS storage and the separate stock verifier.'}))


if __name__ == '__main__':
    main()
