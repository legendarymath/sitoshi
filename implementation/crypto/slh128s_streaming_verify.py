"""Forward-only verifier for a length-delimited, pure SLH-DSA-SHA2-128s signature.

The caller supplies one decoded signature-field length, a 32-byte public key and
one message. The FIPS 205 context is empty. The native test fixture owns the
full signature. The independent verifier receives only a forward reader.
"""
import hashlib
import hmac
import io
import json
import struct
import time
import tracemalloc

import oqs


N = 16
FORS_HEIGHT = 12
FORS_TREES = 14
XMSS_HEIGHT = 9
LAYERS = 7
WOTS_LEN = 35
SIGNATURE_BYTES = N * (1 + FORS_TREES * (1 + FORS_HEIGHT) + LAYERS * (WOTS_LEN + XMSS_HEIGHT))
NEXT_FIELD = b'\x03abc'


class FramingError(ValueError):
    pass


def node_from(source):
    node = bytearray()
    while len(node) < N:
        remaining = N - len(node)
        part = source.read(remaining)
        if not part:
            raise EOFError('signature ended inside a hash node')
        if len(part) > remaining:
            raise FramingError('reader returned more bytes than requested')
        node.extend(part)
    return bytes(node)


def prefix(seed_hash, layer, tree, kind, keypair, first=0, second=0):
    # SHA2 compressed address: layer, tree, type, and three 32-bit words.
    digest = seed_hash.copy()
    digest.update(struct.pack('>BQBIII', layer, tree, kind, keypair, first, second))
    return digest


def tweak(seed_hash, layer, tree, kind, keypair, first, second, data):
    digest = prefix(seed_hash, layer, tree, kind, keypair, first, second)
    digest.update(data)
    return digest.digest()[:N]


def ascend(source, node, index, height, seed_hash, layer, tree, kind, keypair):
    for level in range(1, height + 1):
        sibling = node_from(source)
        children = sibling + node if index & 1 else node + sibling
        index >>= 1
        node = tweak(seed_hash, layer, tree, kind, keypair, level, index, children)
    return node


def fors_root(source, seed_hash, tree, leaf, indices):
    roots = prefix(seed_hash, 0, tree, 4, leaf)
    for number in range(FORS_TREES):
        shift = FORS_HEIGHT * (FORS_TREES - 1 - number)
        local = (indices >> shift) & ((1 << FORS_HEIGHT) - 1)
        index = (number << FORS_HEIGHT) + local
        node = tweak(seed_hash, 0, tree, 3, leaf, 0, index, node_from(source))
        roots.update(ascend(source, node, index, FORS_HEIGHT, seed_hash, 0, tree, 3, leaf))
    return roots.digest()[:N]


def wots_leaf(source, seed_hash, layer, tree, leaf, message_node):
    digits = []
    for val in message_node:
        digits.extend((val >> 4, val & 15))
    checksum = sum(15 - digit for digit in digits)
    digits.extend((checksum >> 8, (checksum >> 4) & 15, checksum & 15))
    endpoints = prefix(seed_hash, layer, tree, 1, leaf)
    for chain, start in enumerate(digits):
        node = node_from(source)
        for step in range(start, 15):
            node = tweak(seed_hash, layer, tree, 0, leaf, chain, step, node)
        endpoints.update(node)
    return endpoints.digest()[:N]


def verify_frame(source, declared_length, public_key, message):
    if declared_length != SIGNATURE_BYTES:
        raise FramingError('wrong SHA2-128s signature-field length')
    if len(public_key) != 2 * N:
        raise ValueError('wrong SHA2-128s public-key length')
    seed, expected_root = public_key[:N], public_key[N:]
    randomizer = node_from(source)
    inner = hashlib.sha256(randomizer + public_key + b'\x00\x00')
    inner.update(message)
    # H_msg needs 30 bytes here, so MGF1 uses exactly its first counter.
    expanded = hashlib.sha256(randomizer + seed + inner.digest() + bytes(4)).digest()[:30]
    indices = int.from_bytes(expanded[:21], 'big')
    tree = int.from_bytes(expanded[21:28], 'big') & ((1 << 54) - 1)
    leaf_mask = (1 << XMSS_HEIGHT) - 1
    leaf = int.from_bytes(expanded[28:], 'big') & leaf_mask
    seed_hash = hashlib.sha256(seed.ljust(64, b'\x00'))
    node = fors_root(source, seed_hash, tree, leaf, indices)
    for layer in range(LAYERS):
        node = wots_leaf(source, seed_hash, layer, tree, leaf, node)
        node = ascend(source, node, leaf, XMSS_HEIGHT, seed_hash, layer, tree, 2, 0)
        leaf = tree & leaf_mask
        tree >>= XMSS_HEIGHT
    return hmac.compare_digest(node, expected_root)


class FragmentedInput:
    def __init__(self, data, limit):
        self.storage = io.BytesIO(data)
        self.limit = limit
        self.largest_request = 0
        self.calls = 0

    def read(self, size):
        if not 0 < size <= N:
            raise AssertionError(f'out-of-contract read size {size}')
        self.largest_request = max(size, self.largest_request)
        self.calls += 1
        return self.storage.read(min(size, self.limit))


def check(condition, reason):
    if not condition:
        raise AssertionError(reason)


def check_stream(signature, public_key, message, expected, limit):
    source = FragmentedInput(signature + NEXT_FIELD, limit)
    start = time.process_time_ns()
    got = verify_frame(source, len(signature), public_key, message)
    elapsed = time.process_time_ns() - start
    consumed = source.storage.tell()
    check(got == expected, 'streaming and expected verdicts disagree')
    check(consumed == len(signature), 'wrong signature boundary')
    check(source.storage.read() == NEXT_FIELD, 'next serialized field changed')
    return {'accepted': got, 'delivery_limit_B': limit, 'signature_B_consumed': consumed,
            'largest_read_request_B': source.largest_request, 'read_calls': source.calls,
            'host_python_verify_cpu_ns': elapsed}


def check_framing(signature, public_key, message):
    results = {}
    for delta in (-1, 1):
        source = FragmentedInput(signature + NEXT_FIELD, 7)
        try:
            verify_frame(source, len(signature) + delta, public_key, message)
        except FramingError:
            check(source.calls == 0, 'bad declared width consumed input')
            results[f'declared_delta_{delta}_bytes_read'] = source.storage.tell()
        else:
            raise AssertionError('accepted wrong declared width')
    source = FragmentedInput(signature[:-1], 7)
    try:
        verify_frame(source, len(signature), public_key, message)
    except EOFError:
        results['truncated_transport_detected'] = True
    else:
        raise AssertionError('missed truncated transport')
    return results


def main():
    aliases = {'slhdsapuresha2128s', 'slhdsasha2128s'}
    matches = [name for name in oqs.get_enabled_sig_mechanisms()
               if ''.join(ch for ch in name.lower() if ch.isalnum()) in aliases]
    check(bool(matches), 'FIPS 205 pure SHA2-128s backend required')
    backend = sorted(matches)[0]
    message = hashlib.sha256(b'Sitoshi forward-reader enrollment fixture').digest()
    other = bytes([message[0] ^ 1]) + message[1:]
    with oqs.Signature(backend) as signer:
        public_key = signer.generate_keypair()
        signature = signer.sign(message)
        check(len(signature) == SIGNATURE_BYTES, 'native signature width mismatch')
        mutated = signature[:-1] + bytes([signature[-1] ^ 1])
        native = [bool(signer.verify(m, s, public_key)) for m, s in
                  ((message, signature), (other, signature), (message, mutated))]
    check(native == [True, False, False], 'native verification controls failed')
    rows = [check_stream(signature, public_key, message, native[0], limit) for limit in (1, 7, 64)]
    wrong_message = check_stream(signature, public_key, other, native[1], 7)
    changed_path = check_stream(mutated, public_key, message, native[2], 7)
    framing = check_framing(signature, public_key, message)
    source = FragmentedInput(signature + NEXT_FIELD, 7)
    tracemalloc.start()
    try:
        check(verify_frame(source, len(signature), public_key, message), 'heap sample verification failed')
        _, peak = tracemalloc.get_traced_memory()
    finally:
        tracemalloc.stop()
    print(json.dumps({'backend': backend, 'public_key_B': len(public_key),
                      'signature_B': len(signature), 'native_accepts': native, 'valid_streams': rows,
                      'wrong_message': wrong_message, 'changed_top_path': changed_path,
                      'framing': framing, 'traced_python_peak_B_fixture_preallocated': peak,
                      'scope': 'Pure SHA2-128s with empty context. Read size measures transport. The heap sample excludes the preallocated fixture, native allocations and device stack. Signing used host liboqs. No Bitcoin script execution or hardware wallet was measured.'}, indent=2))
    print('PASS forward-only SLH verification, native agreement and exact field consumption')


if __name__ == '__main__':
    main()
