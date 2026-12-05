"""Replay FIPS 205 SLH-DSA-SHA2-128s verification from a short-read source.

The verifier uses hashlib. liboqs supplies independently generated signatures
and the verification oracle. The buffered control differs only in how it feeds
FORS roots and WOTS+ endpoints to SHA-256. No change to the wire format.
"""

import hashlib
import hmac
import io
import json
import os
import platform
import statistics
import struct
import time
import tracemalloc

import oqs


N = 16
FORS_TREES = 14
FORS_HEIGHT = 12
LAYERS = 7
XMSS_HEIGHT = 9
WOTS_LEN = 35
SIG_BYTES = N * (1 + FORS_TREES * (1 + FORS_HEIGHT) + LAYERS * (WOTS_LEN + XMSS_HEIGHT))
CAT_LIMIT = 520
TYPE_NAMES = ('WOTS_HASH', 'WOTS_PK', 'TREE', 'FORS_TREE', 'FORS_ROOTS')


def require(condition, message):
    if not condition:
        raise AssertionError(message)


class ShortReader:
    def __init__(self, data, fragment):
        self.source = io.BytesIO(data)
        self.fragment = fragment
        self.max_requested = 0
        self.bytes_read = 0

    def read(self, count):
        require(0 < count <= N, 'verifier requested an oversized read')
        self.max_requested = max(self.max_requested, count)
        data = self.source.read(min(count, self.fragment))
        self.bytes_read += len(data)
        return data


def element(source):
    value = source.read(N)
    while len(value) < N:
        more = source.read(N - len(value))
        if not more:
            raise EOFError('incomplete signature element')
        value += more
    return value


class TweakHash:
    def __init__(self, seed, buffered):
        self.prefix = hashlib.sha256(seed + bytes(64 - N))
        self.buffered = buffered
        self.calls = [0] * len(TYPE_NAMES)
        self.max_preimage = [0] * len(TYPE_NAMES)

    def digest(self, layer, tree, kind, keypair, x, y, parts):
        # SHA2 compressed address, FIPS 205 section 11.2.
        address = struct.pack('>BQ BIII', layer, tree, kind, keypair, x, y)
        state = self.prefix.copy()
        state.update(address)
        length = 64 + len(address)
        if self.buffered and kind in (1, 4):
            parts = (b''.join(parts),)
        for part in parts:
            state.update(part)
            length += len(part)
        self.calls[kind] += 1
        self.max_preimage[kind] = max(length, self.max_preimage[kind])
        return state.digest()[:N]


def message_indices(randomizer, pk, message, context):
    framed = b'\x00' + bytes([len(context)]) + context + message
    inner = hashlib.sha256(randomizer + pk + framed).digest()
    # m = 30, so MGF1 needs only its counter-zero SHA-256 block.
    digest = hashlib.sha256(randomizer + pk[:N] + inner + bytes(4)).digest()[:30]
    forest = int.from_bytes(digest[:21], 'big')
    indices = [(forest >> ((FORS_TREES - 1 - i) * FORS_HEIGHT)) & 4095 for i in range(FORS_TREES)]
    tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(digest[28:30], 'big') & 511
    return indices, tree, leaf


def ascend(source, hashes, layer, tree, kind, keypair, index, height, node):
    for level in range(1, height + 1):
        sibling = element(source)
        children = (sibling, node) if index & 1 else (node, sibling)
        index >>= 1
        node = hashes.digest(layer, tree, kind, keypair, level, index, children)
    return node


def forest_roots(source, hashes, tree, leaf, indices):
    for number, selected in enumerate(indices):
        index = (number << FORS_HEIGHT) + selected
        secret = element(source)
        node = hashes.digest(0, tree, 3, leaf, 0, index, (secret,))
        yield ascend(source, hashes, 0, tree, 3, leaf, index, FORS_HEIGHT, node)


def wots_endpoints(source, hashes, layer, tree, leaf, message):
    digits = [digit for byte in message for digit in (byte >> 4, byte & 15)]
    checksum = sum(15 - digit for digit in digits)
    digits.extend(((checksum >> 8) & 15, (checksum >> 4) & 15, checksum & 15))
    for chain, start in enumerate(digits):
        value = element(source)
        for step in range(start, 15):
            value = hashes.digest(layer, tree, 0, leaf, chain, step, (value,))
        yield value


def verify(source, pk, message, context=b'', buffered=False):
    if len(pk) != 2 * N or len(context) > 255:
        return False, None
    hashes = TweakHash(pk[:N], buffered)
    try:
        indices, tree, leaf = message_indices(element(source), pk, message, context)
        roots = forest_roots(source, hashes, tree, leaf, indices)
        node = hashes.digest(0, tree, 4, leaf, 0, 0, roots)
        for layer in range(LAYERS):
            endpoints = wots_endpoints(source, hashes, layer, tree, leaf, node)
            node = hashes.digest(layer, tree, 1, leaf, 0, 0, endpoints)
            node = ascend(source, hashes, layer, tree, 2, 0, leaf, XMSS_HEIGHT, node)
            leaf, tree = tree & 511, tree >> XMSS_HEIGHT
    except EOFError:
        return False, hashes
    return not source.read(1) and hmac.compare_digest(node, pk[N:]), hashes


def algorithm():
    allowed = {'slhdsapuresha2128s', 'slhdsasha2128s'}
    matches = [name for name in oqs.get_enabled_sig_mechanisms()
               if ''.join(c for c in name.lower() if c.isalnum()) in allowed]
    require(bool(matches), 'pure SLH-DSA-SHA2-128s missing from liboqs')
    return sorted(matches)[0]


def flip(data, offset):
    return data[:offset] + bytes([data[offset] ^ 1]) + data[offset + 1:]


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    name = algorithm()
    measurements = {key: {'cpu_ns': [], 'peak': []} for key in ('streamed', 'buffered')}
    native_times = []
    controls = []
    fixtures = []
    high_water = [0] * len(TYPE_NAMES)
    fors_start = N
    wots_start = N * (1 + FORS_TREES * (1 + FORS_HEIGHT))
    with oqs.Signature(name) as signer:
        pk = signer.generate_keypair()
        for case in range(3):
            message = hashlib.sha256(b'Sitoshi/SLH/stream/' + bytes([case])).digest()
            signature = signer.sign(message)
            require(len(signature) == SIG_BYTES == 7856 and len(pk) == 32, 'unexpected wire format')
            fixtures.append(hashlib.sha256(pk + message + signature).hexdigest())
            for _ in range(5):
                start = time.thread_time_ns()
                valid = signer.verify(message, signature, pk)
                native_times.append(time.thread_time_ns() - start)
                require(valid, 'liboqs rejected genuine signature')
            for fragment in (1, 7, 16):
                reader = ShortReader(signature, fragment)
                valid, hashes = verify(reader, pk, message)
                require(valid and reader.bytes_read == SIG_BYTES and reader.max_requested == N, 'streaming verification failed')
                require(hashes.calls[1] == LAYERS and hashes.calls[4] == 1, 'wrong number of endpoint compressions')
                high_water = [max(old, observed) for old, observed in zip(high_water, hashes.max_preimage)]
            for repeat in range(4):
                for buffered in ((False, True) if (case + repeat) % 2 == 0 else (True, False)):
                    row = measurements['buffered' if buffered else 'streamed']
                    reader = ShortReader(signature, N)
                    start = time.thread_time_ns()
                    valid, _ = verify(reader, pk, message, buffered=buffered)
                    row['cpu_ns'].append(time.thread_time_ns() - start)
                    require(valid, 'timed verification failed')
                    reader = ShortReader(signature, N)
                    tracemalloc.start()
                    try:
                        valid, _ = verify(reader, pk, message, buffered=buffered)
                        row['peak'].append(tracemalloc.get_traced_memory()[1])
                    finally:
                        tracemalloc.stop()
                    require(valid, 'allocation replay failed')
            if case == 0:
                offsets = {'randomizer': 0, 'fors_secret': fors_start, 'fors_path': fors_start + N,
                           'wots_chain': wots_start, 'xmss_path': wots_start + N * WOTS_LEN,
                           'final_path': SIG_BYTES - 1}
                for label, offset in offsets.items():
                    changed = flip(signature, offset)
                    require(not signer.verify(message, changed, pk), 'oracle accepted ' + label)
                    require(not verify(ShortReader(changed, 7), pk, message)[0], 'stream accepted ' + label)
                    controls.append(label)
                for label, data, key, msg, ctx in (
                    ('short', signature[:-1], pk, message, b''), ('trailing', signature + b'\x00', pk, message, b''),
                    ('wrong_root', signature, flip(pk, N), message, b''), ('wrong_seed', signature, flip(pk, 0), message, b''),
                    ('wrong_context', signature, pk, message, b'x'), ('wrong_message', signature, pk, flip(message, 0), b'')):
                    require(not verify(ShortReader(data, 7), key, msg, ctx)[0], 'stream accepted ' + label)
                    controls.append(label)
    require(high_water[1] == 64 + 22 + WOTS_LEN * N and high_water[4] == 64 + 22 + FORS_TREES * N, 'preimage accounting mismatch')
    over = [key for key, size in zip(TYPE_NAMES, high_water) if size > CAT_LIMIT]
    require(over == ['WOTS_PK'], 'unexpected direct CAT boundary among tweak hashes')
    print(json.dumps({'status': 'PASS', 'algorithm': name, 'liboqs': oqs.oqs_version(), 'cpu': cpu,
        'machine': platform.machine(), 'signature_bytes': SIG_BYTES, 'signature_read_request_max_bytes': N,
        'fragment_sizes_tested': [1, 7, 16], 'fixture_hashes': fixtures, 'rejection_controls': controls,
        'tweak_hash_max_preimage_bytes': dict(zip(TYPE_NAMES, high_water)), 'over_520': over,
        'wots_endpoint_bytes_alone': WOTS_LEN * N, 'liboqs_median_verify_thread_ns': statistics.median(native_times),
        'python_verify': {label: {'median_thread_ns': statistics.median(row['cpu_ns']),
            'median_python_peak_bytes': statistics.median(row['peak']), 'timing_samples': len(row['cpu_ns'])}
            for label, row in measurements.items()},
        'scope': 'Pure empty-context verification. Allocation tracing excludes the existing wire fixture, reader and native allocations. Timing includes Python instrumentation. OP_CAT comparison covers direct single-item SHA-256 of the five tweak-hash address types. Physical signer RAM, signing latency, leakage and transaction digest binding are unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
