"""Cross-check ML-DSA-44 seed backups by direct polynomial evaluation.

All seeds and messages are public fixtures. Run as a standalone process because
liboqs exposes its randomness provider as process-global state.
"""
import ctypes
import hashlib
import json
import os
import sys
import time
from pathlib import Path


Q = 8380417
N = 256
K = 4
L = 4
D = 13
ALG = 'ML-DSA-44'


def shake_bytes(xof):
    # hashlib returns a prefix on each digest call. Consume each byte only once.
    begin = 0
    end = 512
    while True:
        yield from xof.digest(end)[begin:]
        begin, end = end, 2 * end


def matrix_entry(rho, row, column):
    stream = shake_bytes(hashlib.shake_128(rho + bytes([column, row])))
    values = []
    while len(values) < N:
        word = next(stream) | (next(stream) << 8) | ((next(stream) & 127) << 16)
        if word < Q:
            values.append(word)
    return values


def short_poly(mask_seed, index):
    stream = shake_bytes(hashlib.shake_256(mask_seed + index.to_bytes(2, 'little')))
    values = []
    for byte in stream:
        for nibble in (byte & 15, byte >> 4):
            if nibble < 15:
                values.append(2 - nibble % 5)
                if len(values) == N:
                    return values


def pack_poly(values, bits):
    if len(values) != N:
        raise ValueError('polynomial length')
    word = 0
    for index, value in enumerate(values):
        if not 0 <= value < 1 << bits:
            raise ValueError('coefficient outside packed range')
        word |= value << (bits * index)
    return word.to_bytes(N * bits // 8, 'little')


def ring_tables():
    # Ahat is sampled in bit-reversed evaluation order. Direct interpolation
    # provides an oracle independent of liboqs's butterfly and Montgomery code.
    roots = []
    for index in range(N):
        reverse = int(format(index, '08b')[::-1], 2)
        roots.append(pow(1753, 2 * reverse + 1, Q))
    if len(set(roots)) != N or any(pow(root, N, Q) != Q - 1 for root in roots):
        raise ValueError('invalid roots of X^256 + 1')
    inv_n = pow(N, -1, Q)
    interpolate = [tuple(inv_n * pow(root, (-degree) % (2 * N), Q) % Q
                         for root in roots) for degree in range(N)]
    return roots, interpolate


def evaluate(poly, root):
    value = 0
    for coefficient in reversed(poly):
        value = (value * root + coefficient) % Q
    return value


def restore(seed, roots, interpolate):
    material = hashlib.shake_256(seed + bytes([K, L])).digest(128)
    rho, mask_seed, signing_seed = material[:32], material[32:96], material[96:]
    s1 = [short_poly(mask_seed, i) for i in range(L)]
    s2 = [short_poly(mask_seed, L + i) for i in range(K)]
    s1_hat = [[evaluate(poly, root) for root in roots] for poly in s1]
    public_parts = [rho]
    low_parts = []
    for row in range(K):
        product = [0] * N
        for col in range(L):
            entry = matrix_entry(rho, row, col)
            for i in range(N):
                product[i] += entry[i] * s1_hat[col][i]
        product = [v % Q for v in product]
        high, low = [], []
        for i, weights in enumerate(interpolate):
            value = (sum(a * b for a, b in zip(weights, product)) + s2[row][i]) % Q
            upper = (value + (1 << (D - 1)) - 1) >> D
            lower = value - (upper << D)
            high.append(upper)
            low.append((1 << (D - 1)) - lower)
        public_parts.append(pack_poly(high, 10))
        low_parts.append(pack_poly(low, D))
    pk = b''.join(public_parts)
    short_parts = [pack_poly([2 - x for x in poly], 3) for poly in s1 + s2]
    sk = b''.join([rho, signing_seed, hashlib.shake_256(pk).digest(64)] + short_parts + low_parts)
    return pk, sk


def loaded_oqs():
    # Select the library already loaded by the binding. A separately resolved
    # soname could change a different copy's process-global RNG provider.
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and Path(fields[5]).name.split('.so')[0] == 'liboqs':
            paths.add(fields[5])
    if len(paths) != 1:
        raise RuntimeError(f'expected one mapped liboqs, found {sorted(paths)}')
    path = paths.pop()
    return ctypes.CDLL(path), path


RandomCallback = ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_size_t)


def stock_keypair(signer, lib, seed):
    requests = []

    @RandomCallback
    def supply(dst, count):
        requests.append(count)
        # An unexpected request gets valid bytes and makes the fixture fail.
        data = seed if requests == [len(seed)] else os.urandom(count)
        ctypes.memmove(dst, data, count)

    lib.OQS_randombytes_custom_algorithm(supply)
    try:
        start = time.process_time_ns()
        pk = signer.generate_keypair()
        elapsed = time.process_time_ns() - start
    finally:
        if lib.OQS_randombytes_switch_algorithm(b'system') != 0:
            raise RuntimeError('failed to restore system RNG')
    if requests != [32]:
        raise ValueError(f'unexpected key-generation RNG requests {requests}')
    return pk, signer.export_secret_key(), elapsed


def run():
    import oqs
    lib, path = loaded_oqs()
    lib.OQS_randombytes_custom_algorithm.argtypes = [RandomCallback]
    lib.OQS_randombytes_custom_algorithm.restype = None
    lib.OQS_randombytes_switch_algorithm.argtypes = [ctypes.c_char_p]
    lib.OQS_randombytes_switch_algorithm.restype = ctypes.c_int
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = ctypes.c_char_p
    roots, interpolate = ring_tables()
    seeds = [bytes(32), bytes(range(32))] + [hashlib.sha256(b'Sitoshi/ML-DSA-44/restore/' + bytes([i])).digest() for i in (2, 3)]
    rows = []
    for index, seed in enumerate(seeds):
        message = hashlib.sha256(b'Sitoshi/payment-fixture/' + bytes([index])).digest()
        other_message = bytes([message[0] ^ 1]) + message[1:]
        rebuilt_pk, rebuilt_sk = restore(seed, roots, interpolate)
        with oqs.Signature(ALG) as stock:
            pk, sk, keygen_ns = stock_keypair(stock, lib, seed)
            if (len(pk), len(sk)) != (1312, 2560):
                raise ValueError(f'fixture {index}: unexpected stock key sizes')
            if rebuilt_pk != pk:
                raise ValueError(f'fixture {index}: receiving key mismatch')
            if rebuilt_sk != sk:
                raise ValueError(f'fixture {index}: expanded signing key mismatch')
            with oqs.Signature(ALG, secret_key=rebuilt_sk) as recovered:
                signature = recovered.sign(message)
            if len(signature) != 2420 or not stock.verify(message, signature, pk):
                raise ValueError(f'fixture {index}: restored payment failed verification')
            if stock.verify(other_message, signature, pk):
                raise ValueError(f'fixture {index}: altered payment verified')
        rows.append({'fixture': index, 'public_key_sha256': hashlib.sha256(pk).hexdigest(),
                     'seed_bytes': len(seed), 'public_key_bytes': len(pk), 'expanded_key_bytes': len(sk),
                     'signature_bytes': len(signature), 'stock_keygen_with_callback_cpu_ns': keygen_ns})
    if len({row['public_key_sha256'] for row in rows}) != len(seeds):
        raise ValueError('receiving keys repeated across distinct fixture seeds')
    return {'status': 'PASS', 'scheme': ALG, 'liboqs_version': lib.OQS_version().decode(),
            'library_sha256': hashlib.sha256(Path(path).read_bytes()).hexdigest(), 'rows': rows,
            'scope': 'Public seeds, empty signing context, synthetic payment digests. The timer includes the native keygen call, Python binding and seed callback on this host. The comparison covers raw key material. Wallet metadata, device latency and physical leakage require separate measurements.'}


if __name__ == '__main__':
    sys.stdout.flush()
    with os.fdopen(os.dup(1), 'w') as report:
        os.dup2(2, 1)
        print(json.dumps(run(), sort_keys=True), file=report, flush=True)
