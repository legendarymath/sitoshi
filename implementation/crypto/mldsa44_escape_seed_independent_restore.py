"""Independent ML-DSA-44 seed restore. All fixtures are public test keys.

Run as a standalone process. The native RNG hook supplies a fixed seed only
inside reference key generation. Signing runs with the system RNG restored.
The Python implementation is a compatibility oracle for public fixtures.
"""
import ctypes as ct
import ctypes.util
import hashlib
import importlib
import json
import time

import oqs


ALG = 'ML-DSA-44'
Q = 8380417
N = 256
K = L = 4
D = 13


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def xof_groups(xof, width):
    """Read contiguous groups, including across SHAKE prefix extensions."""
    end = 256 * width
    pos = 0
    while True:
        prefix = xof.digest(end)
        while pos + width <= end:
            item = prefix[pos:pos + width]
            pos += width
            yield item
        end *= 2


def matrix_entry(rho, row, col):
    result = []
    for group in xof_groups(hashlib.shake_128(rho + bytes((col, row))), 3):
        value = int.from_bytes(group, 'little') & 0x7fffff
        if value < Q:
            result.append(value)
            if len(result) == N:
                return result


def short_poly(rho_prime, nonce):
    result = []
    stream = hashlib.shake_256(rho_prime + nonce.to_bytes(2, 'little'))
    for group in xof_groups(stream, 1):
        for digit in (group[0] & 15, group[0] >> 4):
            if digit < 15:
                result.append(2 - digit % 5)
                if len(result) == N:
                    return result


def evaluation_tables():
    # Direct evaluation at the odd powers of 1753, in bit-reversed order.
    # This deliberately uses a different algorithm from native NTT butterflies.
    roots = [pow(1753, 2 * int(format(i, '08b')[::-1], 2) + 1, Q) for i in range(N)]
    require(len(set(roots)) == N and all(pow(r, N, Q) == Q - 1 for r in roots),
            'incorrect negacyclic evaluation roots')
    forward = [[pow(r, j, Q) for j in range(N)] for r in roots]
    inv_n = pow(N, -1, Q)
    inverse = [[inv_n * pow(r, -j, Q) % Q for r in roots] for j in range(N)]
    return forward, inverse


def transform(table, coefficients):
    return [sum(a * b for a, b in zip(row, coefficients, strict=True)) % Q for row in table]


def pack_poly(values, width):
    require(len(values) == N and all(0 <= v < 1 << width for v in values), 'packing range')
    bits = sum(v << (width * i) for i, v in enumerate(values))
    return bits.to_bytes(N * width // 8, 'little')


def restore(seed, tables):
    require(len(seed) == 32, 'expected a 32-byte ML-DSA key-generation seed')
    forward, inverse = tables
    expanded = hashlib.shake_256(seed + bytes((K, L))).digest(128)
    rho, rho_prime, key = expanded[:32], expanded[32:96], expanded[96:]
    small = [short_poly(rho_prime, i) for i in range(L + K)]
    s1_hat = [transform(forward, p) for p in small[:L]]
    high_fields, low_fields = [], []
    for row in range(K):
        product = [0] * N
        for col, secret in enumerate(s1_hat):
            coeff = matrix_entry(rho, row, col)
            for i in range(N):
                product[i] += coeff[i] * secret[i]
        t = [(a + b) % Q for a, b in zip(transform(inverse, product), small[L + row], strict=True)]
        high = [(v + (1 << (D - 1)) - 1) >> D for v in t]
        low = [v - (h << D) for v, h in zip(t, high, strict=True)]
        high_fields.append(pack_poly(high, 10))
        low_fields.append(pack_poly([(1 << (D - 1)) - v for v in low], D))
    pk = rho + b''.join(high_fields)
    tr = hashlib.shake_256(pk).digest(64)
    short_fields = b''.join(pack_poly([2 - v for v in poly], 3) for poly in small)
    sk = rho + key + tr + short_fields + b''.join(low_fields)
    require((len(pk), len(sk)) == (1312, 2560), 'ML-DSA-44 key framing')
    return pk, sk


def native_library():
    binding = importlib.import_module('oqs.oqs')
    native = getattr(binding, 'native', None)
    if callable(native):
        return native()
    loaded = getattr(binding, '_liboqs', None)
    if isinstance(loaded, ct.CDLL):
        return loaded
    return ct.CDLL(ctypes.util.find_library('oqs') or 'liboqs.so')


RANDOM_CALLBACK = ct.CFUNCTYPE(None, ct.c_void_p, ct.c_size_t)


def native_reference(lib, seed):
    used = 0
    overrun = False

    @RANDOM_CALLBACK
    def fill(dst, count):
        nonlocal used, overrun
        if used + count > len(seed):
            overrun = True
            ct.memset(dst, 0, count)
        else:
            ct.memmove(dst, seed[used:used + count], count)
        used += count

    with oqs.Signature(ALG) as signer:
        lib.OQS_randombytes_custom_algorithm(fill)
        try:
            pk = signer.generate_keypair()
            sk = signer.export_secret_key()
        finally:
            require(lib.OQS_randombytes_switch_algorithm(b'system') == 0, 'restore system RNG')
    require(not overrun and used == len(seed), 'native keygen entropy interface differed')
    return bytes(pk), bytes(sk)


def main():
    lib = native_library()
    lib.OQS_randombytes_custom_algorithm.argtypes = [RANDOM_CALLBACK]
    lib.OQS_randombytes_custom_algorithm.restype = None
    lib.OQS_randombytes_switch_algorithm.argtypes = [ct.c_char_p]
    lib.OQS_randombytes_switch_algorithm.restype = ct.c_int
    tables = evaluation_tables()
    seeds = [bytes(32), bytes(range(32))]
    seeds.extend(hashlib.sha256(b'Sitoshi/ML-DSA-44/public-restore-fixture/' + bytes([i])).digest()
                 for i in range(6))
    references = [native_reference(lib, seed) for seed in seeds]
    pins = [hashlib.sha256(pk).digest() for pk, _ in references]
    require(len(set(pins)) == len(seeds), 'duplicate reference pins')
    rows = []
    for slot, seed in enumerate(seeds):
        start = time.thread_time_ns()
        pk, sk = restore(seed, tables)
        restore_ns = time.thread_time_ns() - start
        original_pk, original_sk = references[slot]
        require(pk == original_pk, f'public key mismatch at slot {slot}')
        require(sk == original_sk, f'secret key mismatch at slot {slot}')
        pin = hashlib.sha256(pk).digest()
        next_slot = (slot + 1) % len(seeds)
        require(pin == pins[slot] and pin != pins[next_slot], f'wrong receive slot {slot}')
        msg = hashlib.sha256(b'Sitoshi/public-restore/payment/' + bytes([slot])).digest()
        with oqs.Signature(ALG, secret_key=sk) as imported:
            signature = imported.sign(msg)
        with oqs.Signature(ALG) as verifier:
            require(len(signature) == 2420 and verifier.verify(msg, signature, original_pk),
                    f'original key rejected restored payment at slot {slot}')
            require(not verifier.verify(msg, signature, references[next_slot][0]), 'wrong key accepted')
            require(not verifier.verify(msg[:-1] + bytes([msg[-1] ^ 1]), signature, original_pk),
                    'changed payment accepted')
        rows.append({'fixture': slot, 'public_key_sha256': pin.hex(),
                     'python_reconstruction_thread_ns': restore_ns})
    lib.OQS_version.restype = ct.c_char_p
    print(json.dumps({'status': 'PASS', 'algorithm': ALG, 'liboqs': lib.OQS_version().decode(),
                      'seed_B': 32, 'matched_pk_B_each': 1312, 'matched_sk_B_each': 2560,
                      'payments_verified': len(rows), 'wrong_key_rejections': len(rows),
                      'changed_payment_rejections': len(rows), 'fixtures': rows,
                      'scope': 'Starts at the algorithm seed. Wallet seed derivation, authentic pin storage, funded-output discovery and physical signer behavior are outside this test. Signing and verification both use liboqs.'}, sort_keys=True))


if __name__ == '__main__':
    main()
