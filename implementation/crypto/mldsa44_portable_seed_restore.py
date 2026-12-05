"""Compare ML-DSA-44 seed expansion with liboqs enrollment.

Public fixtures only. The direct polynomial transforms make this a readable,
variable-time test oracle. Run as a standalone process because the liboqs RNG
selection is process-wide. No wallet secrets or external downloads are needed.
"""

import ctypes as ct
import hashlib
import importlib
import itertools
import json
import platform
import time
from pathlib import Path

import oqs


PROFILE = 'ML-DSA-44'
Q = 8380417
N = 256
ROWS = 4
COLS = 4
D = 13
ETA = 2
WIDTHS = (1312, 2560, 2420)


def require(condition, message):
    if not condition:
        raise ValueError(message)


# The NTT stores evaluations at the odd powers of 1753 in bit-reversed order.
# Evaluate and interpolate directly to avoid sharing a butterfly implementation
# or a twiddle-factor table with the C backend under comparison.
POINTS = tuple(pow(1753, 2 * int(f'{i:08b}'[::-1], 2) + 1, Q) for i in range(N))
INV_POINTS = tuple(pow(point, -1, Q) for point in POINTS)
INV_N = pow(N, -1, Q)


def forward(poly):
    result = []
    for point in POINTS:
        value = 0
        for coefficient in reversed(poly):
            value = (value * point + coefficient) % Q
        result.append(value)
    return result


def inverse(values):
    coefficients = [0] * N
    for value, step in zip(values, INV_POINTS):
        term = value
        for j in range(N):
            coefficients[j] += term
            term = term * step % Q
    return [x * INV_N % Q for x in coefficients]


def xof_bytes(shake):
    consumed = 0
    end = 256
    while True:
        yield from shake.digest(end)[consumed:]
        consumed, end = end, end * 2


def matrix_entry(rho, row, column):
    stream = xof_bytes(hashlib.shake_128(rho + bytes([column, row])))
    values = []
    while len(values) < N:
        word = int.from_bytes(bytes(itertools.islice(stream, 3)), 'little') & 0x7fffff
        if word < Q:
            values.append(word)
    return values


def small_poly(rho_prime, nonce):
    stream = xof_bytes(hashlib.shake_256(rho_prime + nonce.to_bytes(2, 'little')))
    values = []
    for byte in stream:
        for nibble in (byte & 15, byte >> 4):
            if nibble < 15:
                values.append(ETA - nibble % 5)
                if len(values) == N:
                    return values


def pack_poly(values, bits):
    require(len(values) == N and all(0 <= x < 1 << bits for x in values), 'invalid packing input')
    word = sum(x << (bits * i) for i, x in enumerate(values))
    return word.to_bytes(N * bits // 8, 'little')


def restore(seed):
    require(len(seed) == 32, 'ML-DSA key-generation seed must occupy 32 bytes')
    expanded = hashlib.shake_256(seed + bytes([ROWS, COLS])).digest(128)
    rho, rho_prime, key = expanded[:32], expanded[32:96], expanded[96:]
    s1 = [small_poly(rho_prime, j) for j in range(COLS)]
    s2 = [small_poly(rho_prime, COLS + i) for i in range(ROWS)]
    s1_hat = [forward(poly) for poly in s1]
    high_parts = []
    low_parts = []
    for i in range(ROWS):
        acc = [0] * N
        for j in range(COLS):
            entry = matrix_entry(rho, i, j)
            acc = [(a + m * s) % Q for a, m, s in zip(acc, entry, s1_hat[j])]
        t = [(a + e) % Q for a, e in zip(inverse(acc), s2[i])]
        high = [(x + (1 << (D - 1)) - 1) >> D for x in t]
        low = [x - (h << D) for x, h in zip(t, high)]
        high_parts.append(pack_poly(high, 10))
        low_parts.append(pack_poly([(1 << (D - 1)) - x for x in low], D))
    pk = rho + b''.join(high_parts)
    tr = hashlib.shake_256(pk).digest(64)
    small_parts = [pack_poly([ETA - x for x in poly], 3) for poly in s1 + s2]
    sk = rho + key + tr + b''.join(small_parts) + b''.join(low_parts)
    require((len(pk), len(sk)) == WIDTHS[:2], 'reference key encoding width')
    return pk, sk


def native_library():
    binding = importlib.import_module('oqs.oqs')
    lib = getattr(binding, '_liboqs', None)
    if lib is None:
        lib = binding.native()
    return lib


RngCallback = ct.CFUNCTYPE(None, ct.POINTER(ct.c_uint8), ct.c_size_t)


def enroll(lib, seed):
    calls = []

    @RngCallback
    def fixture_rng(destination, size):
        calls.append(size)
        if size == len(seed):
            ct.memmove(destination, seed, size)
        else:
            ct.memset(destination, 0, size)

    # Use a fixed RNG only for enrollment. All signatures use the system RNG.
    with oqs.Signature(PROFILE) as signer:
        lib.OQS_randombytes_custom_algorithm(fixture_rng)
        try:
            pk = signer.generate_keypair()
            sk = signer.export_secret_key()
        finally:
            require(lib.OQS_randombytes_switch_algorithm(b'system') == 0, 'system RNG restore failed')
    require(calls == [len(seed)], f'unexpected liboqs keygen RNG requests {calls}')
    return pk, sk, calls


def run():
    lib = native_library()
    lib.OQS_randombytes_custom_algorithm.argtypes = [RngCallback]
    lib.OQS_randombytes_custom_algorithm.restype = None
    lib.OQS_randombytes_switch_algorithm.argtypes = [ct.c_char_p]
    lib.OQS_randombytes_switch_algorithm.restype = ct.c_int
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = ct.c_char_p
    require(len(set(POINTS)) == N and all(pow(x, N, Q) == Q - 1 for x in POINTS), 'NTT roots')
    probe = [(i * i - 17 * i + 3) % Q for i in range(N)]
    require(inverse(forward(probe)) == probe, 'transform round trip')

    first = bytes(range(32))
    second = bytes([first[0] ^ 1]) + first[1:]
    rows = []
    enrolled = []
    signatures = []
    message = b'Sitoshi ML-DSA-44 independent recovery test'
    for seed in (first, second):
        pk, sk, calls = enroll(lib, seed)
        start = time.perf_counter_ns()
        restored_pk, restored_sk = restore(seed)
        elapsed = time.perf_counter_ns() - start
        require(restored_pk == pk, 'independently reconstructed public key differs from enrollment')
        require(restored_sk == sk, 'independently reconstructed signing key differs from enrollment')
        with oqs.Signature(PROFILE, secret_key=restored_sk) as restored:
            signature = restored.sign(message)
        with oqs.Signature(PROFILE) as verifier:
            require(verifier.verify(message, signature, pk), 'restored signature failed at enrollment')
            require(not verifier.verify(message + b'!', signature, pk), 'changed message accepted')
        require((len(pk), len(sk), len(signature)) == WIDTHS, 'unexpected liboqs profile widths')
        enrolled.append(pk)
        signatures.append(signature)
        rows.append({'public_fixture_seed_hex': seed.hex(), 'keygen_rng_requests_B': calls,
                     'enrolled_pk_sha256': hashlib.sha256(pk).hexdigest(),
                     'public_fixture_expanded_sk_sha256': hashlib.sha256(sk).hexdigest(),
                     'public_key_B_compared': len(pk), 'expanded_secret_B_compared': len(sk),
                     'verified_signature_B': len(signature), 'python_reconstruction_ns': elapsed})

    require(enrolled[0] != enrolled[1], 'one-bit fixture change preserved enrollment')
    with oqs.Signature(PROFILE) as verifier:
        for i in range(2):
            require(not verifier.verify(message, signatures[i], enrolled[1 - i]), 'other enrollment accepted')
    print(json.dumps({'profile': PROFILE, 'liboqs_version': lib.OQS_version().decode(),
                      'machine': platform.machine(), 'python': platform.python_version(),
                      'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                      'fixtures': rows, 'other_enrollment_rejections': 2,
                      'scope': 'Raw key-generation seeds and one installed liboqs build. Mnemonic derivation, authenticated backup framing, cross-version deployment and device timing remain open.'}, indent=2))
    print('PASS independent seed expansion, exact enrolled keypairs, fresh signatures and negative controls')


if __name__ == '__main__':
    run()
