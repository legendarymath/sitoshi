"""Wallet restore interop test. Public test seeds only. Run in a fresh process.

Python implements ML-DSA-44 KeyGen_internal from FIPS 204. liboqs is the
comparison implementation and signs the resulting expanded key. This code
is variable-time and intended exclusively for public interoperability vectors.
"""
import ctypes as ct
import ctypes.util
import hashlib
import json
import os
from pathlib import Path


Q = 8380417
N = 256
K = L = 4
D = 13
ETA = 2
ZETAS = [pow(1753, int(f'{i:08b}'[::-1], 2), Q) for i in range(N)]
INV_N = pow(N, -1, Q)
U8 = ct.c_uint8
BYTE_PTR = ct.POINTER(U8)
RANDOM_FN = ct.CFUNCTYPE(None, BYTE_PTR, ct.c_size_t)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def xof_bytes(xof):
    consumed, size = 0, 256
    while True:
        yield from xof.digest(size)[consumed:]
        consumed, size = size, size * 2


def matrix_entry(rho, row, column):
    stream = xof_bytes(hashlib.shake_128(rho + bytes([column, row])))
    values = []
    while len(values) < N:
        value = next(stream) | (next(stream) << 8) | ((next(stream) & 127) << 16)
        if value < Q:
            values.append(value)
    return values


def short_poly(seed, nonce):
    stream = xof_bytes(hashlib.shake_256(seed + nonce.to_bytes(2, 'little')))
    values = []
    for byte in stream:
        for nibble in (byte & 15, byte >> 4):
            if nibble < 15:
                values.append(ETA - nibble % 5)
                if len(values) == N:
                    return values


def ntt(poly):
    result = list(poly)
    step, root = N // 2, 0
    while step:
        for start in range(0, N, 2 * step):
            root += 1
            for i in range(start, start + step):
                first = result[i]
                second = ZETAS[root] * result[i + step]
                result[i] = (first + second) % Q
                result[i + step] = (first - second) % Q
        step //= 2
    return result


def inverse_ntt(poly):
    result = list(poly)
    step, root = 1, N
    while step < N:
        for start in range(0, N, 2 * step):
            root -= 1
            for i in range(start, start + step):
                first, second = result[i], result[i + step]
                result[i] = (first + second) % Q
                result[i + step] = ((second - first) * ZETAS[root]) % Q
        step *= 2
    return [value * INV_N % Q for value in result]


def pack(values, width):
    accumulator = bits = 0
    output = bytearray()
    for value in values:
        require(0 <= value < (1 << width), 'coefficient out of packing range')
        accumulator |= value << bits
        bits += width
        while bits >= 8:
            output.append(accumulator & 255)
            accumulator >>= 8
            bits -= 8
    require(bits == 0, 'incomplete packed byte')
    return bytes(output)


def expand_key(xi):
    require(len(xi) == 32, 'invalid ML-DSA seed width')
    expanded = hashlib.shake_256(xi + bytes([K, L])).digest(128)
    rho, sample_seed, signing_seed = expanded[:32], expanded[32:96], expanded[96:]
    short = [short_poly(sample_seed, i) for i in range(L + K)]
    s1_ntt = [ntt(poly) for poly in short[:L]]
    high_bytes, low_bytes = bytearray(), bytearray()
    half = 1 << (D - 1)
    for row in range(K):
        product = [0] * N
        for column, secret in enumerate(s1_ntt):
            matrix = matrix_entry(rho, row, column)
            product = [(v + a * s) % Q for v, a, s in zip(product, matrix, secret)]
        t = [(v + e) % Q for v, e in zip(inverse_ntt(product), short[L + row])]
        high = [(v + half - 1) >> D for v in t]
        low = [v - (h << D) for v, h in zip(t, high)]
        high_bytes.extend(pack(high, 10))
        low_bytes.extend(pack((half - v for v in low), D))
    public = rho + bytes(high_bytes)
    tr = hashlib.shake_256(public).digest(64)
    packed_short = b''.join(pack((ETA - v for v in poly), 3) for poly in short)
    return public, rho + signing_seed + tr + packed_short + bytes(low_bytes)


def load_library():
    candidates = [ctypes_path for ctypes_path in (
        os.getenv('SITOSHI_LIBOQS'), ctypes.util.find_library('oqs'),
        'liboqs.so', '/usr/local/lib/liboqs.so', '/usr/local/lib64/liboqs.so'
    ) if ctypes_path]
    for path in candidates:
        try:
            return ct.CDLL(path)
        except OSError:
            continue
    raise RuntimeError('Set SITOSHI_LIBOQS to the installed liboqs shared library')


def bind(lib, name, result, *arguments):
    function = getattr(lib, name)
    function.restype = result
    function.argtypes = list(arguments)
    return function


def as_buffer(value):
    return (U8 * len(value)).from_buffer_copy(value)


def native_keypair(lib, algorithm, seed, public_len, secret_len):
    public, secret = (U8 * public_len)(), (U8 * secret_len)()
    derand = getattr(lib, 'OQS_SIG_ml_dsa_44_keypair_derand', None)
    if derand is not None:
        derand.argtypes = [BYTE_PTR, BYTE_PTR, BYTE_PTR]
        derand.restype = ct.c_int
        require(derand(public, secret, as_buffer(seed)) == 0, 'seeded liboqs keygen failed')
        return bytes(public), bytes(secret), 'algorithm-specific seeded API'

    # Older liboqs exposes only ordinary key generation. Intercept exactly
    # one request in this single-threaded test and restore system RNG before
    # signing. Fail explicitly if the backend consumes entropy differently.
    requests = []
    @RANDOM_FN
    def fixture_random(destination, size):
        requests.append(size)
        data = seed if len(requests) == 1 and size == len(seed) else os.urandom(size)
        ct.memmove(destination, data, size)

    install = bind(lib, 'OQS_randombytes_custom_algorithm', None, RANDOM_FN)
    restore = bind(lib, 'OQS_randombytes_switch_algorithm', ct.c_int, ct.c_char_p)
    keypair = bind(lib, 'OQS_SIG_keypair', ct.c_int, ct.c_void_p, BYTE_PTR, BYTE_PTR)
    install(fixture_random)
    try:
        status = keypair(algorithm, public, secret)
    finally:
        require(restore(b'system') == 0, 'failed to restore system randomness')
    require(status == 0 and requests == [32], f'unexpected keygen entropy requests {requests}')
    return bytes(public), bytes(secret), 'single observed 32-byte keygen randomness request'


def fingerprint(value):
    return hashlib.sha256(value).hexdigest()


def main():
    import oqs
    name = 'ML-DSA-44'
    with oqs.Signature(name) as metadata:
        sizes = metadata.details.copy()
    widths = tuple(sizes[k] for k in ('length_public_key', 'length_secret_key', 'length_signature'))
    require(widths == (1312, 2560, 2420), f'unexpected ML-DSA-44 dimensions {widths}')
    lib = load_library()
    version = bind(lib, 'OQS_version', ct.c_char_p)().decode()
    create = bind(lib, 'OQS_SIG_new', ct.c_void_p, ct.c_char_p)
    release = bind(lib, 'OQS_SIG_free', None, ct.c_void_p)
    algorithm = create(name.encode())
    require(algorithm, 'ML-DSA-44 unavailable in native library')
    indices = list(range(N))
    require(inverse_ntt(ntt(indices)) == indices, 'NTT round trip failed')
    ascending = bytes(range(32))
    seeds = [bytes(32), ascending, ascending[:-1] + bytes([ascending[-1] ^ 1])]
    digest = hashlib.sha256(b'Sitoshi wallet restore public payment fixture').digest()
    changed = bytes([digest[0] ^ 1]) + digest[1:]
    rows, public_keys, signatures = [], [], []
    try:
        for seed in seeds:
            public, secret = expand_key(seed)
            enrolled, native_secret, seed_api = native_keypair(lib, algorithm, seed, *widths[:2])
            require(public == enrolled, f'public key mismatch for public seed {seed.hex()}')
            require(secret == native_secret, f'expanded secret mismatch for public seed {seed.hex()}')
            with oqs.Signature(name, secret_key=secret) as signer:
                signature = signer.sign(digest)
                require(len(signature) == widths[2], 'unexpected signature width')
                require(signer.verify(digest, signature, enrolled), 'restored signing challenge failed')
                require(not signer.verify(changed, signature, enrolled), 'changed digest accepted')
            rows.append({'public_test_seed_hex': seed.hex(), 'native_seed_api': seed_api,
                         'public_key_sha256': fingerprint(public), 'expanded_secret_sha256': fingerprint(secret),
                         'public_bytes_compared': len(public), 'secret_bytes_compared': len(secret),
                         'signature_bytes_verified': len(signature)})
            public_keys.append(public)
            signatures.append(signature)
        require(len(set(public_keys)) == len(seeds), 'distinct fixtures produced the same enrolled key')
        wrong_keys = 0
        with oqs.Signature(name) as verifier:
            for i, signature in enumerate(signatures):
                for j, public in enumerate(public_keys):
                    if i != j:
                        require(not verifier.verify(digest, signature, public), 'different enrolled key accepted')
                        wrong_keys += 1
    finally:
        release(algorithm)
    print(json.dumps({'algorithm': name, 'native_liboqs_version': version, 'vectors': rows,
                      'changed_digest_rejections': len(rows), 'different_key_rejections': wrong_keys,
                      'source_sha256': fingerprint(Path(__file__).read_bytes()),
                      'scope': 'Starts at the ML-DSA seed. Public test vectors. Software signer on RunPod.'}, indent=2))
    print('PASS independent ML-DSA-44 key expansion and enrolled-key signing challenges')


if __name__ == '__main__':
    main()
