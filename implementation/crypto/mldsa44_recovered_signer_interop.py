"""Public-fixture ML-DSA-44 recovery and signing interoperability test.

The Python path uses only the standard library. liboqs acts as the receiving
verifier. The scalar arithmetic and rejection loops are variable-time. This
file exercises a published test seed and is unsuitable for production keys.
"""
import hashlib
import json
import time

import oqs


Q = 8380417
N = 256
D = 13
GAMMA1 = 1 << 17
GAMMA2 = (Q - 1) // 88
TAU = 39
BETA = 78
OMEGA = 80
INVERSE_N = pow(N, -1, Q)
ZETAS = [pow(1753, int(f'{i:08b}'[::-1], 2), Q) for i in range(N)]
SEED = bytes.fromhex('010102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f')
ENROLLED_PK = 'd396359cca9c4910615c93c2b64f26e9fbaff30a44361fbd21f0dca8af87b4b2'
ENROLLED_SK = '31d7b9905b069101b1d4b041b63174d2b4e8e69e189c178ac349627a297dfebf'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def shake(data, size):
    return hashlib.shake_256(data).digest(size)


def octets(xof):
    offset, end = 0, 256
    while True:
        yield from xof.digest(end)[offset:]
        offset, end = end, 2 * end


def pack(values, width):
    word = 0
    for i, value in enumerate(values):
        require(0 <= value < (1 << width), 'coefficient outside encoding')
        word |= value << (width * i)
    return word.to_bytes((len(values) * width + 7) // 8, 'little')


def ntt(poly):
    a = list(poly)
    length, k = 128, 0
    while length:
        for start in range(0, N, 2 * length):
            k += 1
            for j in range(start, start + length):
                t = ZETAS[k] * a[j + length]
                a[j], a[j + length] = (a[j] + t) % Q, (a[j] - t) % Q
        length //= 2
    return a


def inverse_ntt(poly):
    a = list(poly)
    length, k = 1, 256
    while length < N:
        for start in range(0, N, 2 * length):
            k -= 1
            for j in range(start, start + length):
                u, v = a[j], a[j + length]
                a[j] = (u + v) % Q
                a[j + length] = (-ZETAS[k] * (u - v)) % Q
        length *= 2
    return [v * INVERSE_N % Q for v in a]


def matrix_entry(rho, row, col):
    stream = octets(hashlib.shake_128(rho + bytes([col, row])))
    out = []
    while len(out) < N:
        v = next(stream) | (next(stream) << 8) | ((next(stream) & 127) << 16)
        if v < Q:
            out.append(v)
    return out


def matrix_times(matrix, vector):
    transformed = [ntt(poly) for poly in vector]
    result = []
    for row in matrix:
        products = [sum(a[j] * b[j] for a, b in zip(row, transformed)) % Q for j in range(N)]
        result.append(inverse_ntt(products))
    return result


def small_poly(seed, nonce):
    stream = octets(hashlib.shake_256(seed + nonce.to_bytes(2, 'little')))
    out = []
    for b in stream:
        for nibble in (b & 15, b >> 4):
            if nibble < 15:
                out.append(2 - nibble % 5)
                if len(out) == N:
                    return out


def recover_fixture():
    expanded = shake(SEED + bytes([4, 4]), 128)
    rho, sampling_seed, signing_key = expanded[:32], expanded[32:96], expanded[96:]
    matrix = [[matrix_entry(rho, row, col) for col in range(4)] for row in range(4)]
    small = [small_poly(sampling_seed, i) for i in range(8)]
    s1, s2 = small[:4], small[4:]
    t1, t0 = [], []
    for prod, error in zip(matrix_times(matrix, s1), s2):
        full = [(a + b) % Q for a, b in zip(prod, error)]
        high = [(v + (1 << (D - 1)) - 1) >> D for v in full]
        t1.append(high)
        t0.append([v - (h << D) for v, h in zip(full, high)])
    pk = rho + b''.join(pack(poly, 10) for poly in t1)
    tr = shake(pk, 64)
    sk = rho + signing_key + tr
    sk += b''.join(pack([2 - v for v in poly], 3) for poly in small)
    sk += b''.join(pack([(1 << (D - 1)) - v for v in poly], D) for poly in t0)
    require(len(pk) == 1312 and sha256(pk) == ENROLLED_PK, 'Turn 77 public enrollment mismatch')
    require(len(sk) == 2560 and sha256(sk) == ENROLLED_SK, 'Turn 77 expanded secret mismatch')
    return pk, (matrix, signing_key, tr, s1, s2, t0)


def mask_poly(seed, nonce):
    bits = int.from_bytes(shake(seed + nonce.to_bytes(2, 'little'), N * 18 // 8), 'little')
    return [GAMMA1 - ((bits >> (18 * i)) & ((1 << 18) - 1)) for i in range(N)]


def decompose(value):
    value %= Q
    high = (value + GAMMA2 - 1) // (2 * GAMMA2)
    if high == 44:
        return 0, value - Q
    return high, value - high * 2 * GAMMA2


def sample_challenge(seed):
    stream = octets(hashlib.shake_256(seed))
    signs = int.from_bytes(bytes(next(stream) for _ in range(8)), 'little')
    c = [0] * N
    for i in range(N - TAU, N):
        j = next(stream)
        while j > i:
            j = next(stream)
        c[i] = c[j]
        c[j] = 1 - 2 * (signs & 1)
        signs >>= 1
    return [(i, v) for i, v in enumerate(c) if v]


def challenge_times(poly, challenge):
    out = [0] * N
    for shift, sign in challenge:
        for i, v in enumerate(poly):
            dest = i + shift
            if dest < N:
                out[dest] += sign * v
            else:
                out[dest - N] -= sign * v
    return out


def signing_attempt(matrix, mu, mask_seed, nonce, s1, s2, t0):
    y = [mask_poly(mask_seed, nonce + i) for i in range(4)]
    w = matrix_times(matrix, y)
    high_bytes = b''.join(pack([decompose(v)[0] for v in poly], 6) for poly in w)
    commitment = shake(mu + high_bytes, 32)
    challenge = sample_challenge(commitment)
    encoded_z = bytearray()
    for mask, secret in zip(y, s1):
        z = [a + b for a, b in zip(mask, challenge_times(secret, challenge))]
        if max(map(abs, z)) >= GAMMA1 - BETA:
            return None
        encoded_z.extend(pack([GAMMA1 - v for v in z], 18))
    positions, counts = bytearray(), bytearray()
    for poly, secret, low in zip(w, s2, t0):
        base = [a - b for a, b in zip(poly, challenge_times(secret, challenge))]
        if max(abs(decompose(v)[1]) for v in base) >= GAMMA2 - BETA:
            return None
        correction = challenge_times(low, challenge)
        if max(map(abs, correction)) >= GAMMA2:
            return None
        for index, (v, delta) in enumerate(zip(base, correction)):
            if decompose(v)[0] != decompose(v + delta)[0]:
                positions.append(index)
        if len(positions) > OMEGA:
            return None
        counts.append(len(positions))
    hints = positions + bytes(OMEGA - len(positions)) + counts
    return commitment + bytes(encoded_z) + bytes(hints)


def sign_fixture(state, message):
    matrix, signing_key, tr, s1, s2, t0 = state
    mu = shake(tr + bytes([0, 0]) + message, 64)  # Pure mode, empty context.
    mask_seed = shake(signing_key + bytes(32) + mu, 64)  # Deterministic fixture.
    for nonce in range(0, 65536, 4):
        signature = signing_attempt(matrix, mu, mask_seed, nonce, s1, s2, t0)
        if signature is not None:
            return signature, nonce // 4 + 1
    raise RuntimeError('fixture exhausted mask nonce space')


def main():
    pk, state = recover_fixture()
    messages = [hashlib.sha256(b'Sitoshi public recovery fixture/' + bytes([i])).digest() for i in range(2)]
    signatures, records = [], []
    for msg in messages:
        start = time.process_time_ns()
        sig, attempts = sign_fixture(state, msg)
        elapsed = time.process_time_ns() - start
        require(len(sig) == 2420, 'signature width mismatch')
        signatures.append(sig)
        records.append({'message_hex': msg.hex(), 'signature_sha256': sha256(sig), 'signature_B': len(sig),
                        'signing_attempts': attempts, 'python_sign_process_ns': elapsed})
    with oqs.Signature('ML-DSA-44') as verifier:
        accepted = [[bool(verifier.verify(msg, sig, pk)) for msg in messages] for sig in signatures]
    require(accepted == [[True, False], [False, True]], 'liboqs authorization matrix mismatch')
    print(json.dumps({'algorithm': 'ML-DSA-44', 'mode': 'pure, empty context', 'seed_hex': SEED.hex(),
                      'public_key_sha256': ENROLLED_PK, 'expanded_secret_sha256': ENROLLED_SK,
                      'signatures': records, 'liboqs_accepts_rows_signatures_cols_messages': accepted,
                      'scope': 'Public deterministic recovery fixture. Host Python timings cover signing only. Device timing, mnemonic interoperability and Bitcoin spending rules require separate tests.'}, indent=2))
    print('PASS recovered enrollment and independent signatures verified by liboqs')


if __name__ == '__main__':
    main()
