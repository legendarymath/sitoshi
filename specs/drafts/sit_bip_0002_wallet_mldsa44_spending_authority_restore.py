"""Experimental wallet backup for imported ML-DSA-44 keys.

The application selects EXACT or FRESH at both export and restore. The first
byte encodes that choice. The following fields are rho[32], K[32] in EXACT
mode only, eight consecutive little-endian 595-bit ranks, and HMAC-SHA256[32].
Rank j encodes the 256 stock eta digits of polynomial j in radix five, least
significant digit first. Polynomial order is s1 followed by s2.

The wallet supplies an independent secret backup authentication key and a
previously enrolled SHA256(public_key). Both modes authenticate the mode,
enrollment digest and entire body before decoding. The plaintext contains
signing secrets and belongs inside encrypted backup storage. The MAC key,
enrollment digest and outer encryption are outside the reported record size.
These experimental mode bytes are local to this format's MAC domain.

FRESH samples a new private K from the OS after checking the rebuilt public
key. A randomness-source error aborts restore. This mode preserves spending
authority. An application requiring the original K selects EXACT. A wallet
requiring an already issued witness must retain those signed bytes. This is a
host correctness reference. It measures neither device leakage nor signer RAM.
"""
import hashlib
import hmac
import json
import secrets

import oqs


N = 256
Q = 8380417
EXACT = 1
FRESH = 2
FIELD_BYTES = 595
RANK_BITS = 595
RANK_LIMIT = 5 ** N
DOMAIN = b'Sitoshi/wallet/MLDSA44/authority-restore/v1\x00'
ZETAS = [pow(1753, int(f'{i:08b}'[::-1], 2), Q) for i in range(N)]
INV_N = pow(N, -1, Q)


def unpack(data, width, count):
    if len(data) * 8 != width * count:
        raise ValueError('packed field length')
    value = int.from_bytes(data, 'little')
    mask = (1 << width) - 1
    return [(value >> (i * width)) & mask for i in range(count)]


def pack(values, width):
    if any(x < 0 or x >= (1 << width) for x in values):
        raise ValueError('packed digit range')
    value = sum(x << (i * width) for i, x in enumerate(values))
    return value.to_bytes((len(values) * width + 7) // 8, 'little')


def rank_eta(stock_eta):
    digits = unpack(stock_eta, 3, 8 * N)
    if any(d > 4 for d in digits):
        raise ValueError('stock eta digit')
    ranks = []
    for start in range(0, len(digits), N):
        rank = 0
        for digit in reversed(digits[start:start + N]):
            rank = 5 * rank + digit
        ranks.append(rank)
    return pack(ranks, RANK_BITS)


def unrank_eta(field):
    polys = []
    stock = bytearray()
    for rank in unpack(field, RANK_BITS, 8):
        if rank >= RANK_LIMIT:
            raise ValueError('noncanonical polynomial rank')
        digits = []
        for _ in range(N):
            rank, digit = divmod(rank, 5)
            digits.append(digit)
        polys.append([2 - d for d in digits])
        stock.extend(pack(digits, 3))
    return polys, bytes(stock)


def forward(poly):
    a = poly.copy()
    k = 0
    for length in (128, 64, 32, 16, 8, 4, 2, 1):
        for start in range(0, N, 2 * length):
            k += 1
            zeta = ZETAS[k]
            for j in range(start, start + length):
                hi = a[j + length] * zeta
                lo = a[j]
                a[j] = (lo + hi) % Q
                a[j + length] = (lo - hi) % Q
    return a


def inverse(poly):
    a = poly.copy()
    k = N
    for length in (1, 2, 4, 8, 16, 32, 64, 128):
        for start in range(0, N, 2 * length):
            k -= 1
            zeta = -ZETAS[k]
            for j in range(start, start + length):
                lo, hi = a[j], a[j + length]
                a[j] = (lo + hi) % Q
                a[j + length] = ((lo - hi) * zeta) % Q
    return [(v * INV_N) % Q for v in a]


def matrix_poly(rho, row, col):
    stream = hashlib.shake_128(rho + bytes((col, row)))
    size = 840
    while True:
        data = stream.digest(size)
        accepted = []
        for i in range(0, size, 3):
            value = int.from_bytes(data[i:i + 3], 'little') & 0x7fffff
            if value < Q:
                accepted.append(value)
                if len(accepted) == N:
                    return accepted
        size *= 2


def public_and_low(rho, polys):
    secret_ntt = [forward(p) for p in polys[:4]]
    public = bytearray(rho)
    low = bytearray()
    for row in range(4):
        accum = [0] * N
        for col, secret in enumerate(secret_ntt):
            entry = matrix_poly(rho, row, col)
            accum = [a + b * c for a, b, c in zip(accum, entry, secret)]
        t = [(v + s) % Q for v, s in zip(inverse(accum), polys[4 + row])]
        high = [(v + 4095) >> 13 for v in t]
        public.extend(pack(high, 10))
        low.extend(pack([4096 - (v - (h << 13)) for v, h in zip(t, high)], 13))
    return bytes(public), bytes(low)


def seal(body, mac_key, enrolled_digest):
    if len(mac_key) != 32 or len(enrolled_digest) != 32:
        raise ValueError('wallet authentication inputs')
    tag = hmac.digest(mac_key, DOMAIN + enrolled_digest + body, 'sha256')
    return body + tag


def export_record(sk, mode, mac_key, enrolled_digest):
    if len(sk) != 2560 or mode not in (EXACT, FRESH):
        raise ValueError('export parameters')
    prefix = sk[:64] if mode == EXACT else sk[:32]
    field = rank_eta(sk[128:896])
    return seal(bytes([mode]) + prefix + field, mac_key, enrolled_digest)


def restore(record, required_mode, mac_key, enrolled_digest):
    sizes = {EXACT: 692, FRESH: 660}
    if required_mode not in sizes or len(record) != sizes[required_mode]:
        raise ValueError('record length or recovery mode')
    body = record[:-32]
    if not hmac.compare_digest(record[-32:], seal(body, mac_key, enrolled_digest)[-32:]):
        raise ValueError('record authentication')
    if body[0] != required_mode:
        raise ValueError('unexpected authenticated mode')
    rho = body[1:33]
    polys, stock_eta = unrank_eta(body[-FIELD_BYTES:])
    public, low = public_and_low(rho, polys)
    if not hmac.compare_digest(hashlib.sha256(public).digest(), enrolled_digest):
        raise ValueError('rebuilt public key differs from enrollment')
    private_k = body[33:65] if required_mode == EXACT else secrets.token_bytes(32)
    tr = hashlib.shake_256(public).digest(64)
    return public, rho + private_k + tr + stock_eta + low


def must_reject(record, mode, mac_key, enrolled_digest):
    try:
        restore(record, mode, mac_key, enrolled_digest)
    except ValueError:
        return
    raise AssertionError('invalid recovery accepted')


def main():
    algorithm = 'ML-DSA-44'
    assert RANK_BITS == (RANK_LIMIT - 1).bit_length()
    checks = {'exact_restores': 0, 'fresh_restores': 0, 'stock_verified_signatures': 0,
              'negative_recovery_cases': 0}
    for _ in range(16):
        with oqs.Signature(algorithm) as original:
            enrolled_pk = original.generate_keypair()
            original_sk = original.export_secret_key()
        enrollment = hashlib.sha256(enrolled_pk).digest()
        mac_key = secrets.token_bytes(32)
        exact = export_record(original_sk, EXACT, mac_key, enrollment)
        fresh = export_record(original_sk, FRESH, mac_key, enrollment)
        assert (len(exact), len(fresh)) == (692, 660)
        assert restore(exact, EXACT, mac_key, enrollment) == (enrolled_pk, original_sk)
        checks['exact_restores'] += 1
        seen_k = {original_sk[32:64]}
        message = secrets.token_bytes(32)
        with oqs.Signature(algorithm) as verifier:
            for _ in range(2):
                rebuilt_pk, rebuilt_sk = restore(fresh, FRESH, mac_key, enrollment)
                assert rebuilt_pk == enrolled_pk
                assert rebuilt_sk[:32] == original_sk[:32] and rebuilt_sk[64:] == original_sk[64:]
                assert rebuilt_sk[32:64] not in seen_k
                seen_k.add(rebuilt_sk[32:64])
                with oqs.Signature(algorithm, secret_key=rebuilt_sk) as signer:
                    signature = signer.sign(message)
                assert verifier.verify(message, signature, enrolled_pk)
                assert not verifier.verify(message + b'!', signature, enrolled_pk)
                checks['fresh_restores'] += 1
                checks['stock_verified_signatures'] += 1
        wrong_enrollment = bytes([enrollment[0] ^ 1]) + enrollment[1:]
        wrong_key = bytes([mac_key[0] ^ 1]) + mac_key[1:]
        changed_body = bytearray(fresh[:-32])
        changed_body[1] ^= 1
        invalid_ranks = pack([RANK_LIMIT] + [0] * 7, RANK_BITS)
        cases = [
            (fresh, EXACT, mac_key, enrollment),
            (fresh, FRESH, wrong_key, enrollment),
            (fresh, FRESH, mac_key, wrong_enrollment),
            (bytes(changed_body) + fresh[-32:], FRESH, mac_key, enrollment),
            (seal(bytes(changed_body), mac_key, enrollment), FRESH, mac_key, enrollment),
            (seal(fresh[:33] + invalid_ranks, mac_key, enrollment), FRESH, mac_key, enrollment),
            (seal(bytes([EXACT]) + fresh[1:-32], mac_key, enrollment), FRESH, mac_key, enrollment),
        ]
        for case in cases:
            must_reject(*case)
            checks['negative_recovery_cases'] += 1
    print(json.dumps({'status': 'spending_authority_restore_verified', **checks,
                      'exact_record_B': len(exact), 'fresh_record_B': len(fresh),
                      'record_saving_B': len(exact) - len(fresh),
                      'scope': 'Imported-key recovery under the original enrollment on the host. Outer encryption, persistent wallet metadata, physical entropy quality and device leakage are outside this test.'}))


if __name__ == '__main__':
    main()
