"""Restore an imported FIPS 204 ML-DSA-44 key from its independent fields.

Research codec for use inside an encrypted wallet backup. The HMAC authenticates
an account slot and its independently enrolled public key. It provides no secrecy.
Python arithmetic on secret coefficients is for interoperability testing only.
"""
import hashlib
import hmac
import json
import secrets
import statistics
import struct
import time

import oqs

ALG = 'ML-DSA-44'
Q = 8380417
N = 256
K = L = 4
DIGITS = (K + L) * N
LIMIT = 5 ** DIGITS
RADIX_BYTES = ((LIMIT - 1).bit_length() + 7) // 8
PAYLOAD_BYTES = 64 + RADIX_BYTES
TAG_BYTES = 32
VERSION = b'\x01'
DOMAIN = b'Sitoshi/imported-ML-DSA-44/backup/v1\x00'
ZETAS = [pow(1753, int(f'{i:08b}'[::-1], 2), Q) for i in range(N)]
INV_N = pow(N, -1, Q)


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def unpack_words(raw, bits, count):
    require(len(raw) * 8 == count * bits, 'packed length')
    value = int.from_bytes(raw, 'little')
    mask = (1 << bits) - 1
    return [(value >> (bits * i)) & mask for i in range(count)]


def pack_words(words, bits):
    require(len(words) * bits % 8 == 0, 'unaligned field')
    value = 0
    for word in reversed(words):
        require(0 <= word < (1 << bits), 'field range')
        value = (value << bits) | word
    return value.to_bytes(len(words) * bits // 8, 'little')


def ntt(poly, inverse=False):
    a = poly.copy()
    span = 1 if inverse else N // 2
    index = N if inverse else 0
    while 1 <= span < N:
        for start in range(0, N, 2 * span):
            index += -1 if inverse else 1
            z = ZETAS[index]
            for j in range(start, start + span):
                x, y = a[j], a[j + span]
                if inverse:
                    a[j], a[j + span] = (x + y) % Q, (z * (y - x)) % Q
                else:
                    t = z * y
                    a[j], a[j + span] = (x + t) % Q, (x - t) % Q
        span = span * 2 if inverse else span // 2
    return [(x * INV_N) % Q for x in a] if inverse else a


def matrix_entry(rho, row, column):
    xof = hashlib.shake_128(rho + bytes((column, row)))
    size = 840
    used = 0
    coeff = []
    while len(coeff) < N:
        stream = xof.digest(size)
        while used + 3 <= size and len(coeff) < N:
            v = int.from_bytes(stream[used:used + 3], 'little') & 0x7fffff
            used += 3
            if v < Q:
                coeff.append(v)
        size *= 2
    return coeff


def encode_payload(sk):
    require(len(sk) == 2560, 'expanded ML-DSA-44 key length')
    digits = unpack_words(sk[128:896], 3, DIGITS)
    rank = 0
    for digit in reversed(digits):
        require(digit < 5, 'invalid short coefficient')
        rank = 5 * rank + digit
    return sk[:64] + rank.to_bytes(RADIX_BYTES, 'little')


def expand(payload):
    require(len(payload) == PAYLOAD_BYTES, 'payload length')
    rho = payload[:32]
    rank = int.from_bytes(payload[64:], 'little')
    require(rank < LIMIT, 'noncanonical radix-5 value')
    digits = []
    for _ in range(DIGITS):
        rank, digit = divmod(rank, 5)
        digits.append(digit)
    polys = [[2 - v for v in digits[i:i + N]] for i in range(0, DIGITS, N)]
    s1_hat = [ntt(p) for p in polys[:L]]
    high_fields, low_fields = [], []
    for row in range(K):
        products = [0] * N
        for col, s_hat in enumerate(s1_hat):
            a_hat = matrix_entry(rho, row, col)
            for j in range(N):
                products[j] += a_hat[j] * s_hat[j]
        t = [(a + b) % Q for a, b in zip(ntt(products, inverse=True), polys[L + row])]
        high = [(v + 4095) >> 13 for v in t]
        low_encoded = [4096 - (v - (h << 13)) for v, h in zip(t, high)]
        high_fields.append(pack_words(high, 10))
        low_fields.append(pack_words(low_encoded, 13))
    pk = rho + b''.join(high_fields)
    tr = hashlib.shake_256(pk).digest(64)
    sk = payload[:64] + tr + pack_words(digits, 3) + b''.join(low_fields)
    return pk, sk


def tag(mac_key, slot, enrolled_pk, body):
    context = DOMAIN + struct.pack('>I', slot) + hashlib.sha256(enrolled_pk).digest()
    return hmac.digest(mac_key, context + body, 'sha256')


def restore(blob, mac_key, slot, enrolled_pk):
    require(len(blob) == 1 + PAYLOAD_BYTES + TAG_BYTES, 'record length')
    body, received = blob[:-TAG_BYTES], blob[-TAG_BYTES:]
    require(hmac.compare_digest(received, tag(mac_key, slot, enrolled_pk, body)), 'backup authentication')
    require(body[:1] == VERSION, 'backup version')
    pk, sk = expand(body[1:])
    require(hmac.compare_digest(pk, enrolled_pk), 'public key differs from enrollment')
    return pk, sk


def export_record(sk, mac_key, slot, enrolled_pk):
    body = VERSION + encode_payload(sk)
    blob = body + tag(mac_key, slot, enrolled_pk, body)
    _, restored = restore(blob, mac_key, slot, enrolled_pk)
    require(hmac.compare_digest(sk, restored), 'imported key has inconsistent redundant fields')
    return blob


def changed(raw, offset):
    buf = bytearray(raw)
    buf[offset] ^= 1
    return bytes(buf)


def must_reject(fn, reason):
    try:
        fn()
    except ValueError as err:
        require(str(err) == reason, f'unexpected rejection: {err}')
        return
    raise RuntimeError(f'missing rejection: {reason}')


def main():
    require(PAYLOAD_BYTES == 659, 'payload layout')
    mac_key = secrets.token_bytes(32)
    samples = []
    for slot in range(16):
        with oqs.Signature(ALG) as stock:
            pk = bytes(stock.generate_keypair())
            sk = bytes(stock.export_secret_key())
        blob = export_record(sk, mac_key, slot, pk)
        start = time.thread_time_ns()
        recovered_pk, recovered_sk = restore(blob, mac_key, slot, pk)
        samples.append(time.thread_time_ns() - start)
        require(recovered_pk == pk and recovered_sk == sk, 'native key mismatch')
        digest = hashlib.sha256(b'Sitoshi/payment-fixture/v1' + secrets.token_bytes(32)).digest()
        with oqs.Signature(ALG, secret_key=recovered_sk) as signer:
            signature = signer.sign(digest)
        with oqs.Signature(ALG) as verifier:
            require(verifier.verify(digest, signature, pk), 'restored signing failed')
            require(not verifier.verify(changed(digest, 0), signature, pk), 'digest binding')
        if slot == 0:
            must_reject(lambda: restore(blob[:-1], mac_key, slot, pk), 'record length')
            must_reject(lambda: restore(blob, mac_key, slot + 1, pk), 'backup authentication')
            must_reject(lambda: restore(blob, mac_key, slot, changed(pk, 0)), 'backup authentication')
            for offset in (0, 1, 33, 65, len(blob) - 1):
                must_reject(lambda: restore(changed(blob, offset), mac_key, slot, pk), 'backup authentication')
            body = VERSION + sk[:64] + LIMIT.to_bytes(RADIX_BYTES, 'little')
            invalid = body + tag(mac_key, slot, pk, body)
            must_reject(lambda: restore(invalid, mac_key, slot, pk), 'noncanonical radix-5 value')
            for offset in (64, 896):
                must_reject(lambda: export_record(changed(sk, offset), mac_key, slot, pk), 'imported key has inconsistent redundant fields')
    raw = 1 + len(sk) + TAG_BYTES
    print(json.dumps({'status': 'passed', 'algorithm': ALG, 'liboqs': oqs.oqs_version(), 'keys_restored_and_signed': len(samples), 'expanded_secret_B': len(sk), 'public_key_B': len(pk), 'backup_payload_B': PAYLOAD_BYTES, 'authenticated_record_B': len(blob), 'equally_framed_expanded_record_B': raw, 'saved_B_per_key': raw - len(blob), 'restore_thread_ns': samples, 'median_restore_thread_ns': statistics.median(samples), 'scope': 'Warm RunPod Python restore including HMAC, expansion and public-key comparison. Excludes signing, outer encryption, shared wallet metadata, and storage I/O. No hardware-wallet timing or constant-time claim.'}))


if __name__ == '__main__':
    main()
