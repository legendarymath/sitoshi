"""Restore an already-enrolled ML-DSA-44 signing key without its keygen seed.

Research codec for authenticated plaintext inside confidential wallet storage.
HMAC is the test envelope. The wallet supplies its authentication key and its
independently retained SHA-256 commitment to the enrolled public key.
"""
import hashlib
import hmac
import json
import os
import platform
import statistics
import struct
import time

import oqs


Q = 8380417
N = 256
ALG = 'ML-DSA-44'
MAGIC = b'MKA1'
DOMAIN = b'Sitoshi/ML-DSA-44/enrolled-archive/v1\x00'
SHORT_LIMIT = 5 ** N
ZETA = tuple(pow(1753, int(format(i, '08b')[::-1], 2), Q) for i in range(N))
INV_ZETA = tuple(pow(z, Q - 2, Q) for z in ZETA)
INV_N = pow(N, Q - 2, Q)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def checksum(data):
    return hashlib.sha256(data).digest()


def unpack_poly(wire, bits):
    require(len(wire) == N * bits // 8, 'packed polynomial length')
    value = int.from_bytes(wire, 'little')
    mask = (1 << bits) - 1
    return [(value >> (bits * i)) & mask for i in range(N)]


def pack_poly(digits, bits):
    require(len(digits) == N and all(0 <= x < 1 << bits for x in digits), 'coefficient range')
    value = 0
    for digit in reversed(digits):
        value = (value << bits) | digit
    return value.to_bytes(N * bits // 8, 'little')


def compact_secret(sk):
    require(len(sk) == 2560, 'stock secret key length')
    payload = bytearray(sk[:64])  # rho, K
    for start in range(128, 896, 96):  # skip tr, retain s1 and s2
        digits = unpack_poly(sk[start:start + 96], 3)
        require(all(d <= 4 for d in digits), 'invalid eta coefficient')
        rank = 0
        for digit in reversed(digits):
            rank = 5 * rank + digit
        payload.extend(rank.to_bytes(75, 'little'))
    require(len(payload) == 664, 'compact payload length')
    return bytes(payload)


def transform(coeffs, inverse=False):
    a = list(coeffs)
    widths = (1, 2, 4, 8, 16, 32, 64, 128) if inverse else (128, 64, 32, 16, 8, 4, 2, 1)
    roots = INV_ZETA if inverse else ZETA
    for width in widths:
        groups = N // (2 * width)
        for group in range(groups):
            z = roots[groups + group]
            start = group * 2 * width
            for j in range(start, start + width):
                x, y = a[j], a[j + width]
                if inverse:
                    a[j], a[j + width] = (x + y) % Q, ((x - y) * z) % Q
                else:
                    t = z * y
                    a[j], a[j + width] = (x + t) % Q, (x - t) % Q
    return [(v * INV_N) % Q for v in a] if inverse else a


def matrix_entry(rho, row, col):
    xof = hashlib.shake_128(rho + bytes((col, row)))
    length = 3 * N
    pos = 0
    values = []
    while len(values) < N:
        stream = xof.digest(length)
        while pos < length and len(values) < N:
            v = int.from_bytes(stream[pos:pos + 3], 'little') & 0x7fffff
            pos += 3
            if v < Q:
                values.append(v)
        length += 168
    return values


def expand(payload):
    require(len(payload) == 664, 'payload length')
    rho = payload[:32]
    shorts = []
    stock_shorts = bytearray()
    for start in range(64, len(payload), 75):
        rank = int.from_bytes(payload[start:start + 75], 'little')
        require(rank < SHORT_LIMIT, 'noncanonical radix-five polynomial')
        digits = []
        for _ in range(N):
            rank, digit = divmod(rank, 5)
            digits.append(digit)
        stock_shorts.extend(pack_poly(digits, 3))
        shorts.append([2 - d for d in digits])
    s1_hat = [transform(p) for p in shorts[:4]]
    pk = bytearray(rho)
    stock_t0 = bytearray()
    for row in range(4):
        acc = [0] * N
        for col, s in enumerate(s1_hat):
            entry = matrix_entry(rho, row, col)
            for j in range(N):
                acc[j] = (acc[j] + entry[j] * s[j]) % Q
        t = [(x + y) % Q for x, y in zip(transform(acc, inverse=True), shorts[4 + row])]
        high = [(x + 4095) >> 13 for x in t]
        low = [x - (hi << 13) for x, hi in zip(t, high)]
        pk.extend(pack_poly(high, 10))
        stock_t0.extend(pack_poly([4096 - x for x in low], 13))
    tr = hashlib.shake_256(pk).digest(64)
    sk = payload[:64] + tr + bytes(stock_shorts) + bytes(stock_t0)
    return bytes(pk), sk


def seal(payload, anchor, auth_key):
    body = MAGIC + payload
    return body + hmac.digest(auth_key, DOMAIN + anchor + body, 'sha256')


def restore(record, anchor, auth_key):
    require(len(anchor) == 32 and len(auth_key) == 32, 'wallet input length')
    require(len(record) == 700 and record[:4] == MAGIC, 'archive framing')
    body, tag = record[:-32], record[-32:]
    expected = hmac.digest(auth_key, DOMAIN + anchor + body, 'sha256')
    require(hmac.compare_digest(expected, tag), 'archive authentication')
    pk, sk = expand(body[4:])
    require(hmac.compare_digest(checksum(pk), anchor), 'enrolled public key mismatch')
    return pk, sk


def must_reject(record, anchor, auth_key, reason):
    try:
        restore(record, anchor, auth_key)
    except ValueError as err:
        require(str(err) == reason, 'wrong rejection reason')
        return
    raise RuntimeError('restore accepted invalid input')


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    vector = [(j * j + 71 * j + 19) % Q for j in range(N)]
    require(transform(transform(vector), inverse=True) == vector, 'NTT round trip')
    auth_key = os.urandom(32)
    timings = []
    for case in range(8):
        with oqs.Signature(ALG) as original:
            pk = original.generate_keypair()
            sk = original.export_secret_key()
        require(len(pk) == 1312 and len(sk) == 2560, 'liboqs key sizes')
        anchor = checksum(pk)
        payload = compact_secret(sk)
        record = seal(payload, anchor, auth_key)
        samples = []
        for _ in range(3):
            start = time.thread_time_ns()
            recovered_pk, recovered_sk = restore(record, anchor, auth_key)
            samples.append(time.thread_time_ns() - start)
            require(recovered_pk == pk and recovered_sk == sk, 'stock key mismatch')
        timings.append(samples)
        payment = checksum(b'Sitoshi/archive/payment\x00' + struct.pack('<I', case))
        with oqs.Signature(ALG, secret_key=recovered_sk) as signer, oqs.Signature(ALG) as verifier:
            sig = signer.sign(payment)
            require(verifier.verify(payment, sig, pk), 'stock verification failed')
            require(not verifier.verify(checksum(payment), sig, pk), 'changed payment accepted')
        changed = bytearray(record)
        changed[4 + 32] ^= 1  # K is secret signing material. A public-key check alone misses this edit.
        must_reject(bytes(changed), anchor, auth_key, 'archive authentication')
        wrong_anchor = bytes([anchor[0] ^ 1]) + anchor[1:]
        must_reject(record, wrong_anchor, auth_key, 'archive authentication')
        must_reject(seal(payload, wrong_anchor, auth_key), wrong_anchor, auth_key, 'enrolled public key mismatch')
        malformed = payload[:64] + SHORT_LIMIT.to_bytes(75, 'little') + payload[139:]
        must_reject(seal(malformed, anchor, auth_key), anchor, auth_key, 'noncanonical radix-five polynomial')
        must_reject(record[:-1], anchor, auth_key, 'archive framing')
        must_reject(record + b'\x00', anchor, auth_key, 'archive framing')
    print(json.dumps({'status': 'PASS', 'algorithm': ALG, 'machine': platform.machine(), 'cpu': cpu,
                      'keys': len(timings), 'liboqs_version': oqs.oqs_version(),
                      'stock_payload_bytes': len(sk), 'compact_payload_bytes': len(payload),
                      'payload_bytes_saved_per_key': len(sk) - len(payload), 'record_bytes': len(record),
                      'exact_stock_keypairs': len(timings), 'valid_payments': len(timings),
                      'changed_payments_rejected': len(timings), 'archive_rejections_per_key': 6,
                      'restore_thread_ns_by_key': timings,
                      'median_per_key_restore_ms': statistics.median(map(statistics.median, timings)) / 1e6,
                      'scope': 'Disposable keys. Python host arithmetic is variable-time. Timing includes HMAC and enrollment validation. Device RAM, leakage and confidential storage overhead require separate measurement.'}))


if __name__ == '__main__':
    main()
