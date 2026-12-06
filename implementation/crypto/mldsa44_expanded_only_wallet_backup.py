"""Recover an existing ML-DSA-44 expanded key without its generation seed.

Experimental wallet payload. The caller protects its confidentiality and preserves
an authentic copy of the detached digest. No transaction or signature format changes.
Run against disposable liboqs keys. Never print backup or secret-key bytes.
"""
import hashlib
import hmac
import json
import statistics
import time

import oqs


Q = 8380417
N = 256
SCHEME = 'ML-DSA-44'
DOMAIN = b'Sitoshi/ML-DSA-44/expanded-backup/v1\x00'
ZETAS = tuple(pow(1753, int(f'{i:08b}'[::-1], 2), Q) for i in range(N))
INV_N = pow(N, -1, Q)
GROUPS = (24,) * 85 + (8,)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unpack(data, bits, count):
    require(len(data) * 8 == bits * count, 'packed length')
    value = int.from_bytes(data, 'little')
    mask = (1 << bits) - 1
    return [(value >> (i * bits)) & mask for i in range(count)]


def pack(values, bits):
    require(all(0 <= v < 1 << bits for v in values), 'coefficient range')
    value = sum(v << (bits * i) for i, v in enumerate(values))
    return value.to_bytes(len(values) * bits // 8, 'little')


def transform(poly, inverse=False):
    a = list(poly)
    width = 1 if inverse else 128
    index = 256 if inverse else 0
    while 1 <= width < N:
        for start in range(0, N, 2 * width):
            index += -1 if inverse else 1
            z = -ZETAS[index] if inverse else ZETAS[index]
            for j in range(start, start + width):
                left, right = a[j], a[j + width]
                if inverse:
                    a[j] = (left + right) % Q
                    a[j + width] = (z * (left - right)) % Q
                else:
                    product = z * right
                    a[j] = (left + product) % Q
                    a[j + width] = (left - product) % Q
        width = width * 2 if inverse else width // 2
    return [(v * INV_N) % Q for v in a] if inverse else a


def matrix_poly(rho, row, col):
    stream = hashlib.shake_128(rho + bytes((col, row)))
    size = 840
    offset = 0
    coefficients = []
    while len(coefficients) < N:
        data = stream.digest(size)
        while offset + 3 <= size and len(coefficients) < N:
            value = int.from_bytes(data[offset:offset + 3], 'little') & 0x7fffff
            offset += 3
            if value < Q:
                coefficients.append(value)
        size *= 2
    return coefficients


def expand(prefix, digits):
    require(len(prefix) == 64 and len(digits) == 2048, 'key dimensions')
    require(all(0 <= v < 5 for v in digits), 'eta coefficient')
    rho = prefix[:32]
    polys = [[2 - v for v in digits[i:i + N]] for i in range(0, len(digits), N)]
    s1_hat = [transform(poly) for poly in polys[:4]]
    public = bytearray(rho)
    low_bytes = bytearray()
    for row in range(4):
        accum = [0] * N
        for col, secret_poly in enumerate(s1_hat):
            matrix = matrix_poly(rho, row, col)
            accum = [total + a * b for total, a, b in zip(accum, matrix, secret_poly)]
        t = [(a + b) % Q for a, b in zip(transform(accum, inverse=True), polys[4 + row])]
        high = [(v + 4095) >> 13 for v in t]
        low = [v - (hi << 13) for v, hi in zip(t, high)]
        public.extend(pack(high, 10))
        low_bytes.extend(pack([4096 - v for v in low], 13))
    pk = bytes(public)
    tr = hashlib.shake_256(pk).digest(64)
    sk = prefix + tr + pack(digits, 3) + bytes(low_bytes)
    return pk, sk


def width(count):
    return ((5 ** count - 1).bit_length() + 7) // 8


def make_backup(sk):
    require(len(sk) == 2560, 'expanded secret length')
    digits = unpack(sk[128:896], 3, 2048)
    _, reconstructed = expand(sk[:64], digits)
    require(hmac.compare_digest(reconstructed, sk), 'inconsistent source key')
    payload = bytearray(sk[:64])
    start = 0
    for count in GROUPS:
        word = 0
        for digit in reversed(digits[start:start + count]):
            word = word * 5 + digit
        payload.extend(word.to_bytes(width(count), 'little'))
        start += count
    return bytes(payload), hashlib.sha256(DOMAIN + sk).digest()


def decode(payload):
    require(len(payload) == 662, 'payload length')
    offset = 64
    digits = []
    for count in GROUPS:
        end = offset + width(count)
        word = int.from_bytes(payload[offset:end], 'little')
        require(word < 5 ** count, 'noncanonical radix word')
        for _ in range(count):
            word, digit = divmod(word, 5)
            digits.append(digit)
        offset = end
    return expand(payload[:64], digits)


def restore(payload, trusted_digest):
    pk, sk = decode(payload)
    require(hmac.compare_digest(hashlib.sha256(DOMAIN + sk).digest(), trusted_digest), 'backup identity')
    return pk, sk


def flip(data, at):
    changed = bytearray(data)
    changed[at] ^= 1
    return bytes(changed)


def expect_rejection(function, *args):
    try:
        function(*args)
    except ValueError:
        return
    raise RuntimeError('invalid input accepted by ' + function.__name__)


def main():
    rows = []
    for trial in range(4):
        with oqs.Signature(SCHEME) as original:
            pk = bytes(original.generate_keypair())
            sk = bytes(original.export_secret_key())
        payload, digest = make_backup(sk)
        start = time.process_time_ns()
        restored_pk, restored_sk = restore(payload, digest)
        elapsed = time.process_time_ns() - start
        require((pk, sk) == (restored_pk, restored_sk), 'native key mismatch')
        message = hashlib.sha256(b'Sitoshi/backup/payment-fixture/' + bytes([trial]) + pk).digest()
        with oqs.Signature(SCHEME, secret_key=restored_sk) as signer:
            sig = signer.sign(message)
        with oqs.Signature(SCHEME) as verifier:
            require(verifier.verify(message, sig, pk), 'restored payment failed')
            require(not verifier.verify(flip(message, 0), sig, pk), 'changed payment accepted')
        changed_k = flip(payload, 32)
        altered_pk, altered_sk = decode(changed_k)
        require(altered_pk == pk and altered_sk != sk, 'public-key-only control failed')
        expect_rejection(restore, changed_k, digest)
        expect_rejection(restore, payload, flip(digest, 0))
        expect_rejection(decode, payload[:-1])
        expect_rejection(decode, payload + b'\x00')
        expect_rejection(decode, payload[:64] + (5 ** 24).to_bytes(7, 'little') + payload[71:])
        expect_rejection(decode, payload[:-3] + (5 ** 8).to_bytes(3, 'little'))
        expect_rejection(make_backup, flip(sk, 64))
        expect_rejection(make_backup, flip(sk, 896))
        rows.append({'expanded_B': len(sk), 'payload_B': len(payload), 'detached_digest_B': len(digest), 'combined_B': len(payload) + len(digest), 'saved_vs_raw_expanded_B': len(sk) - len(payload) - len(digest), 'restore_cpu_ns': elapsed, 'verified_signature_B': len(sig)})
    print(json.dumps({'status': 'PASS', 'scheme': SCHEME, 'rows': rows, 'median_python_restore_cpu_ns': statistics.median(r['restore_cpu_ns'] for r in rows), 'scope': 'Disposable native keys. Counts include the detached digest. Wallet encryption, storage framing and physical signer resources are outside this measurement. The digest needs an authentic storage channel.'}, sort_keys=True))


if __name__ == '__main__':
    main()
