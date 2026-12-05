"""Check ML-DSA-44 recovery-key backup compression on public test fixtures.

The isolated enrollment process supplies exactly one public 32-byte fixture
as liboqs key-generation entropy. It exits before any signing takes place.
The independent Python expander is test code for public seeds only.
"""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import oqs


ALG = 'ML-DSA-44'
Q = 8380417
N = 256
ZETAS = [pow(1753, int(format(i, '08b')[::-1], 2), Q) for i in range(N)]
SEEDS = [bytes(32), bytes([255]) * 32, bytes(range(32))] + [
    hashlib.sha256(b'Sitoshi public ML-DSA recovery fixture' + bytes([i])).digest()
    for i in range(5)
]


def xof_bytes(xof):
    start, end = 0, 1024
    while True:
        yield from xof.digest(end)[start:]
        start, end = end, end * 2


def matrix_entry(rho, row, col):
    stream = xof_bytes(hashlib.shake_128(rho + bytes([col, row])))
    coeffs = []
    while len(coeffs) < N:
        value = next(stream) | (next(stream) << 8) | ((next(stream) & 127) << 16)
        if value < Q:
            coeffs.append(value)
    return coeffs


def small_poly(rho_prime, index):
    stream = xof_bytes(hashlib.shake_256(rho_prime + index.to_bytes(2, 'little')))
    coeffs = []
    for octet in stream:
        for nibble in (octet & 15, octet >> 4):
            if nibble < 15:
                coeffs.append(2 - nibble % 5)
                if len(coeffs) == N:
                    return coeffs


def ntt(coeffs):
    values = list(coeffs)
    root = 0
    width = N // 2
    while width:
        for start in range(0, N, 2 * width):
            root += 1
            for i in range(start, start + width):
                a, b = values[i], ZETAS[root] * values[i + width]
                values[i], values[i + width] = (a + b) % Q, (a - b) % Q
        width //= 2
    return values


def inverse_ntt(coeffs):
    values = list(coeffs)
    root, width = N, 1
    while width < N:
        for start in range(0, N, 2 * width):
            root -= 1
            for i in range(start, start + width):
                a, b = values[i], values[i + width]
                values[i] = (a + b) % Q
                values[i + width] = ((b - a) * ZETAS[root]) % Q
        width *= 2
    scale = pow(N, -1, Q)
    return [v * scale % Q for v in values]


def pack(values, width):
    out = bytearray()
    acc = bits = 0
    for value in values:
        if not 0 <= value < (1 << width):
            raise ValueError('coefficient outside packing range')
        acc |= value << bits
        bits += width
        while bits >= 8:
            out.append(acc & 255)
            acc >>= 8
            bits -= 8
    if bits:
        raise ValueError('incomplete final byte')
    return bytes(out)


def expand(seed):
    if len(seed) != 32:
        raise ValueError('ML-DSA-44 key generation requires 32 seed bytes')
    expanded = hashlib.shake_256(seed + bytes([4, 4])).digest(128)
    rho, rho_prime, key = expanded[:32], expanded[32:96], expanded[96:]
    small = [small_poly(rho_prime, i) for i in range(8)]
    transformed = [ntt(p) for p in small[:4]]
    high_bits, low_bits = [], []
    for row in range(4):
        products = [0] * N
        for col, vector in enumerate(transformed):
            for i, entry in enumerate(matrix_entry(rho, row, col)):
                products[i] += entry * vector[i]
        for product, error in zip(inverse_ntt(products), small[4 + row]):
            value = (product + error) % Q
            high = (value + 4095) >> 13
            high_bits.append(high)
            low_bits.append(value - (high << 13))
    public = rho + pack(high_bits, 10)
    tr = hashlib.shake_256(public).digest(64)
    secret = (rho + key + tr + pack((2 - c for p in small for c in p), 3)
              + pack((4096 - c for c in low_bits), 13))
    return public, secret


def loaded_oqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        columns = line.split(maxsplit=5)
        if len(columns) == 6 and Path(columns[5]).name.startswith('liboqs.so'):
            paths.add(columns[5])
    if len(paths) != 1:
        raise RuntimeError(f'expected one mapped liboqs shared object, found {paths}')
    return ctypes.CDLL(paths.pop())


def enroll(directory):
    library = loaded_oqs()
    callback_type = ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_size_t)
    active_seed = None
    draws = []

    @callback_type
    def fixture_entropy(destination, count):
        if active_seed is None or draws or count != len(active_seed):
            os._exit(75)
        ctypes.memmove(destination, active_seed, count)
        draws.append(count)

    install = library.OQS_randombytes_custom_algorithm
    install.argtypes, install.restype = [callback_type], None
    install(fixture_entropy)
    for index, seed in enumerate(SEEDS):
        draws.clear()
        active_seed = seed
        with oqs.Signature(ALG) as signer:
            public = bytes(signer.generate_keypair())
            secret = bytes(signer.export_secret_key())
        active_seed = None
        assert draws == [32], (index, draws)
        ref_public, ref_secret = expand(seed)
        assert (ref_public, ref_secret) == (public, secret), ('native key mismatch', index)
        # Only the public enrollment crosses the process boundary.
        (directory / f'{index}.pk').write_bytes(public)


def main():
    if not __debug__:
        raise RuntimeError('run without Python optimization so all checks execute')
    if len(sys.argv) == 3 and sys.argv[1] == '--enroll':
        enroll(Path(sys.argv[2]))
        return
    assert len(set(SEEDS)) == len(SEEDS)
    for bad in (bytes(31), bytes(33)):
        try:
            expand(bad)
        except ValueError:
            continue
        raise AssertionError('invalid seed width accepted')
    test_poly = [(i * i + 17 * i + 9) % Q for i in range(N)]
    assert inverse_ntt(ntt(test_poly)) == test_poly
    corpus = hashlib.sha256()
    sizes = set()
    signed = wrong_seed_rejected = wrong_payment_rejected = 0
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        subprocess.run([sys.executable, str(Path(__file__).resolve()), '--enroll', tmp],
                       check=True, stdout=subprocess.DEVNULL)
        for index, seed in enumerate(SEEDS):
            enrolled = (directory / f'{index}.pk').read_bytes()
            restored, secret = expand(seed)
            assert restored == enrolled
            corpus.update(enrolled)
            payment = hashlib.sha256(b'Sitoshi recovery payment fixture' + bytes([index])).digest()
            changed = bytes([payment[0] ^ 1]) + payment[1:]
            with oqs.Signature(ALG, secret_key=secret) as signer:
                sig = signer.sign(payment)
            other_seed = bytes([seed[0] ^ 1]) + seed[1:]
            other_public, other_secret = expand(other_seed)
            assert other_public != enrolled
            with oqs.Signature(ALG, secret_key=other_secret) as other:
                other_sig = other.sign(payment)
            with oqs.Signature(ALG) as verifier:
                assert verifier.verify(payment, sig, enrolled)
                assert verifier.verify(payment, other_sig, other_public)
                assert not verifier.verify(payment, other_sig, enrolled)
                assert not verifier.verify(changed, sig, enrolled)
            signed += 1
            wrong_seed_rejected += 1
            wrong_payment_rejected += 1
            sizes.add((len(seed), len(secret), len(enrolled), len(sig)))
    assert sizes == {(32, 2560, 1312, 2420)}
    seed_bytes, expanded_bytes, public_bytes, sig_bytes = sizes.pop()
    print(json.dumps({
        'status': 'PASS', 'scheme': ALG, 'liboqs': oqs.oqs_version(),
        'native_keypairs_compared_byte_for_byte': len(SEEDS),
        'fresh_payments_verified_after_enrollment_process_exit': signed,
        'other_seed_signatures_rejected': wrong_seed_rejected,
        'changed_payments_rejected': wrong_payment_rejected,
        'invalid_seed_lengths_rejected': [31, 33],
        'seed_bytes': seed_bytes, 'expanded_secret_bytes': expanded_bytes,
        'secret_backup_payload_bytes_saved': expanded_bytes - seed_bytes,
        'public_key_bytes': public_bytes, 'signature_bytes': sig_bytes,
        'ordered_enrolled_public_keys_sha256': corpus.hexdigest(),
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'scope': 'Recovery-key material only. Public synthetic seeds and payment digests. Branch backup, enrollment metadata, backup encryption, physical signer leakage and Bitcoin transaction execution are outside this measurement.'
    }, sort_keys=True))


if __name__ == '__main__':
    main()
