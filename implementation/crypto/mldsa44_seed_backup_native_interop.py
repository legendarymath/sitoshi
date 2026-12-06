"""ML-DSA-44 wallet seed restoration against native liboqs.

Public interoperability fixtures only. The Python arithmetic has data-dependent
control flow. The deterministic RNG lives only in a disposable keygen worker.
The parent uses the normal liboqs signing RNG. Timings describe this host.
"""

import ctypes
import itertools
import json
import os
import statistics
import subprocess
import sys
import time
from hashlib import sha256, shake_128, shake_256
from pathlib import Path

import oqs


ALG = 'ML-DSA-44'
Q = 8380417
N = 256
K = L = 4
D = 13
SEEDS = (bytes(32), bytes([1]) + bytes(31), bytes(range(32)),
         bytes(range(31)) + bytes([31 ^ 128]))
ZETAS = [pow(1753, int(format(i, '08b')[::-1], 2), Q) for i in range(N)]


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def xof_octets(xof):
    size = xof.block_size
    start = 0
    while True:
        yield from xof.digest(size)[start:]
        start, size = size, 2 * size


def matrix_poly(rho, row, col):
    octets = xof_octets(shake_128(rho + bytes([col, row])))
    out = []
    while len(out) < N:
        candidate = int.from_bytes(bytes(itertools.islice(octets, 3)), 'little') & 0x7fffff
        if candidate < Q:
            out.append(candidate)
    return out


def small_poly(rhoprime, nonce):
    out = []
    for byte in xof_octets(shake_256(rhoprime + nonce.to_bytes(2, 'little'))):
        for nibble in (byte & 15, byte >> 4):
            if nibble < 15:
                out.append(2 - nibble % 5)
                if len(out) == N:
                    return out


def ntt(poly):
    a = list(poly)
    index = 0
    span = N // 2
    while span:
        for start in range(0, N, 2 * span):
            index += 1
            for j in range(start, start + span):
                u, v = a[j], ZETAS[index] * a[j + span]
                a[j], a[j + span] = (u + v) % Q, (u - v) % Q
        span //= 2
    return a


def inverse_ntt(poly):
    a = list(poly)
    index = N
    span = 1
    while span < N:
        for start in range(0, N, 2 * span):
            index -= 1
            for j in range(start, start + span):
                u, v = a[j], a[j + span]
                a[j] = (u + v) % Q
                a[j + span] = (v - u) * ZETAS[index] % Q
        span *= 2
    scale = pow(N, -1, Q)
    return [x * scale % Q for x in a]


def pack(poly, width):
    require(len(poly) == N and all(0 <= x < 1 << width for x in poly), 'packing range')
    word = sum(x << (width * j) for j, x in enumerate(poly))
    return word.to_bytes(N * width // 8, 'little')


def expand_seed(seed):
    require(len(seed) == 32, 'seed length')
    expanded = shake_256(seed + bytes([K, L])).digest(128)
    rho, rhoprime, signing_seed = expanded[:32], expanded[32:96], expanded[96:]
    small = [small_poly(rhoprime, i) for i in range(L + K)]
    s1_ntt = [ntt(poly) for poly in small[:L]]
    high, low = [], []
    for row in range(K):
        acc = [0] * N
        for col in range(L):
            entry = matrix_poly(rho, row, col)
            acc = [(old + a * s) % Q for old, a, s in zip(acc, entry, s1_ntt[col])]
        t = [(a + b) % Q for a, b in zip(inverse_ntt(acc), small[L + row])]
        t1 = [(x + (1 << (D - 1)) - 1) >> D for x in t]
        t0 = [x - (h << D) for x, h in zip(t, t1)]
        high.append(pack(t1, 10))
        low.append(pack([(1 << (D - 1)) - x for x in t0], D))
    pk = rho + b''.join(high)
    sk = rho + signing_seed + shake_256(pk).digest(64)
    sk += b''.join(pack([2 - x for x in poly], 3) for poly in small)
    return pk, sk + b''.join(low)


def loaded_oqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and fields[5].startswith('/'):
            path = Path(fields[5])
            if path.name == 'liboqs.so' or path.name.startswith('liboqs.so.'):
                paths.add(str(path.resolve()))
    require(len(paths) == 1, 'expected one mapped liboqs shared object')
    return ctypes.CDLL(paths.pop())


def native_worker(vector):
    seed = SEEDS[vector]
    calls = []
    callback_type = ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_size_t)

    @callback_type
    def supply_public_vector(dest, size):
        calls.append(size)
        if size == len(seed):
            ctypes.memmove(dest, seed, size)
        else:
            ctypes.memset(dest, 0, size)

    with oqs.Signature(ALG) as signer:
        lib = loaded_oqs()
        install = lib.OQS_randombytes_custom_algorithm
        install.argtypes = [callback_type]
        install.restype = None
        restore = lib.OQS_randombytes_switch_algorithm
        restore.argtypes = [ctypes.c_char_p]
        restore.restype = ctypes.c_int
        install(supply_public_vector)
        try:
            pk = signer.generate_keypair()
            sk = signer.export_secret_key()
        finally:
            require(restore(b'system') == 0, 'restore native RNG')
        require(calls == [len(seed)], f'unexpected native entropy requests {calls}')
    print('PUBLIC_VECTOR ' + json.dumps([pk.hex(), sk.hex()]))


def native_vector(index):
    proc = subprocess.run([sys.executable, os.path.abspath(__file__), '--public-vector', str(index)],
                          capture_output=True, text=True, timeout=30)
    require(proc.returncode == 0, 'native keygen worker failed ' + proc.stderr[-2000:])
    records = [s.removeprefix('PUBLIC_VECTOR ') for s in proc.stdout.splitlines()
               if s.startswith('PUBLIC_VECTOR ')]
    require(len(records) == 1, 'missing native comparison vector')
    return tuple(bytes.fromhex(x) for x in json.loads(records[0]))


def main():
    require(inverse_ntt(ntt(list(range(N)))) == list(range(N)), 'NTT round trip')
    native = [native_vector(i) for i in range(len(SEEDS))]
    require(len({pk for pk, _ in native}) == len(SEEDS), 'distinct fixture public keys')
    rows = []
    for i, seed in enumerate(SEEDS):
        started = time.process_time_ns()
        pk, sk = expand_seed(seed)
        expansion_ns = time.process_time_ns() - started
        require(pk == native[i][0], f'vector {i} public key mismatch')
        require(sk == native[i][1], f'vector {i} expanded secret key mismatch')
        # A fresh public test intent. This exercises wallet key recovery, not Script.
        destination = sha256(b'Sitoshi fixture recipient' + bytes([i])).digest()
        amount = (100000 + i).to_bytes(8, 'little')
        intent = b'Sitoshi/ML-DSA-44/restore/v1' + os.urandom(32) + destination + amount
        changed_amount = intent[:-8] + (100001 + i).to_bytes(8, 'little')
        with oqs.Signature(ALG, secret_key=sk) as signer, oqs.Signature(ALG) as verifier:
            signature = signer.sign(intent)
            require(verifier.verify(intent, signature, native[i][0]), 'restored signature rejected')
            require(not verifier.verify(changed_amount, signature, pk), 'changed amount accepted')
            require(not verifier.verify(intent, signature, native[i ^ 1][0]), 'other backup accepted')
        rows.append({'vector': i, 'public_key_sha256': sha256(pk).hexdigest(),
                     'backup_B': len(seed), 'expanded_sk_B': len(sk), 'pk_B': len(pk),
                     'signature_B': len(signature), 'secret_payload_B_saved': len(sk) - len(seed),
                     'reference_expansion_cpu_ns': expansion_ns})
    print(json.dumps({'status': 'PASS', 'scheme': ALG, 'rows': rows,
                      'reference_expansion_median_cpu_ns': statistics.median(
                          r['reference_expansion_cpu_ns'] for r in rows),
                      'scope': 'Public fixtures. Byte savings cover the secret payload only. Python timing is for the independent decoder on the pod. Physical wallet timing, backup authentication and derivation metadata are separate.'}, sort_keys=True))


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == '--public-vector':
        native_worker(int(sys.argv[2]))
    elif len(sys.argv) == 1:
        main()
    else:
        raise SystemExit('unexpected arguments')
