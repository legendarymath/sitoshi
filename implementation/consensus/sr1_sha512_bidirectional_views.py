"""Measure the AND-view component of a bidirectional BIP-32 master HMAC circuit.

Run from the repository root with Python 3 and NumPy. Each bit of a Python
integer is one independent three-party evaluation. Lanes 0..382 use the
correct seed. Lane 383 flips one seed bit. Only honest lanes are serialized.
The public digest specializes the circuit. Each cut compares all eight words.
No Fiat-Shamir transcript, commitments or full proof are generated here.
"""

import hashlib
import hmac
import json
import math
import os
import platform
import secrets
from pathlib import Path
from tempfile import NamedTemporaryFile

import numpy as np


ROUNDS = 383
LANES = ROUNDS + 1
MASK = (1 << LANES) - 1
WORD_MASK = (1 << 64) - 1
CUTS = (0, 1, 2, 4, 8, 16)
DATA = Path('benchmarks/sr1_sha512_bidirectional_views.json')


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        m = (lo + hi) // 2
        if m ** 3 <= n:
            lo = m
        else:
            hi = m
    return lo


def constants():
    primes = []
    n = 2
    while len(primes) < 80:
        if all(n % p for p in primes if p * p <= n):
            primes.append(n)
        n += 1
    iv = [math.isqrt(p << 128) & WORD_MASK for p in primes[:8]]
    k = [cube_root(p << 192) & WORD_MASK for p in primes]
    require(iv[0] == 0x6a09e667f3bcc908 and k[-1] == 0x6c44198c4a475817, 'SHA-512 constants')
    return iv, k


IV, K = constants()


def word(n):
    return tuple((n >> i) & 1 for i in range(64))


def public_words(block):
    require(len(block) % 8 == 0, 'unaligned words')
    return tuple(word(int.from_bytes(block[i:i+8], 'big')) for i in range(0, len(block), 8))


def xor(x, y):
    if isinstance(x, int) and isinstance(y, int):
        return x ^ y
    if isinstance(y, int):
        x, y = y, x
    if isinstance(x, int):
        return (y[0] ^ MASK, y[1], y[2]) if x else y
    if x is y:
        return 0
    return tuple(a ^ b for a, b in zip(x, y))


class Views:
    def __init__(self):
        self.gate_rows = bytearray()

    def share(self, bits):
        a, b = secrets.randbits(LANES), secrets.randbits(LANES)
        return a, b, a ^ b ^ bits

    def both(self, x, y):
        if isinstance(x, int):
            return y if x else 0
        if isinstance(y, int):
            return x if y else 0
        if x is y:
            return x
        r = tuple(secrets.randbits(LANES) for _ in range(3))
        z = []
        for i in range(3):
            j = (i + 1) % 3
            z.append((x[i] & y[i]) ^ (x[i] & y[j]) ^ (x[j] & y[i]) ^ r[i] ^ r[j])
        self.gate_rows.extend(z[0].to_bytes(LANES // 8, 'little'))
        return tuple(z)

    def majority(self, x, y, z):
        return xor(x, self.both(xor(x, y), xor(x, z)))

    def add(self, a, b, carry=0):
        out = []
        for i, (x, y) in enumerate(zip(a, b)):
            xy = xor(x, y)
            out.append(xor(xy, carry))
            if i < 63:
                carry = xor(x, self.both(xy, xor(x, carry)))
        return tuple(out)

    def sum_words(self, *args):
        acc = args[0]
        for arg in args[1:]:
            acc = self.add(acc, arg)
        return acc

    def sub(self, a, b):
        return self.add(a, tuple(xor(1, x) for x in b), 1)

    def encode(self):
        rows = np.frombuffer(self.gate_rows, dtype=np.uint8).reshape(-1, LANES // 8)
        bits = np.unpackbits(rows, axis=1, bitorder='little')[:, :ROUNDS].T
        packed = np.packbits(bits, axis=1, bitorder='little')
        require(np.array_equal(np.unpackbits(packed, axis=1, count=len(rows), bitorder='little'), bits), 'view readback')
        return len(rows), packed.tobytes()


def sigma(x, a, b, c, shift=False):
    last = x[c:] + (0,) * c if shift else x[c:] + x[:c]
    return tuple(xor(xor(x[(i+a) % 64], x[(i+b) % 64]), last[i]) for i in range(64))


def schedule(v, block):
    w = list(block)
    require(len(w) == 16, 'SHA-512 block length')
    for t in range(16, 80):
        w.append(v.sum_words(w[t-16], sigma(w[t-15], 1, 8, 7, True), w[t-7], sigma(w[t-2], 19, 61, 6, True)))
    return w


def e_term(v, e, f, g, t, w):
    ch = tuple(xor(z, v.both(x, xor(y, z))) for x, y, z in zip(e, f, g))
    return v.sum_words(sigma(e, 14, 18, 41), ch, word(K[t]), w[t])


def a_term(v, a, b, c):
    maj = tuple(v.majority(x, y, z) for x, y, z in zip(a, b, c))
    return v.add(sigma(a, 28, 34, 39), maj)


def forward(v, state, w, t):
    a, b, c, d, e, f, g, h = state
    t1 = v.add(h, e_term(v, e, f, g, t, w))
    return (v.add(t1, a_term(v, a, b, c)), a, b, c, v.add(d, t1), e, f, g)


def backward(v, state, w, t):
    next_a, a, b, c, next_e, e, f, g = state
    t1 = v.sub(next_a, a_term(v, a, b, c))
    d = v.sub(next_e, t1)
    h = v.sub(t1, e_term(v, e, f, g, t, w))
    return a, b, c, d, e, f, g, h


def compress(v, initial, block):
    state = initial
    w = schedule(v, block)
    for t in range(80):
        state = forward(v, state, w, t)
    return tuple(v.add(a, b) for a, b in zip(initial, state))


def public_midstates():
    v = Views()
    key = b'Bitcoin seed'.ljust(128, b'\0')
    initial = tuple(map(word, IV))
    states = [compress(v, initial, public_words(bytes(b ^ pad for b in key))) for pad in (0x36, 0x5c)]
    require(len(v.gate_rows) == 0, 'public precomputation billed private gates')
    return states


def reveal(bit):
    if isinstance(bit, int):
        return MASK if bit else 0
    return bit[0] ^ bit[1] ^ bit[2]


def measure(seed, flip_bit, suffix, midstates):
    v = Views()
    inner_iv, outer_iv = midstates
    target = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    changed = bytearray(seed)
    changed[flip_bit // 8] ^= 1 << (flip_bit % 8)
    require(hmac.digest(b'Bitcoin seed', changed, 'sha512') != target, 'negative oracle')
    secret = []
    for good, bad in zip(public_words(seed), public_words(changed)):
        secret.append(tuple(v.share(((1 << ROUNDS) - 1) * x | (y << ROUNDS)) for x, y in zip(good, bad)))
    padding = public_words(b'\x80' + bytes(47) + (192 * 8).to_bytes(16, 'big'))
    digest = compress(v, inner_iv, tuple(secret) + padding)
    w = schedule(v, digest + padding)
    left = outer_iv
    for t in range(80 - suffix):
        left = forward(v, left, w, t)
    right = tuple(v.sub(d, iv) for d, iv in zip(public_words(target), outer_iv))
    for t in reversed(range(80 - suffix, 80)):
        right = backward(v, right, w, t)
    mismatch = 0
    for a, b in zip(left, right):
        for x, y in zip(a, b):
            mismatch |= reveal(xor(x, y))
    require(mismatch == 1 << ROUNDS, f'cut {suffix}: oracle or mutation disagreement')
    gates, serialized = v.encode()
    require(len(serialized) == ROUNDS * ((gates + 7) // 8), 'serialized length')
    return {'reverse_rounds': suffix, 'and_gates': gates, 'view_bytes': len(serialized),
            'block_wu_left_after_view_bytes_only': 4_000_000 - len(serialized),
            'view_sha256': hashlib.sha256(serialized).hexdigest()}


def main():
    midstates = public_midstates()
    fixtures = []
    for name, seed, flip in [('ascending', bytes(range(64)), 0), ('hashed', hashlib.sha512(b'SR1 split test').digest(), 511)]:
        rows = [measure(seed, flip, cut, midstates) for cut in CUTS]
        for row in rows:
            row['bytes_saved_vs_same_forward_circuit'] = rows[0]['view_bytes'] - row['view_bytes']
        fixtures.append({'fixture': name, 'mutated_seed_bit': flip, 'rows': rows})
    report = {'status': 'PASS', 'python': platform.python_version(), 'numpy': np.__version__,
              'machine': platform.machine(), 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'honest_repetitions_per_cut': ROUNDS, 'checked_state_bits': 512, 'fixtures': fixtures,
              'encoding': 'One party AND output per emitted nonlinear gate, LSB first, each repetition byte-aligned.',
              'scope': 'Specialized circuit for a public full BIP-32 master digest. Counts cover the implemented evaluators. Masking is freshly randomized. The signed headroom treats each view byte as one witness WU and excludes all other data. Full protocol size, quantum soundness and wallet spend binding remain unmeasured.'}
    DATA.parent.mkdir(parents=True, exist_ok=True)
    tmp = None
    try:
        with NamedTemporaryFile(mode='w', dir=DATA.parent, delete=False, encoding='utf-8') as out:
            tmp = Path(out.name)
            json.dump(report, out, indent=2, sort_keys=True)
            out.write('\n')
        require(json.loads(tmp.read_text(encoding='utf-8')) == report, 'dataset readback')
        os.replace(tmp, DATA)
    finally:
        if tmp is not None:
            tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATA), 'dataset_sha256': hashlib.sha256(DATA.read_bytes()).hexdigest(),
                      'cuts': CUTS, 'view_bytes_by_fixture': {f['fixture']: [r['view_bytes'] for r in f['rows']] for f in fixtures}}))


if __name__ == '__main__':
    main()
