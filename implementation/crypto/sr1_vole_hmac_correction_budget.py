"""Measure the correction field for a VOLE-style SR-1 circuit on synthetic data.

This is a circuit and authenticated-equation test. The local simulator supplies
both sides of the correlations. It produces no transferable proof. Its public,
deterministic test tapes must never be used to authenticate a real wallet.
"""
import hashlib
import hmac
import json
import math
import time
from pathlib import Path


LIMIT = 30_000
MASK64 = (1 << 64) - 1
MASK256 = (1 << 256) - 1
MODULUS = (1 << 256) | 0x425


def check(ok, message):
    if not ok:
        raise ValueError(message)


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def constants():
    primes = []
    n = 2
    while len(primes) < 80:
        if all(n % p for p in primes if p * p <= n):
            primes.append(n)
        n += 1
    iv = [math.isqrt(p << 128) & MASK64 for p in primes[:8]]
    rounds = [cube_root(p << 192) & MASK64 for p in primes]
    return iv, rounds


class Circuit:
    def __init__(self):
        self.nodes = [('C', 0, 0), ('C', 1, 0)]
        self.slots = []

    def node(self, kind, x=0, y=0):
        i = len(self.nodes)
        self.nodes.append((kind, x, y))
        if kind in ('I', 'A'):
            self.slots.append(i)
        return i

    def xor(self, x, y):
        if x == y:
            return 0
        if not x or not y:
            return x or y
        return self.node('X', x, y)

    def product(self, x, y):
        if not x or not y:
            return 0
        if x == y or y == 1:
            return x
        if x == 1:
            return y
        return self.node('A', x, y)

    def full_adder(self, x, y, carry, keep_carry):
        xy = self.xor(x, y)
        s = self.xor(xy, carry)
        if not keep_carry:
            return s, 0
        return s, self.xor(y, self.product(xy, self.xor(y, carry)))

    def add(self, *terms):
        words = list(terms)
        while len(words) > 2:
            a, b, c = words[:3]
            sums, carries = [], [0]
            for i in range(64):
                s, carry = self.full_adder(a[i], b[i], c[i], i < 63)
                sums.append(s)
                if i < 63:
                    carries.append(carry)
            words = words[3:] + [sums, carries]
        out, carry = [], 0
        for i, (x, y) in enumerate(zip(*words)):
            s, carry = self.full_adder(x, y, carry, i < 63)
            out.append(s)
        return out

    def sigma(self, w, a, b, c, shift=False):
        third = w[c:] + ([0] * c if shift else w[:c])
        return [self.xor(self.xor(w[(i+a) % 64], w[(i+b) % 64]), third[i]) for i in range(64)]

    def compress(self, state, block, keys):
        schedule = list(block)
        for t in range(16, 80):
            s0 = self.sigma(schedule[t-15], 1, 8, 7, True)
            s1 = self.sigma(schedule[t-2], 19, 61, 6, True)
            schedule.append(self.add(schedule[t-16], s0, schedule[t-7], s1))
        a, b, c, d, e, f, g, h = state
        for t in range(80):
            ch = [self.xor(z, self.product(x, self.xor(y, z))) for x, y, z in zip(e, f, g)]
            maj = [self.xor(x, self.product(self.xor(x, y), self.xor(x, z))) for x, y, z in zip(a, b, c)]
            t1 = self.add(h, self.sigma(e, 14, 18, 41), ch, keys[t], schedule[t])
            t2 = self.add(self.sigma(a, 28, 34, 39), maj)
            a, b, c, d, e, f, g, h = self.add(t1, t2), a, b, c, self.add(d, t1), e, f, g
        return [self.add(x, y) for x, y in zip(state, (a, b, c, d, e, f, g, h))]


def word(n):
    return [(n >> i) & 1 for i in range(64)]


def build():
    circ = Circuit()
    iv, keys = constants()
    iv, keys = list(map(word, iv)), list(map(word, keys))
    public_key = b'Bitcoin seed'.ljust(128, b'\0')
    states = []
    for pad in (0x36, 0x5c):
        block = bytes(b ^ pad for b in public_key)
        words = [word(int.from_bytes(block[i:i+8], 'big')) for i in range(0, 128, 8)]
        states.append(circ.compress(iv, words, keys))
    check(len(circ.nodes) == 2, 'public prefix failed constant folding')
    seed = [[circ.node('I') for _ in range(64)] for _ in range(8)]
    tail = [word(1 << 63)] + [word(0) for _ in range(6)] + [word(192 * 8)]
    inner = circ.compress(states[0], seed + tail, keys)
    cut = len(circ.slots)
    outer = circ.compress(states[1], inner + tail, keys)
    return circ, [i for w in outer for i in w], cut


def bits(data):
    out = []
    for i in range(0, len(data), 8):
        x = int.from_bytes(data[i:i+8], 'big')
        out.extend((x >> j) & 1 for j in range(64))
    return out


def evaluate(circ, seed):
    inputs = iter(bits(seed))
    values = bytearray([0, 1])
    for kind, x, y in circ.nodes[2:]:
        if kind == 'I':
            values.append(next(inputs))
        elif kind == 'X':
            values.append(values[x] ^ values[y])
        else:
            values.append(values[x] & values[y])
    return values


def multiply(a, b):
    # Carryless nibble products followed by x^256 = x^10 + x^5 + x^2 + 1.
    multiples = [0, a]
    for shift in (1, 2, 3):
        v = a << shift
        multiples += [x ^ v for x in multiples]
    product = 0
    for byte in b.to_bytes(32, 'big'):
        product = (product << 8) ^ (multiples[byte >> 4] << 4) ^ multiples[byte & 15]
    while product >> 256:
        hi = product >> 256
        product = (product & MASK256) ^ hi ^ (hi << 2) ^ (hi << 5) ^ (hi << 10)
    return product


def poly_mod(a, b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def test_field():
    x = 2
    for i in range(1, 257):
        x = multiply(x, x)
        if i == 128:
            a, b = MODULUS, x ^ 2
            while b:
                a, b = b, poly_mod(a, b)
            check(a == 1, 'reducible field polynomial')
    check(x == 2, 'failed Frobenius test')
    for i in range(12):
        a, b = fields('multiply-test-' + str(i), 2)
        raw = 0
        for j in range(256):
            if (b >> j) & 1:
                raw ^= a << j
        check(multiply(a, b) == poly_mod(raw, MODULUS), 'field multiplication mismatch')


def tape(label, n):
    return hashlib.shake_256(b'Sitoshi/SR1/correction-test/v1/' + label.encode()).digest(n)


def fields(label, n):
    data = tape(label, 32 * n)
    return [int.from_bytes(data[i:i+32], 'little') for i in range(0, len(data), 32)]


def bit(buf, i):
    return (buf[i >> 3] >> (i & 7)) & 1


def prover_check(circ, outputs, values, slot_tags, weights):
    tags = [0, 0]
    slots, coeff = iter(slot_tags), iter(weights)
    a0, a1 = 0, 0
    for kind, x, y in circ.nodes[2:]:
        if kind == 'X':
            tags.append(tags[x] ^ tags[y])
            continue
        t = next(slots)
        tags.append(t)
        if kind == 'A':
            w = next(coeff)
            a0 ^= multiply(w, multiply(tags[x], tags[y]))
            cross = t ^ (tags[y] if values[x] else 0) ^ (tags[x] if values[y] else 0)
            a1 ^= multiply(w, cross)
    for i in outputs:
        a1 ^= multiply(next(coeff), tags[i])
    return a0, a1


def receiver_check(circ, outputs, target, corrected, raw_keys, weights, delta, msg):
    n = len(circ.slots)
    if len(corrected) != (n + 7) // 8 or (n % 8 and corrected[-1] >> (n % 8)):
        return False
    keys = [0, delta]
    coeff = iter(weights)
    acc, linear, slot = 0, 0, 0
    for kind, x, y in circ.nodes[2:]:
        if kind == 'X':
            keys.append(keys[x] ^ keys[y])
            continue
        q = raw_keys[slot] ^ (delta if bit(corrected, slot) else 0)
        slot += 1
        keys.append(q)
        if kind == 'A':
            w = next(coeff)
            acc ^= multiply(w, multiply(keys[x], keys[y]))
            linear ^= multiply(w, q)
    for i, expected in zip(outputs, target, strict=True):
        linear ^= multiply(next(coeff), keys[i] ^ (delta if expected else 0))
    a0, a1 = msg
    return acc ^ multiply(delta, linear) == a0 ^ multiply(delta, a1)


def main():
    test_field()
    circ, outputs, cut = build()
    seeds = [bytes(64), bytes([255]) * 64, bytes(range(64)), bytes(reversed(range(64)))]
    seeds += [tape('seed-' + str(i), 64) for i in range(4)]
    for seed in seeds:
        values = evaluate(circ, seed)
        target = bits(hmac.digest(b'Bitcoin seed', seed, 'sha512'))
        check([values[i] for i in outputs] == target, 'HMAC oracle mismatch')
    n = len(circ.slots)
    gates = n - 512
    check(sum(k == 'A' for k, _, _ in circ.nodes) == gates, 'slot accounting')
    delta, = fields('synthetic-receiver-delta', 1)
    check(delta != 0, 'zero test delta')
    tags = fields('synthetic-sender-tags', n)
    masks = tape('synthetic-mask-bits', (n + 7) // 8)
    raw_keys = [t ^ (delta if bit(masks, j) else 0) for j, t in enumerate(tags)]
    corrected = bytearray(len(masks))
    for j, i in enumerate(circ.slots):
        corrected[j >> 3] |= (values[i] ^ bit(masks, j)) << (j & 7)
    weights = fields('synthetic-equation-weights', gates + len(outputs))
    start = time.thread_time_ns()
    msg = prover_check(circ, outputs, values, tags, weights)
    prover_ns = time.thread_time_ns() - start
    def accepts(correction, digest, message):
        return receiver_check(circ, outputs, digest, correction, raw_keys, weights, delta, message)
    start = time.thread_time_ns()
    check(accepts(corrected, target, msg), 'honest checks disagree')
    verifier_ns = time.thread_time_ns() - start
    bad = corrected.copy()
    bad[0] ^= 1
    bad_digest = target.copy()
    bad_digest[-1] ^= 1
    controls = {
        'seed_correction_bit': not accepts(bad, target, msg),
        'public_digest_bit': not accepts(corrected, bad_digest, msg),
        'check_message_bit': not accepts(corrected, target, (msg[0] ^ 1, msg[1])),
        'trailing_byte': not accepts(corrected + b'\0', target, msg),
    }
    check(all(controls.values()), 'negative control accepted')
    print(json.dumps({
        'status': 'PASS', 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'independent_hmac_vectors': len(seeds), 'seed_bits': 512, 'digest_bits': len(outputs),
        'inner_and_gates': cut - 512, 'outer_and_gates': n - cut, 'correction_bits': n,
        'serialized_correction_bytes': len(corrected), 'unused_final_byte_bits': (-n) % 8,
        'remaining_bytes_after_corrections_alone': LIMIT - 1 - len(corrected),
        'diagnostic_field_elements': 2, 'prover_equation_thread_ns': prover_ns,
        'receiver_equation_thread_ns': verifier_ns, 'controls_rejected': controls,
        'complete_transparent_proof_bytes': None, 'quantum_soundness_bits': None,
        'scope': 'One fixed 64-byte BIP-32 master seed relation. Correction bytes apply to this circuit and encoding. The field messages are unblinded diagnostics. Commitments, correlation generation, zero-knowledge blinding, Fiat-Shamir security, derivation paths and Bitcoin spend binding are outside the measurement.'
    }, sort_keys=True))


if __name__ == '__main__':
    main()
