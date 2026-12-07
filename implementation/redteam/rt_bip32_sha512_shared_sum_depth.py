"""Compare materializing SHA-512 T1 with carrying its two words into both consumers."""

import hashlib
import hmac
import json
from math import isqrt

from z3 import BitVecs, Concat, Solver, ZeroExt, unsat


MASK64 = (1 << 64) - 1
SEEDS = [bytes(64), bytes([255]) * 64] + [
    hashlib.sha512(f'Sitoshi public shared-sum fixture {i}'.encode()).digest()
    for i in range(6)
]
LANES = (1 << len(SEEDS)) - 1


def cube_root(n):
    low, high = 0, 1 << ((n.bit_length() + 2) // 3)
    while high - low > 1:
        mid = (low + high) // 2
        if mid ** 3 <= n:
            low = mid
        else:
            high = mid
    return low


primes = []
number = 2
while len(primes) < 80:
    if all(number % p for p in primes if p * p <= number):
        primes.append(number)
    number += 1
IV = [isqrt(p << 128) & MASK64 for p in primes[:8]]
K = [cube_root(p << 192) & MASK64 for p in primes]


def prove_cell():
    a, b, c = BitVecs('a b c', 1)
    parity = a ^ b ^ c
    carry = a ^ ((a ^ b) & (a ^ c))
    solver = Solver()
    solver.add(Concat(carry, parity) != ZeroExt(1, a) + ZeroExt(1, b) + ZeroExt(1, c))
    if solver.check() != unsat:
        raise AssertionError('full-adder identity failed')


class Circuit:
    def __init__(self):
        self.nodes = [(0, 0, 'constant'), (0, 0, 'constant')]
        self.values = [0, LANES]
        self.depth = [0, 0]

    def input_bit(self, value):
        index = len(self.nodes)
        self.nodes.append((0, 0, 'input'))
        self.values.append(value)
        self.depth.append(0)
        return index

    def gate(self, op, a, b):
        if op == 'and':
            if a == 0 or b == 0:
                return 0
            if a == 1 or a == b:
                return b
            if b == 1:
                return a
            value = self.values[a] & self.values[b]
        else:
            if a == b:
                return 0
            if a == 0:
                return b
            if b == 0:
                return a
            value = self.values[a] ^ self.values[b]
        index = len(self.nodes)
        self.nodes.append((a, b, op))
        self.values.append(value)
        self.depth.append(max(self.depth[a], self.depth[b]) + int(op == 'and'))
        return index

    def xor(self, a, b):
        return [self.gate('xor', x, y) for x, y in zip(a, b)]

    def both(self, a, b):
        return [self.gate('and', x, y) for x, y in zip(a, b)]

    def majority(self, a, b, c):
        return self.xor(a, self.both(self.xor(a, b), self.xor(a, c)))

    def compress_three(self, a, b, c):
        ab = self.xor(a, b)
        carry = self.xor(a, self.both(ab, self.xor(a, c)))
        return self.xor(ab, c), [0] + carry[:-1]

    def add(self, a, b):
        bits = []
        carry = 0
        for i, (x, y) in enumerate(zip(a, b)):
            parity = self.gate('xor', x, y)
            bits.append(self.gate('xor', parity, carry))
            if i < 63:
                term = self.gate('and', parity, self.gate('xor', x, carry))
                carry = self.gate('xor', x, term)
        return bits

    def sigma(self, word, first, second, third, shift=False):
        def rotate(k):
            return word[k:] + word[:k]
        last = word[third:] + [0] * third if shift else rotate(third)
        return self.xor(self.xor(rotate(first), rotate(second)), last)

    def cost(self, words):
        outputs = [bit for word in words for bit in word]
        live = bytearray(len(self.nodes))
        for bit in outputs:
            live[bit] = 1
        ands = 0
        for i in range(len(live) - 1, 1, -1):
            if live[i]:
                left, right, op = self.nodes[i]
                live[left] = live[right] = 1
                ands += int(op == 'and')
        return {'logical_and_layers': max(self.depth[i] for i in outputs), 'live_and_gates': ands}


def word(value):
    return [(value >> i) & 1 for i in range(64)]


def public_block(data):
    assert len(data) == 128
    return [word(int.from_bytes(data[i:i + 8], 'big')) for i in range(0, 128, 8)]


def sha_block(circuit, state, block, delay_t1):
    w = list(block)
    for i in range(16, 80):
        small0 = circuit.sigma(w[i - 15], 1, 8, 7, shift=True)
        small1 = circuit.sigma(w[i - 2], 19, 61, 6, shift=True)
        w.append(circuit.add(circuit.add(w[i - 16], small0), circuit.add(w[i - 7], small1)))
    a, b, c, d, e, f, g, h = state
    for i in range(80):
        big0 = circuit.sigma(a, 28, 34, 39)
        big1 = circuit.sigma(e, 14, 18, 41)
        choice = circuit.xor(g, circuit.both(e, circuit.xor(f, g)))
        t2 = circuit.add(big0, circuit.majority(a, b, c))
        left, right = circuit.compress_three(h, word(K[i]), w[i])
        left, right = circuit.compress_three(left, right, choice)
        left, right = circuit.compress_three(left, right, big1)
        if delay_t1:
            new_e = circuit.add(*circuit.compress_three(left, right, d))
            new_a = circuit.add(*circuit.compress_three(left, right, t2))
        else:
            t1 = circuit.add(left, right)
            new_e = circuit.add(d, t1)
            new_a = circuit.add(t2, t1)
        a, b, c, d, e, f, g, h = new_a, a, b, c, new_e, e, f, g
    return [circuit.add(x, y) for x, y in zip(state, [a, b, c, d, e, f, g, h])]


def measure(delay_t1):
    circuit = Circuit()
    payload = []
    for offset in range(0, 64, 8):
        values = [int.from_bytes(seed[offset:offset + 8], 'big') for seed in SEEDS]
        payload.append([circuit.input_bit(sum(((v >> bit) & 1) << lane
                                             for lane, v in enumerate(values))) for bit in range(64)])
    iv = [word(x) for x in IV]
    key = b'Bitcoin seed'.ljust(128, b'\x00')
    tail = [word(1 << 63)] + [word(0) for _ in range(6)] + [word(192 * 8)]
    for pad in (0x36, 0x5c):
        prefix = public_block(bytes(x ^ pad for x in key))
        initial = sha_block(circuit, iv, prefix, delay_t1)
        payload = sha_block(circuit, initial, payload + tail, delay_t1)
    for lane, seed in enumerate(SEEDS):
        digest = b''.join(sum(((circuit.values[node] >> lane) & 1) << bit
                              for bit, node in enumerate(w)).to_bytes(8, 'big') for w in payload)
        if digest != hmac.digest(b'Bitcoin seed', seed, 'sha512'):
            raise AssertionError(f'HMAC mismatch in lane {lane}, delay_t1={delay_t1}')
    return circuit.cost(payload)


def main():
    prove_cell()
    materialized = measure(False)
    delayed = measure(True)
    delta = {name: delayed[name] - materialized[name] for name in delayed}
    print(json.dumps({'status': 'checked', 'full_adder_inequality_z3': 'unsat',
                      'full_hmac_vectors_per_layout': len(SEEDS), 'materialized_T1': materialized,
                      'delayed_T1': delayed, 'delayed_minus_materialized': delta,
                      'strict_depth_improvement': delta['logical_and_layers'] < 0,
                      'scope': 'BIP-32 master HMAC for 64-byte seeds. XOR is local. Independent ANDs can run in parallel. Counts use live gates after public constant folding and explicit wire reuse. Proof serialization, network time and block CPU are unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
