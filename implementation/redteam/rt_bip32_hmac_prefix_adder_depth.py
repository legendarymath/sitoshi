"""Measure live AND work and logical AND depth for the BIP-32 master HMAC.

Both circuits use the same SHA-512 equations, addition grouping, public
constants and seed wires. Only the carry network differs. Python's hmac is
an independent oracle. Z3 checks the very same adder graph used by SHA-512.
"""
from array import array
from collections import Counter
import hashlib
import hmac
import json
from math import isqrt

import z3


class Circuit:
    def __init__(self, mode):
        self.mode = mode
        self.nodes = [('constant', 0, 0), ('constant', 1, 0)]

    def node(self, op, a, b):
        wire = len(self.nodes)
        self.nodes.append((op, a, b))
        return wire

    def xor(self, a, b):
        if a == b:
            return 0
        if a == 0 or b == 0:
            return a or b
        return self.node('xor', a, b)

    def both(self, a, b):
        if a == 0 or b == 0:
            return 0
        if a == 1 or a == b:
            return b
        if b == 1:
            return a
        return self.node('and', a, b)

    def input_word(self, index):
        return [self.node('input', 64 * index + bit, 0) for bit in range(64)]

    def add(self, x, y):
        parity = [self.xor(a, b) for a, b in zip(x, y)]
        # The carry out of bit 63 is discarded in addition modulo 2^64.
        generate = [self.both(x[i], y[i]) for i in range(63)]
        propagate = parity[:63]
        if self.mode == 'ripple':
            for i in range(1, 63):
                generate[i] = self.xor(generate[i], self.both(propagate[i], generate[i - 1]))
        else:
            # Group generate and propagate are mutually exclusive. XOR thus
            # implements OR in each prefix composition over adjacent groups.
            for step in (1, 2, 4, 8, 16, 32):
                for hi in range(2 * step - 1, 63, 2 * step):
                    lo = hi - step
                    generate[hi] = self.xor(generate[hi], self.both(propagate[hi], generate[lo]))
                    propagate[hi] = self.both(propagate[hi], propagate[lo])
            for step in (16, 8, 4, 2, 1):
                for hi in range(3 * step - 1, 63, 2 * step):
                    lo = hi - step
                    generate[hi] = self.xor(generate[hi], self.both(propagate[hi], generate[lo]))
        return [parity[0]] + [self.xor(parity[i], generate[i - 1]) for i in range(1, 64)]


def prove_adder(mode):
    circuit = Circuit(mode)
    output = circuit.add(circuit.input_word(0), circuit.input_word(1))
    operands = z3.BitVecs('x y', 64)
    values = [z3.BitVecVal(0, 1), z3.BitVecVal(1, 1)]
    for op, a, b in circuit.nodes[2:]:
        if op == 'input':
            bit = a % 64
            value = z3.Extract(bit, bit, operands[a // 64])
        elif op == 'xor':
            value = values[a] ^ values[b]
        else:
            value = values[a] & values[b]
        values.append(value)
    actual = z3.Concat(*(values[i] for i in reversed(output)))
    solver = z3.SolverFor('QF_BV')
    solver.set(timeout=60000)
    solver.add(actual != operands[0] + operands[1])
    result = solver.check()
    if result != z3.unsat:
        raise RuntimeError(f'{mode} adder equivalence check returned {result}')


def word(n):
    return [(n >> bit) & 1 for bit in range(64)]


def public_words(data):
    assert len(data) % 8 == 0
    return [word(int.from_bytes(data[i:i + 8], 'big')) for i in range(0, len(data), 8)]


def integer_cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def sha_constants():
    primes = []
    n = 2
    while len(primes) < 80:
        if all(n % d for d in range(2, isqrt(n) + 1)):
            primes.append(n)
        n += 1
    # word() retains the low 64 bits of each scaled integer root.
    iv = [word(isqrt(p << 128)) for p in primes[:8]]
    constants = [word(integer_cube_root(p << 192)) for p in primes]
    return iv, constants


def sigma(circuit, x, first, second, third, shift=False):
    width = 64 - third
    result = []
    for i in range(64):
        last = 0 if shift and i >= width else x[(i + third) % 64]
        pair = circuit.xor(x[(i + first) % 64], x[(i + second) % 64])
        result.append(circuit.xor(pair, last))
    return result


def compress(circuit, state, block, constants):
    assert len(state) == 8 and len(block) == 16
    schedule = list(block)
    add, xor, both = circuit.add, circuit.xor, circuit.both
    for t in range(16, 80):
        small0 = sigma(circuit, schedule[t - 15], 1, 8, 7, shift=True)
        small1 = sigma(circuit, schedule[t - 2], 19, 61, 6, shift=True)
        schedule.append(add(add(schedule[t - 16], small0), add(schedule[t - 7], small1)))
    a, b, c, d, e, f, g, h = state
    for t in range(80):
        choose = [xor(z, both(x, xor(y, z))) for x, y, z in zip(e, f, g)]
        majority = [xor(both(x, y), both(xor(x, y), z)) for x, y, z in zip(a, b, c)]
        big0 = sigma(circuit, a, 28, 34, 39)
        big1 = sigma(circuit, e, 14, 18, 41)
        t1 = add(add(h, big1), add(choose, add(constants[t], schedule[t])))
        t2 = add(big0, majority)
        a, b, c, d, e, f, g, h = add(t1, t2), a, b, c, add(d, t1), e, f, g
    return [add(old, new) for old, new in zip(state, (a, b, c, d, e, f, g, h))]


def master_hmac(circuit):
    iv, constants = sha_constants()
    key_block = b'Bitcoin seed'.ljust(128, b'\x00')
    inner_base = compress(circuit, iv, public_words(bytes(b ^ 0x36 for b in key_block)), constants)
    outer_base = compress(circuit, iv, public_words(bytes(b ^ 0x5c for b in key_block)), constants)
    assert all(bit in (0, 1) for state in (inner_base, outer_base) for w in state for bit in w)
    # Each second block follows a 128-byte key pad and contains 64 data bytes.
    padding = public_words(b'\x80' + bytes(47) + (192 * 8).to_bytes(16, 'big'))
    seed = [circuit.input_word(i) for i in range(8)]
    inner = compress(circuit, inner_base, seed + padding, constants)
    return compress(circuit, outer_base, inner + padding, constants)


def evaluate(mode, seeds):
    prove_adder(mode)
    circuit = Circuit(mode)
    outputs = master_hmac(circuit)
    count = len(circuit.nodes)
    live = bytearray(count)
    for w in outputs:
        for wire in w:
            live[wire] = 1
    for wire in range(count - 1, 1, -1):
        if live[wire]:
            op, a, b = circuit.nodes[wire]
            if op in ('xor', 'and'):
                live[a] = live[b] = 1

    # Each bit of a byte represents one complete, independent seed fixture.
    assert len(seeds) == 8 and all(len(seed) == 64 for seed in seeds)
    lanes = [[int.from_bytes(seed[i:i + 8], 'big') for i in range(0, 64, 8)] for seed in seeds]
    input_values = [sum(((w[j // 64] >> (j % 64)) & 1) << lane for lane, w in enumerate(lanes)) for j in range(512)]
    values = bytearray(count)
    values[1] = 255
    depth = array('I', [0]) * count
    widths = Counter()
    for wire in range(2, count):
        if not live[wire]:
            continue
        op, a, b = circuit.nodes[wire]
        if op == 'input':
            values[wire] = input_values[a]
        elif op == 'xor':
            values[wire] = values[a] ^ values[b]
            depth[wire] = max(depth[a], depth[b])
        elif op == 'and':
            values[wire] = values[a] & values[b]
            depth[wire] = 1 + max(depth[a], depth[b])
            widths[depth[wire]] += 1
        else:
            raise AssertionError(op)
    for lane, seed in enumerate(seeds):
        digest = bytearray()
        for w in outputs:
            value = sum(((values[wire] >> lane) & 1) << i for i, wire in enumerate(w))
            digest.extend(value.to_bytes(8, 'big'))
        if digest != hmac.digest(b'Bitcoin seed', seed, 'sha512'):
            raise AssertionError(f'{mode} HMAC mismatch in fixture {lane}')
    layers = max(depth[wire] for w in outputs for wire in w)
    assert layers == max(widths) and len(widths) == layers
    return {'adder_inequality_z3': 'unsat', 'matching_full_hmac_digests': len(seeds),
            'live_and_gates': sum(widths.values()), 'logical_and_layers': layers,
            'peak_parallel_ands': max(widths.values())}


def main():
    seeds = [bytes(64), bytes([255]) * 64, bytes(range(64)), bytes(reversed(range(64)))]
    seeds.extend(hashlib.sha512(b'Sitoshi BIP32 prefix carry fixture' + bytes([i])).digest() for i in range(4))
    ripple = evaluate('ripple', seeds)
    prefix = evaluate('brent_kung', seeds)
    metrics = ('live_and_gates', 'logical_and_layers', 'peak_parallel_ands')
    print(json.dumps({'status': 'passed', 'ripple': ripple, 'brent_kung': prefix,
                      'prefix_minus_ripple': {k: prefix[k] - ripple[k] for k in metrics},
                      'scope': '64-byte seeds and the BIP-32 master HMAC only. Logical layers assume local XOR and unlimited parallel AND gates. Network latency, serialized proof bytes, prover memory and R6.5 block CPU require separate measurements.'}, sort_keys=True))


if __name__ == '__main__':
    main()
