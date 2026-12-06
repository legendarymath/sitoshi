"""Compare two arithmetizations of the private SR-1H hardened HMAC.

Run with Python 3. No third-party packages. Only synthetic keys are used.
Both circuits use the Goldilocks field and the same SHA-512 Boolean gates.
The verifier evaluates constraints on a disclosed test assignment. This is
an arithmetic circuit experiment, with no proof system or security estimate.
"""
import hashlib
import hmac
import json
import math
from collections import Counter


P = (1 << 64) - (1 << 32) + 1
MASK = (1 << 64) - 1


def require(condition, message):
    if not condition:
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


def sha_constants():
    primes = []
    candidate = 2
    while len(primes) < 80:
        if all(candidate % p for p in primes if p * p <= candidate):
            primes.append(candidate)
        candidate += 1
    iv = [math.isqrt(p << 128) & MASK for p in primes[:8]]
    rounds = [cube_root(p << 192) & MASK for p in primes]
    require(iv[0] == 0x6a09e667f3bcc908 and rounds[-1] == 0x6c44198c4a475817, 'SHA constants')
    return iv, rounds


IV, ROUND = sha_constants()


def literal(n, width=64):
    return tuple((n >> i) & 1 for i in range(width))


def pack(values, wires):
    return sum(values[wire] << i for i, wire in enumerate(wires))


class Circuit:
    def __init__(self, width):
        self.width = width
        self.values = [0, 1]
        self.boolean = []
        self.gates = []
        self.additions = []
        self.private_inputs = []
        self.compressions = 0

    def wire(self, value):
        index = len(self.values)
        self.values.append(value)
        return index

    def checked_bits(self, value, width):
        wires = tuple(self.wire(bit) for bit in literal(value, width))
        self.boolean.extend(wires)
        return wires

    def private_bytes(self, data):
        result = [self.checked_bits(byte, 8) for byte in data]
        self.private_inputs.extend(w for byte in result for w in byte)
        return result

    def xor(self, a, b):
        if a == b:
            return 0
        if a == 0 or b == 0:
            return b if a == 0 else a
        v = self.values
        out = self.wire(v[a] ^ v[b])
        self.gates.append(('xor', a, b, 0, out))
        return out

    def select(self, s, t, f):
        if s < 2 or t == f:
            return t if s == 1 or t == f else f
        if t == 1 and f == 0:
            return s
        out = self.wire(self.values[t] if self.values[s] else self.values[f])
        self.gates.append(('select', s, t, f, out))
        return out

    def add(self, *args):
        values = [pack(self.values, a) for a in args]
        if all(all(w < 2 for w in word) for word in args):
            return literal(sum(values) & MASK)
        width = self.width
        low_mask = (1 << width) - 1
        carry_bits = (len(args) - 1).bit_length()
        max_carry = (1 << carry_bits) - 1
        # With Boolean operand/output wires, each side of the limb equation
        # is a nonnegative integer below P. Field equality is integer equality.
        require(len(args) * low_mask + max_carry < P, 'left side may wrap')
        require(low_mask + (max_carry << width) < P, 'right side may wrap')
        result = self.checked_bits(sum(values) & MASK, 64)
        carries = []
        carry = 0
        for shift in range(0, 64, width):
            total = carry + sum((v >> shift) & low_mask for v in values)
            carry = total >> width
            carries.append(self.checked_bits(carry, carry_bits))
        self.additions.append((args, result, carries))
        return result

    def sigma(self, word, a, b, c, shift=False):
        def third(i):
            if shift and i + c >= 64:
                return 0
            return word[(i + c) % 64]
        return tuple(self.xor(self.xor(word[(i + a) % 64], word[(i + b) % 64]), third(i)) for i in range(64))

    def compress(self, state, block):
        require(len(block) == 128, 'block length')
        self.compressions += 1
        words = [sum(reversed(block[i:i + 8]), ()) for i in range(0, 128, 8)]
        for j in range(16, 80):
            words.append(self.add(self.sigma(words[j-2], 19, 61, 6, True), words[j-7],
                                  self.sigma(words[j-15], 1, 8, 7, True), words[j-16]))
        a, b, c, d, e, f, g, h = state
        for k, message in zip(ROUND, words):
            choose = tuple(self.select(x, y, z) for x, y, z in zip(e, f, g))
            majority = tuple(self.select(self.xor(x, y), z, x) for x, y, z in zip(a, b, c))
            common = self.add(h, self.sigma(e, 14, 18, 41), choose, literal(k), message)
            new_a = self.add(common, self.sigma(a, 28, 34, 39), majority)
            new_e = self.add(d, common)
            a, b, c, d, e, f, g, h = new_a, a, b, c, new_e, e, f, g
        return [self.add(x, y) for x, y in zip(state, (a, b, c, d, e, f, g, h))]

    def digest_after_pad(self, key, pad, message):
        first = [tuple(self.xor(w, (pad >> i) & 1) for i, w in enumerate(byte)) for byte in key]
        first += [literal(pad, 8)] * (128 - len(first))
        middle = self.compress([literal(n) for n in IV], first)
        bit_length = (128 + len(message)) * 8
        padding = b'\x80' + bytes(111 - len(message)) + bit_length.to_bytes(16, 'big')
        final = self.compress(middle, message + [literal(x, 8) for x in padding])
        return [word[i:i+8] for word in final for i in range(56, -1, -8)]

    def hardened_hmac(self, chain, scalar, index):
        require(len(chain) == len(scalar) == 32 and 2**31 <= index < 2**32, 'fixture')
        key = self.private_bytes(chain)
        message = [literal(0, 8)] + self.private_bytes(scalar)
        message += [literal(x, 8) for x in index.to_bytes(4, 'big')]
        inner = self.digest_after_pad(key, 0x36, message)
        return self.digest_after_pad(key, 0x5c, inner)

    def accepts(self, output, expected):
        v = self.values
        if v[:2] != [0, 1] or len(expected) != 64 or len(output) != 64:
            return False
        if any(x < 0 or x >= P for x in v):
            return False
        if any((v[i] * (v[i] - 1)) % P for i in self.boolean):
            return False
        for kind, a, b, c, out in self.gates:
            if kind == 'xor':
                residual = v[a] + v[b] - 2 * v[a] * v[b] - v[out]
            else:
                residual = v[c] + v[a] * (v[b] - v[c]) - v[out]
            if residual % P:
                return False
        width = self.width
        for args, result, carries in self.additions:
            incoming = 0
            for j, carry in enumerate(carries):
                start = j * width
                sl = slice(start, start + width)
                left = incoming + sum(pack(v, word[sl]) for word in args)
                outgoing = pack(v, carry)
                right = pack(v, result[sl]) + (outgoing << width)
                if (left - right) % P:
                    return False
                incoming = outgoing
        return all(v[w] == (byte >> i) & 1 for bits, byte in zip(output, expected) for i, w in enumerate(bits))

    def counts(self):
        gate_costs = Counter()
        for kind, a, b, c, out in self.gates:
            # An XOR with a literal, or a selector between two literals, is affine.
            linear = (min(a, b) < 2) if kind == 'xor' else (a < 2 or max(b, c) < 2)
            gate_costs['affine_logic' if linear else 'quadratic_logic'] += 1
        columns = sum(len(carries) for _, _, carries in self.additions)
        carry_wires = sum(len(c) for _, _, carries in self.additions for c in carries)
        quadratic = len(self.boolean) + gate_costs['quadratic_logic']
        linear = columns + gate_costs['affine_logic'] + 512
        return dict(limb_bits=self.width, private_input_bits=len(self.private_inputs),
                    hmac_compressions=self.compressions, field_wires_excluding_literals=len(self.values)-2,
                    carry_bit_wires=carry_wires, boolean_constraints=len(self.boolean),
                    quadratic_logic=gate_costs['quadratic_logic'], affine_logic=gate_costs['affine_logic'],
                    addition_equations=columns, public_output_bit_equalities=512,
                    total_quadratic=quadratic, total_linear=linear,
                    variable_additions_by_arity=dict(sorted(Counter(len(a) for a, _, _ in self.additions).items())))


def experiment(width, chain, scalar, index, mutations):
    circuit = Circuit(width)
    output = circuit.hardened_hmac(chain, scalar, index)
    expected = hmac.digest(chain, b'\x00' + scalar + index.to_bytes(4, 'big'), 'sha512')
    require(circuit.accepts(output, expected), 'HMAC oracle or constraint mismatch')
    require(circuit.compressions == 4 and len(circuit.private_inputs) == 512, 'statement shape')
    if mutations:
        require(not circuit.accepts(output, expected[:-1] + bytes([expected[-1] ^ 1])), 'wrong public digest')
        _, result, carries = circuit.additions[-1]
        edits = [(circuit.private_inputs[0], 'flip'), (result[0], 'flip'),
                 (carries[0][0], 'flip'), (carries[-1][0], 'flip'), (carries[-1][0], 'nonbit')]
        for wire, edit in edits:
            original = circuit.values[wire]
            circuit.values[wire] = 2 if edit == 'nonbit' else original ^ 1
            require(not circuit.accepts(output, expected), 'accepted mutated assignment')
            circuit.values[wire] = original
    return circuit.counts()


def main():
    profiles = {}
    fixtures = [(bytes(32), (1).to_bytes(32, 'big'), 0x80000000),
                (bytes([255])*32, (256).to_bytes(32, 'big'), 0xffffffff),
                (hashlib.sha256(b'chain fixture').digest(), hashlib.sha256(b'scalar fixture').digest(), 0x80000007)]
    for width in (1, 32):
        profiles[width] = [experiment(width, c, s, i, j == 0) for j, (c, s, i) in enumerate(fixtures)]
    savings = []
    for baseline, candidate in zip(profiles[1], profiles[32]):
        require(baseline['variable_additions_by_arity'] == candidate['variable_additions_by_arity'], 'addition schedule changed')
        require(baseline['quadratic_logic'] == candidate['quadratic_logic'] and baseline['affine_logic'] == candidate['affine_logic'], 'logic changed')
        keys = ('carry_bit_wires', 'field_wires_excluding_literals', 'total_quadratic', 'total_linear')
        delta = {k: baseline[k]-candidate[k] for k in keys}
        require(all(n > 0 for n in delta.values()), 'no reduction')
        require(baseline['addition_equations'] == 32*candidate['addition_equations'], 'column accounting')
        savings.append(delta)
    print(json.dumps(dict(status='PASS', field_modulus=P, profiles=profiles, savings=savings,
                          serialized_proof_bytes=None, full_verifier_ms=None,
                          scope='Standalone private HMAC relation with public 64-byte digest. Counts precede backend compilation. No VOLE conversion, payment statement, proof, or block debit is implemented.'), sort_keys=True))


if __name__ == '__main__':
    main()
