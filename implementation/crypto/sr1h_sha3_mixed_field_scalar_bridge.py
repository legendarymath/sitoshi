"""Measure a shared SHA3-384 public input for the two SR-1H proof sections.

Wire format: the 48 digest bytes, in hashlib order. The preimage is the
literal tag, a 32-byte authenticated statement digest, a big-endian 32-byte
child scalar, and a fresh private 32-byte salt. The transaction verifier must
supply the statement digest. Each proof section must consume its own scalar
wires in its adjacent HMAC or curve relation and authenticate the same record.
This experiment implements the bridge relation and measures its circuit cost.
"""

import hashlib
import json


TAG = b'SR1H-B1'
P = 2**256 - 2**32 - 977
N = int('fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141', 16)
HEADROOM = 23943  # Turn 1718 profile, after its hash component
PUBLIC_BITS = 256
PRIVATE_BITS = 512
FIRST_GATE = 2 + PUBLIC_BITS + PRIVATE_BITS
ROT = (0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39,
       41, 45, 15, 21, 8, 18, 2, 61, 56, 14)
RC = tuple(int(x, 16) for x in '''
0000000000000001 0000000000008082 800000000000808a 8000000080008000
000000000000808b 0000000080000001 8000000080008081 8000000000008009
000000000000008a 0000000000000088 0000000080008009 000000008000000a
000000008000808b 800000000000008b 8000000000008089 8000000000008003
8000000000008002 8000000000000080 000000000000800a 800000008000000a
8000000080008081 8000000000008080 0000000080000001 8000000080008008
'''.split())


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def bits(data):
    return [byte >> j & 1 for byte in data for j in range(8)]


def rotate(word, count):
    return word[-count:] + word[:-count] if count else word


class Circuit:
    def __init__(self):
        # Wire identifiers 0 and 1 denote constants. Public and private input
        # wires are allocated once, independent of fixture values.
        self.ops = [None] * FIRST_GATE

    def emit(self, op, a, b=0):
        wire = len(self.ops)
        self.ops.append((op, a, b))
        return wire

    def inv(self, a):
        if a < 2:
            return 1 - a
        return self.emit('not', a)

    def xor(self, a, b):
        if a == b:
            return 0
        if a < 2:
            return self.inv(b) if a else b
        if b < 2:
            return self.inv(a) if b else a
        return self.emit('xor', a, b)

    def both(self, a, b):
        if a == 0 or b == 0:
            return 0
        if a == 1 or a == b:
            return b
        if b == 1:
            return a
        return self.emit('and', a, b)

    def word_xor(self, left, right):
        return [self.xor(a, b) for a, b in zip(left, right)]

    def permutation(self, lanes):
        for rc in RC:
            columns = []
            for x in range(5):
                column = lanes[x]
                for y in range(1, 5):
                    column = self.word_xor(column, lanes[x + 5*y])
                columns.append(column)
            delta = [self.word_xor(columns[(x-1) % 5], rotate(columns[(x+1) % 5], 1)) for x in range(5)]
            permuted = [None] * 25
            for y in range(5):
                for x in range(5):
                    i = x + 5*y
                    dest = y + 5*((2*x + 3*y) % 5)
                    permuted[dest] = rotate(self.word_xor(lanes[i], delta[x]), ROT[i])
            for y in range(5):
                row = permuted[5*y:5*y+5]
                for x in range(5):
                    lanes[x + 5*y] = [self.xor(a, self.both(self.inv(b), c))
                                      for a, b, c in zip(row[x], row[(x+1) % 5], row[(x+2) % 5])]
            lanes[0] = [self.xor(w, rc >> j & 1) for j, w in enumerate(lanes[0])]
        return lanes

    def canonical_scalar(self, serialized):
        # Keccak numbers bits little-endian inside each byte. The scalar is
        # big-endian across bytes. Scan from its least significant bit up.
        octets = [serialized[i:i+8] for i in range(0, 256, 8)]
        ordered = [w for octet in reversed(octets) for w in octet]
        less = 0
        all_zero = 1
        for j, w in enumerate(ordered):
            if N >> j & 1:
                less = self.inv(self.both(w, self.inv(less)))
            else:
                less = self.both(self.inv(w), less)
            all_zero = self.both(all_zero, self.inv(w))
        return self.both(less, self.inv(all_zero))

    def build(self):
        inputs = list(range(2, FIRST_GATE))
        rate = bits(TAG) + inputs
        require(len(rate) == 103*8, 'unexpected bridge preimage length')
        # The SHA3 suffix and final pad bit occupy the same last rate byte.
        state = rate + bits(bytes([0x86])) + [0] * (1600 - 104*8)
        lanes = self.permutation([state[i:i+64] for i in range(0, 1600, 64)])
        digest = [w for lane in lanes[:6] for w in lane]
        valid = self.canonical_scalar(inputs[256:512])
        return digest + [valid]

    def slice(self, outputs):
        live = set(outputs)
        for wire in range(len(self.ops)-1, FIRST_GATE-1, -1):
            if wire in live:
                _, a, b = self.ops[wire]
                live.update((a, b))
        return [w for w in range(FIRST_GATE, len(self.ops)) if w in live]

    def costs(self, wires):
        counts = dict.fromkeys(('xor', 'and', 'not'), 0)
        for w in wires:
            counts[self.ops[w][0]] += 1
        # In F_p encode bit b as (-1)^b. XOR costs one product, AND costs
        # one product, NOT is linear. Each private input needs a sign check.
        return {'boolean_gates': counts, 'gf2_products': counts['and'],
                'fp_gate_products': counts['xor'] + counts['and'],
                'fp_private_sign_checks': PRIVATE_BITS,
                'fp_total_products': counts['xor'] + counts['and'] + PRIVATE_BITS}

    def assign_binary(self, payload, wires):
        values = bytearray(len(self.ops))
        values[1] = 1
        values[2:FIRST_GATE] = bytes(bits(payload))
        for w in wires:
            op, a, b = self.ops[w]
            if op == 'and':
                values[w] = values[a] & values[b]
            elif op == 'xor':
                values[w] = values[a] ^ values[b]
            else:
                values[w] = 1 ^ values[a]
        return values

    def accepts_prime(self, signs, context, record, outputs, wires):
        # Check an assigned arithmetic trace by its field equations. The
        # representation uses signed representatives +1/-1 modulo P.
        pin = lambda b: 1 - 2*b
        if len(signs) != len(self.ops) or len(record) != 48 or len(context) != 32:
            return False
        if signs[:2] != [1, -1] or signs[2:2+PUBLIC_BITS] != list(map(pin, bits(context))):
            return False
        if any((x*x - 1) % P for x in signs[2+PUBLIC_BITS:FIRST_GATE]):
            return False
        expected = list(map(pin, bits(record))) + [-1]
        if any((signs[w] - v) % P for w, v in zip(outputs, expected)):
            return False
        for w in wires:
            op, a, b = self.ops[w]
            x, y, z = signs[a], signs[b], signs[w]
            if op == 'xor':
                residual = x*y - z
            elif op == 'and':
                residual = 1 + x + y - x*y - 2*z
            else:
                residual = x + z
            if residual % P:
                return False
        return True


def main():
    c = Circuit()
    outputs = c.build()
    full = range(FIRST_GATE, len(c.ops))
    sliced = c.slice(outputs)
    full_cost, sliced_cost = c.costs(full), c.costs(sliced)
    require(sliced_cost['gf2_products'] < full_cost['gf2_products'], 'no binary gate saving')
    require(sliced_cost['fp_total_products'] < full_cost['fp_total_products'], 'no field gate saving')
    cases = [0, 1, 255, 256, N-1, N, N+1, P, 2**256-1]
    for i in range(8):
        seed = hashlib.sha256(b'synthetic scalar' + bytes([i])).digest()
        cases.append(1 + int.from_bytes(seed, 'big') % (N-1))
    accepted = 0
    for i, scalar in enumerate(cases):
        # Deterministic salts are for reproducible public test fixtures only.
        context = hashlib.sha256(b'fixture payment' + bytes([i])).digest()
        salt = hashlib.sha256(b'fixture salt' + bytes([i])).digest()
        payload = context + scalar.to_bytes(32, 'big') + salt
        record = hashlib.sha3_384(TAG + payload).digest()
        values = c.assign_binary(payload, sliced)
        expected = bits(record) + [int(0 < scalar < N)]
        require([values[w] for w in outputs] == expected, 'binary relation or scalar range mismatch')
        if i == 1:
            untrimmed = c.assign_binary(payload, full)
            require(all(values[w] == untrimmed[w] for w in sliced), 'slicing changed a retained wire')
        signs = [1 - 2*b for b in values]
        ok = c.accepts_prime(signs, context, record, outputs, sliced)
        require(ok == bool(expected[-1]), 'prime relation mismatch')
        if ok:
            accepted += 1
            changed = bytes([record[0] ^ 1]) + record[1:]
            require(not c.accepts_prime(signs, context, changed, outputs, sliced), 'digest pin')
            altered_context = bytes([context[0] ^ 1]) + context[1:]
            require(not c.accepts_prime(signs, altered_context, record, outputs, sliced), 'context pin')
            for offset in (32, 64):
                altered = bytearray(payload)
                altered[offset] ^= 1
                other = c.assign_binary(altered, sliced)
                require([other[w] for w in outputs[:-1]] != bits(record), 'scalar or salt binding fixture')
            signs[sliced[len(sliced)//2]] *= -1
            require(not c.accepts_prime(signs, context, record, outputs, sliced), 'gate equation')
    binary_cost = sliced_cost['gf2_products']
    print(json.dumps({'status': 'PASS', 'record_bytes': len(record), 'fixtures': len(cases),
                      'canonical_scalars_accepted': accepted, 'full': full_cost, 'sliced': sliced_cost,
                      'binary_products_saved': full_cost['gf2_products'] - binary_cost,
                      'fp_products_saved': full_cost['fp_total_products'] - sliced_cost['fp_total_products'],
                      'f38_headroom_bits': HEADROOM, 'binary_and_margin_before_other_costs': HEADROOM - binary_cost,
                      'and_count_within_f38_headroom': binary_cost <= HEADROOM,
                      'serialized_joint_proof_bytes': None, 'joint_verify_ms': None,
                      'scope': 'One scalar-link relation. A negative margin excludes this circuit under the cited profile. A positive margin still needs input masking, both adjacent relations, proof composition, concrete soundness and full verifier pricing. Fresh secret salts are required for deployment.'}, sort_keys=True))


if __name__ == '__main__':
    main()
