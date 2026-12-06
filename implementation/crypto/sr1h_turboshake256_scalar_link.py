"""Count a TurboSHAKE256 scalar-link circuit on both sides of SR-1H.

The public statement is a 32-byte digest of the authorized payment. The scalar
is 32-byte big-endian. The salt is 32 fresh secret bytes. Both proof sections
must expose the same commitment and authenticate the same statement. This
file measures the link gadget. It does not construct those proof sections.
"""
import hashlib
import json
from collections import Counter


TAG = b'Sitoshi/SR1H/TS256/v1\x00'
RATE = 136
OUT = 48
MASK = (1 << 64) - 1
P = (1 << 256) - (1 << 32) - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
HEADROOM = 23943
EMPTY_KAT = '367a329dafea871c7802ec67f905ae13c57695dc2c6663c61035f59a18f8e7db'
ROT = (0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14)
RC = (
    0x1, 0x8082, 0x800000000000808A, 0x8000000080008000,
    0x808B, 0x80000001, 0x8000000080008081, 0x8000000000008009,
    0x8A, 0x88, 0x80008009, 0x8000000A,
    0x8000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x80000001, 0x8000000080008008,
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def as_bits(raw):
    return [(byte >> i) & 1 for byte in raw for i in range(8)]


def pack_bits(bits):
    return bytes(sum(bits[j + i] << i for i in range(8)) for j in range(0, len(bits), 8))


def padded(message):
    require(len(message) < RATE, 'expected a one-block input')
    block = bytearray(200)
    block[:len(message)] = message
    block[len(message)] = 0x1F
    block[RATE - 1] ^= 0x80
    return bytes(block)


def rot64(value, distance):
    return ((value << distance) | (value >> (64 - distance))) & MASK


def reference(message, rounds):
    # Word oracle. Generate rho offsets by the Keccak walk and iota constants
    # by LFSR, independently of the bit circuit's two lookup tables.
    block = padded(message)
    a = [int.from_bytes(block[i:i + 8], 'little') for i in range(0, 200, 8)]
    lfsr = 1
    for r in range(24):
        constant = 0
        for j in range(7):
            constant ^= (lfsr & 1) << ((1 << j) - 1)
            lfsr = ((lfsr << 1) ^ (0x71 if lfsr & 128 else 0)) & 255
        if r < 24 - rounds:
            continue
        c = [a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20] for x in range(5)]
        for i in range(25):
            a[i] ^= c[(i - 1) % 5] ^ rot64(c[(i + 1) % 5], 1)
        x, y = 1, 0
        carried = a[1]
        for t in range(24):
            x, y = y, (2 * x + 3 * y) % 5
            dest = x + 5 * y
            carried, a[dest] = a[dest], rot64(carried, ((t + 1) * (t + 2) // 2) % 64)
        for start in range(0, 25, 5):
            row = a[start:start + 5]
            for x in range(5):
                a[start + x] = row[x] ^ ((~row[(x + 1) % 5]) & row[(x + 2) % 5])
        a[0] ^= constant
    return b''.join(word.to_bytes(8, 'little') for word in a)[:OUT]


class Circuit:
    def __init__(self):
        self.nodes = [('const', 0, 0), ('const', 1, 1)]
        self.inputs = [self.append('input', i, i) for i in range(96 * 8)]

    def append(self, op, a, b):
        self.nodes.append((op, a, b))
        return len(self.nodes) - 1

    def xor(self, a, b):
        if a == b:
            return 0
        if a == 0 or b == 0:
            return b if a == 0 else a
        if a == 1 or b == 1:
            u = b if a == 1 else a
            return self.append('not', u, u)
        return self.append('xor', a, b)

    def product(self, a, b):
        if a == 0 or b == 0:
            return 0
        if a == 1 or a == b:
            return b
        if b == 1:
            return a
        return self.append('and', a, b)

    def compile(self, rounds):
        state = as_bits(padded(TAG + bytes(96)))
        first = len(TAG) * 8
        state[first:first + len(self.inputs)] = self.inputs
        lanes = [state[i:i + 64] for i in range(0, 1600, 64)]
        for rc in RC[-rounds:]:
            parity = []
            for x in range(5):
                col = lanes[x][:]
                for y in range(1, 5):
                    col = [self.xor(u, v) for u, v in zip(col, lanes[x + 5 * y])]
                parity.append(col)
            b = [None] * 25
            for x in range(5):
                d = [self.xor(parity[(x - 1) % 5][z], parity[(x + 1) % 5][(z - 1) % 64]) for z in range(64)]
                for y in range(5):
                    i = x + 5 * y
                    v = [self.xor(u, w) for u, w in zip(lanes[i], d)]
                    n = ROT[i]
                    b[y + 5 * ((2 * x + 3 * y) % 5)] = v[-n:] + v[:-n] if n else v
            for y in range(5):
                for x in range(5):
                    row = b[5 * y:5 * y + 5]
                    triple = zip(row[x], row[(x + 1) % 5], row[(x + 2) % 5])
                    lanes[x + 5 * y] = [self.xor(u, self.product(self.xor(v, 1), w)) for u, v, w in triple]
            for z in range(64):
                if rc & (1 << z):
                    lanes[0][z] = self.xor(lanes[0][z], 1)
        self.outputs = [node for lane in lanes for node in lane][:OUT * 8]
        live = set(self.outputs)
        for i in range(len(self.nodes) - 1, 1, -1):
            op, a, b = self.nodes[i]
            if i in live and op != 'input':
                live.update((a, b))
        require(set(self.inputs) <= live, 'disconnected input bit')
        self.order = sorted(live)

    def evaluate(self, payload, prime):
        values = [0] * len(self.nodes)
        bits = as_bits(payload)
        require(len(bits) == len(self.inputs), 'invalid field lengths')
        for i in self.order:
            op, a, b = self.nodes[i]
            if op == 'input':
                values[i] = bits[a]
            elif op == 'const':
                values[i] = a
            elif op == 'not':
                values[i] = 1 - values[a]
            elif op == 'and':
                values[i] = values[a] * values[b]
            elif prime:
                u, v = values[a], values[b]
                values[i] = (u + v - 2 * u * v) % P
            else:
                values[i] = values[a] ^ values[b]
        return pack_bits([values[i] for i in self.outputs])

    def costs(self):
        gates = Counter(self.nodes[i][0] for i in self.order)
        # Public statement bits are verifier-supplied. Reserve a bitness
        # multiplication for every private input unless its producer paid it.
        return {'binary_and': gates['and'], 'binary_xor': gates['xor'],
                'fp_gate_products': gates['and'] + gates['xor'],
                'fp_private_input_bitness_products': 512,
                'fp_products_including_bitness': gates['and'] + gates['xor'] + 512}


def field_bytes(label, i):
    return hashlib.sha256(label + i.to_bytes(4, 'big')).digest()


def main():
    require(reference(b'', 12)[:32].hex() == EMPTY_KAT, 'TurboSHAKE256 empty known answer')
    require(reference(b'', 24) == hashlib.shake_256(b'').digest(OUT), 'SHAKE256 empty known answer')
    candidate = Circuit()
    candidate.compile(12)
    control = Circuit()
    control.compile(24)
    changes = Counter()
    scalar_cases = [1, N - 1] + [1 + int.from_bytes(field_bytes(b'scalar', i), 'big') % (N - 1) for i in range(6)]
    for i, scalar in enumerate(scalar_cases):
        payload = field_bytes(b'statement', i) + scalar.to_bytes(32, 'big') + field_bytes(b'fixture salt', i)
        message = TAG + payload
        expected = reference(message, 12)
        require(candidate.evaluate(payload, False) == expected, 'binary link mismatch')
        require(candidate.evaluate(payload, True) == expected, 'prime-field link mismatch')
        stock = hashlib.shake_256(message).digest(OUT)
        require(reference(message, 24) == stock == control.evaluate(payload, False), '24-round differential')
        for name, pos in [('statement', 0), ('scalar', 63), ('salt', 95)]:
            altered = bytearray(payload)
            altered[pos] ^= 1
            other = reference(TAG + altered, 12)
            require(other != expected and candidate.evaluate(altered, True) == other, 'mutation: ' + name)
            changes[name] += 1
        require(reference(b'X' + message[1:], 12) != expected, 'tag mutation')
        changes['tag'] += 1
    costs = candidate.costs()
    margin = HEADROOM - costs['binary_and']
    print(json.dumps({'status': 'PASS', 'record_bytes': OUT, 'fixtures': len(scalar_cases),
                      'changed_digest_controls': dict(changes), 'candidate': costs,
                      'same_frame_24_round_shake256': control.costs(),
                      'binary_margin_under_f38': margin, 'binary_component_fits': margin >= 0,
                      'serialized_joint_proof_bytes': None, 'joint_verify_ms': None,
                      'scope': 'Fixed framing and output slicing. Products describe the emitted circuit. The prime-field bitness charge is counted separately. The surrounding proofs must enforce canonical scalar range and reuse these exact bits. Concrete quantum binding and hiding, proof composition, and the F36 full-verifier debit remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
