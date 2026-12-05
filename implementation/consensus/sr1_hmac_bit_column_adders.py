"""Compare three Boolean addition circuits for one BIP-32 master HMAC.

Wire convention: one correction bit per seed bit and reachable AND output,
LSB first in each byte. Test masks are reproducible and public. This measures
one component and supplies neither correlation generation nor a ZK proof.
Run from any directory with Python 3.10+; uses only the standard library.
"""

import hashlib
import hmac
import json
import math
import os
import sys
import tempfile
from pathlib import Path


MASK = (1 << 64) - 1
KEY = b'Bitcoin seed'
CAP = 29999
PRIOR_BITS = 113491
PRIOR_BYTES = 14187
LAYOUTS = ('serial', 'word_carry_save', 'bit_columns')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (hi + lo) // 2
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
    iv = [math.isqrt(p << 128) & MASK for p in primes[:8]]
    k = [cube_root(p << 192) & MASK for p in primes]
    require(iv[0] == 0x6a09e667f3bcc908 and k[-1] == 0x6c44198c4a475817, 'SHA-512 constants')
    return iv, k


IV, K = constants()


def ror(x, n):
    return ((x >> n) | (x << (64 - n))) & MASK


def prefix_state(pad):
    block = bytes(x ^ pad for x in KEY.ljust(128, b'\0'))
    w = [int.from_bytes(block[i:i + 8], 'big') for i in range(0, 128, 8)]
    for t in range(16, 80):
        x, y = w[t - 15], w[t - 2]
        s0 = ror(x, 1) ^ ror(x, 8) ^ (x >> 7)
        s1 = ror(y, 19) ^ ror(y, 61) ^ (y >> 6)
        w.append((w[t - 16] + s0 + w[t - 7] + s1) & MASK)
    a, b, c, d, e, f, g, h = IV
    for k, word in zip(K, w):
        u = h + (ror(e, 14) ^ ror(e, 18) ^ ror(e, 41)) + ((e & f) ^ (~e & g)) + k + word
        v = (ror(a, 28) ^ ror(a, 34) ^ ror(a, 39)) + ((a & b) ^ (a & c) ^ (b & c))
        a, b, c, d, e, f, g, h = (u + v) & MASK, a, b, c, (d + u) & MASK, e, f, g
    return [(x + y) & MASK for x, y in zip(IV, (a, b, c, d, e, f, g, h))]


def fixed(x):
    return [(x >> i) & 1 for i in range(64)]


class Circuit:
    # A literal is twice its wire index plus a complement bit. Wire zero is false.
    def __init__(self, layout):
        self.layout = layout
        self.gates = []
        self.cache = {}

    def gate(self, op, x, y):
        x, y = sorted((x, y))
        key = (op, x, y)
        lit = self.cache.get(key)
        if lit is None:
            lit = (513 + len(self.gates)) << 1
            self.cache[key] = lit
            self.gates.append(key)
        return lit

    def xor(self, x, y):
        polarity = (x ^ y) & 1
        a, b = sorted((x & ~1, y & ~1))
        if a == b:
            return polarity
        if a == 0:
            return b ^ polarity
        return self.gate('xor', a, b) ^ polarity

    def both(self, x, y):
        if x == 0 or y == 0 or x == (y ^ 1):
            return 0
        if x == 1 or x == y:
            return y
        if y == 1:
            return x
        return self.gate('and', x, y)

    def full(self, x, y, z):
        # For a public input, put it at the shared pivot. This makes the
        # majority specialize to AND or OR with one nonlinear gate.
        x, y, z = sorted((x, y, z))
        xy = self.xor(x, y)
        parity = self.xor(xy, z)
        carry = self.xor(x, self.both(xy, self.xor(x, z)))
        return parity, carry

    def ripple(self, a, b):
        carry = 0
        out = []
        for x, y in zip(a, b):
            bit, carry = self.full(x, y, carry)
            out.append(bit)
        return out

    def columns(self, words):
        carries = []
        out = []
        for i in range(64):
            column = carries + [word[i] for word in words]
            ones = column.count(1)
            live = [x for x in column if x > 1]
            if ones & 1:
                live.append(1)
            carries = [1] * (ones // 2)
            if i == 63:
                bit = 0
                for x in live:
                    bit = self.xor(bit, x)
                out.append(bit)
                break
            while len(live) >= 3:
                s, c = self.full(live.pop(), live.pop(), live.pop())
                live.append(s)
                carries.append(c)
            if len(live) == 2:
                x, y = live
                out.append(self.xor(x, y))
                carries.append(self.both(x, y))
            else:
                out.append(live[0] if live else 0)
        return out

    def add(self, *words):
        # All layouts receive identical constant folding and operand order.
        public = 0
        operands = []
        for word in words:
            if all(x < 2 for x in word):
                public += sum(x << i for i, x in enumerate(word))
            else:
                operands.append(word)
        if public & MASK or not operands:
            operands.append(fixed(public & MASK))
        if self.layout == 'bit_columns':
            return self.columns(operands)
        if self.layout == 'word_carry_save':
            while len(operands) >= 3:
                a, b, c = operands[:3]
                pairs = [self.full(x, y, z) for x, y, z in zip(a, b, c)]
                s = [p[0] for p in pairs]
                shifted = [0] + [p[1] for p in pairs[:-1]]
                operands = operands[3:] + [s, shifted]
        acc = operands[0]
        for word in operands[1:]:
            acc = self.ripple(acc, word)
        return acc

    def mix(self, word, p, q, r, shift=False):
        last = word[r:] + ([0] * r if shift else word[:r])
        return [self.xor(self.xor(word[(i + p) % 64], word[(i + q) % 64]), last[i]) for i in range(64)]

    def compress(self, iv, payload):
        w = list(payload) + [fixed(1 << 63)] + [fixed(0) for _ in range(6)] + [fixed(192 * 8)]
        for t in range(16, 80):
            s0 = self.mix(w[t - 15], 1, 8, 7, True)
            s1 = self.mix(w[t - 2], 19, 61, 6, True)
            w.append(self.add(w[t - 16], s0, w[t - 7], s1))
        a, b, c, d, e, f, g, h = map(fixed, iv)
        for k, word in zip(K, w):
            ch = [self.xor(z, self.both(x, self.xor(y, z))) for x, y, z in zip(e, f, g)]
            maj = [self.xor(x, self.both(self.xor(x, y), self.xor(x, z))) for x, y, z in zip(a, b, c)]
            u = self.add(h, self.mix(e, 14, 18, 41), ch, fixed(k), word)
            v = self.add(self.mix(a, 28, 34, 39), maj)
            a, b, c, d, e, f, g, h = self.add(u, v), a, b, c, self.add(d, u), e, f, g
        return [self.add(fixed(x), y) for x, y in zip(iv, (a, b, c, d, e, f, g, h))]

    def program(self):
        seed = [[(1 + 64 * w + b) << 1 for b in range(64)] for w in range(8)]
        inner = self.compress(prefix_state(0x36), seed)
        outer = self.compress(prefix_state(0x5c), inner)
        outputs = [x for word in outer for x in word]
        live = {x >> 1 for x in outputs}
        program = []
        for i in range(len(self.gates) - 1, -1, -1):
            wire = 513 + i
            if wire in live:
                op, a, b = self.gates[i]
                program.append((wire, op, a, b))
                live.update((a >> 1, b >> 1))
        program.reverse()
        return program, outputs


def pack(bits):
    data = bytearray((len(bits) + 7) // 8)
    for i, bit in enumerate(bits):
        data[i // 8] |= bit << (i % 8)
    return bytes(data)


def unmask(packet, bit_count, mask):
    require(len(packet) == (bit_count + 7) // 8, 'correction length')
    if bit_count % 8:
        require(packet[-1] >> (bit_count % 8) == 0, 'correction padding')
    return [((packet[i // 8] ^ mask[i // 8]) >> (i % 8)) & 1 for i in range(bit_count)]


def fixtures():
    cases = [bytes(64), bytes([255]) * 64, bytes(range(64)), bytes(reversed(range(64)))]
    for i in range(14):
        seed = hashlib.shake_256(b'SR1/adders/vector/' + bytes([i])).digest(64)
        changed = bytearray(seed)
        bit = (37 * i) % 512
        changed[bit // 8] ^= 1 << (bit % 8)
        cases.extend((seed, bytes(changed)))
    return cases


def evaluate(layout, seeds, expected):
    circuit = Circuit(layout)
    program, outputs = circuit.program()
    slots = 513 + len(circuit.gates)
    del circuit
    lanes = (1 << len(seeds)) - 1
    values = [0] * slots
    corrections = []
    for w in range(8):
        words = [int.from_bytes(s[8*w:8*w+8], 'big') for s in seeds]
        for b in range(64):
            index = 1 + w * 64 + b
            values[index] = sum(((v >> b) & 1) << j for j, v in enumerate(words))
            corrections.append(values[index] & 1)

    def read(lit):
        return values[lit >> 1] ^ (lanes if lit & 1 else 0)

    for wire, op, a, b in program:
        x, y = read(a), read(b)
        if op == 'and':
            values[wire] = x & y
            corrections.append(values[wire] & 1)
        else:
            values[wire] = x ^ y
    for j, oracle in enumerate(expected):
        digest = bytearray()
        for base in range(0, 512, 64):
            word = sum(((read(outputs[base + b]) >> j) & 1) << b for b in range(64))
            digest.extend(word.to_bytes(8, 'big'))
        require(bytes(digest) == oracle, f'{layout}: HMAC mismatch in lane {j}')

    bits = len(corrections)
    raw = pack(corrections)
    mask = hashlib.shake_256(b'SR1/adders/public-test-masks/' + layout.encode()).digest(len(raw))
    packet = bytearray(x ^ y for x, y in zip(raw, mask))
    if bits % 8:
        packet[-1] &= (1 << (bits % 8)) - 1
    require(unmask(packet, bits, mask) == corrections, 'wire round trip')
    damaged = bytearray(packet)
    damaged[64] ^= 1
    restored = unmask(damaged, bits, mask)
    require(restored[512] != corrections[512], 'first AND correction flip missed')
    ands = bits - 512
    return {'layout': layout, 'oracle_matches': len(seeds), 'live_and_gates': ands,
            'live_xor_gates': len(program) - ands, 'correction_bits': bits,
            'serialized_correction_bytes': len(packet), 'unused_final_bits': (-bits) % 8,
            'bytes_saved_vs_turn_1152': PRIOR_BYTES - len(packet),
            'budget_left_bytes': CAP - len(packet),
            'diagnostic_packet_sha256': hashlib.sha256(packet).hexdigest()}


def main():
    seeds = fixtures()
    expected = [hmac.digest(KEY, seed, 'sha512') for seed in seeds]
    require(len(set(seeds)) == len(set(expected)) == 32, 'fixture uniqueness')
    rows = [evaluate(layout, seeds, expected) for layout in LAYOUTS]
    best = min(row['serialized_correction_bytes'] for row in rows)
    report = {'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
              'python': sys.version.split()[0], 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'fixture_sha256': hashlib.sha256(b''.join(seeds)).hexdigest(),
              'prior_turn': 1152, 'prior_correction_bits': PRIOR_BITS, 'prior_correction_bytes': PRIOR_BYTES,
              'strict_budget_bytes': CAP, 'rows': rows, 'best_correction_bytes': best,
              'smallest_layouts': [r['layout'] for r in rows if r['serialized_correction_bytes'] == best],
              'full_proof_bytes': None, 'quantum_soundness_bits': None,
              'scope': 'Fixed 64-byte seed, full BIP-32 master digest, two secret compression blocks. Static circuit topology across all seeds. Packet contains masked seed and AND outputs for fixture zero. Public diagnostic masks. Omits correlation generation, blinding, transcript, path derivation and spend binding.'}
    path = Path(__file__).resolve().parents[2] / 'benchmarks' / 'sr1_hmac_bit_column_adders.json'
    data = (json.dumps(report, indent=2, sort_keys=True) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=path.stem + '.', delete=False) as f:
        temp = Path(f.name)
    try:
        temp.write_bytes(data)
        require(json.loads(temp.read_bytes()) == report, 'dataset round trip')
        os.replace(temp, path)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': 'benchmarks/' + path.name,
                      'sha256': hashlib.sha256(data).hexdigest(), 'rows': rows}, sort_keys=True))


if __name__ == '__main__':
    main()
