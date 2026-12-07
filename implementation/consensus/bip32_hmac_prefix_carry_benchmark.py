"""Measure the Boolean circuit for HMAC-SHA512(key='Bitcoin seed', data=seed).

Each AND layer exchanges one bit per gate on each of three directed links.
Replicated XOR shares use pairwise masks. Public deterministic randomness is
for reproducible test fixtures. This is a circuit benchmark, not a ZK proof.
"""
import argparse
from array import array
import hashlib
import hmac
import json
from math import isqrt
from pathlib import Path
import random
import tempfile


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'bip32_hmac_prefix_carry.json'
MASK64 = (1 << 64) - 1
XOR, AND = 1, 2
KEY = b'Bitcoin seed'


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def cube_root(n):
    low, high = 0, 1 << ((n.bit_length() + 2) // 3)
    while high - low > 1:
        mid = (low + high) // 2
        if mid ** 3 <= n:
            low = mid
        else:
            high = mid
    return low


def sha_constants():
    primes = []
    n = 2
    while len(primes) < 80:
        if all(n % p for p in primes if p * p <= n):
            primes.append(n)
        n += 1
    iv = [isqrt(p << 128) & MASK64 for p in primes[:8]]
    constants = [cube_root(p << 192) & MASK64 for p in primes]
    require(iv[0] == 0x6a09e667f3bcc908 and constants[-1] == 0x6c44198c4a475817, 'SHA constants')
    return iv, constants


def word(n):
    return [(n >> i) & 1 for i in range(64)]


def rotate(x, n):
    return x[n:] + x[:n]


class Circuit:
    def __init__(self, mode):
        self.mode = mode
        # Wire 0 and wire 1 are public constants. The next 512 are seed bits.
        self.base = 514
        self.kind = bytearray(self.base)
        self.left = array('I', [0]) * self.base
        self.right = array('I', [0]) * self.base
        self.depth = array('I', [0]) * self.base

    def gate(self, kind, a, b):
        if a == b:
            return a if kind == AND else 0
        if kind == AND:
            if a == 0 or b == 0:
                return 0
            if a == 1 or b == 1:
                return b if a == 1 else a
        elif a == 0 or b == 0:
            return b if a == 0 else a
        wire = len(self.kind)
        self.kind.append(kind)
        self.left.append(a)
        self.right.append(b)
        self.depth.append(max(self.depth[a], self.depth[b]) + int(kind == AND))
        return wire

    def combine(self, kind, x, y):
        return [self.gate(kind, a, b) for a, b in zip(x, y, strict=True)]

    def plus(self, x, y):
        bits = self.combine(XOR, x, y)
        prop = bits[:63]
        gen = self.combine(AND, x[:63], y[:63])
        if self.mode == 'ripple':
            for i in range(1, 63):
                gen[i] = self.gate(XOR, gen[i], self.gate(AND, prop[i], gen[i - 1]))
        else:
            # Brent–Kung up-sweep then down-sweep. Carry out of bit 63 is unused.
            def merge(i, step):
                gen[i] = self.gate(XOR, gen[i], self.gate(AND, prop[i], gen[i - step]))
                prop[i] = self.gate(AND, prop[i], prop[i - step])

            for step in (1, 2, 4, 8, 16, 32):
                for i in range(2 * step - 1, 63, 2 * step):
                    merge(i, step)
            for step in (16, 8, 4, 2, 1):
                for i in range(3 * step - 1, 63, 2 * step):
                    merge(i, step)
        return self.combine(XOR, bits, [0] + gen)

    def majority(self, x, y, z, xy):
        return self.combine(XOR, self.combine(AND, x, y), self.combine(AND, xy, z))

    def add_many(self, *terms):
        queue = list(terms)
        while len(queue) > 2:
            x, y, z = queue[:3]
            xy = self.combine(XOR, x, y)
            summed = self.combine(XOR, xy, z)
            carry = self.majority(x, y, z, xy)
            queue = queue[3:] + [summed, [0] + carry[:-1]]
        return self.plus(*queue)

    def sigma(self, x, a, b, c, shift=False):
        last = x[c:] + [0] * c if shift else rotate(x, c)
        return self.combine(XOR, self.combine(XOR, rotate(x, a), rotate(x, b)), last)

    def compress(self, state, block, constants):
        w = list(block)
        for t in range(16, 80):
            w.append(self.add_many(w[t - 16], self.sigma(w[t - 15], 1, 8, 7, True),
                                   w[t - 7], self.sigma(w[t - 2], 19, 61, 6, True)))
        a, b, c, d, e, f, g, h = state
        for t in range(80):
            choose = self.combine(XOR, g, self.combine(AND, e, self.combine(XOR, f, g)))
            maj = self.majority(a, b, c, self.combine(XOR, a, b))
            t1 = self.add_many(h, self.sigma(e, 14, 18, 41), choose, word(constants[t]), w[t])
            t2 = self.plus(self.sigma(a, 28, 34, 39), maj)
            a, b, c, d, e, f, g, h = self.plus(t1, t2), a, b, c, self.plus(d, t1), e, f, g
        return [self.plus(x, y) for x, y in zip(state, (a, b, c, d, e, f, g, h), strict=True)]

    def build(self):
        iv, constants = sha_constants()
        iv = [word(v) for v in iv]
        seed = [list(range(2 + start, 66 + start)) for start in range(0, 512, 64)]
        padded_key = KEY.ljust(128, b'\0')
        payload = seed
        for pad in (0x36, 0x5c):
            prefix = bytes(b ^ pad for b in padded_key)
            public_block = [word(int.from_bytes(prefix[i:i + 8], 'big')) for i in range(0, 128, 8)]
            initial = self.compress(iv, public_block, constants)
            require(all(wire < 2 for row in initial for wire in row), 'public prefix did not fold')
            # Both HMAC messages contain 128 prefix bytes and 64 payload bytes.
            final_block = payload + [word(1 << 63)] + [word(0) for _ in range(6)] + [word(192 * 8)]
            payload = self.compress(initial, final_block, constants)
        return payload

    def schedule(self, outputs):
        live = bytearray(len(self.kind))
        for row in outputs:
            for wire in row:
                live[wire] = 1
        for w in range(len(live) - 1, self.base - 1, -1):
            if live[w]:
                live[self.left[w]] = live[self.right[w]] = 1
        depth = max(self.depth[w] for row in outputs for w in row)
        layers = [(array('I'), array('I')) for _ in range(depth + 1)]
        for w in range(self.base, len(live)):
            if live[w]:
                # All multiplications consume earlier layers. Local XORs then run in wire order.
                layers[self.depth[w]][int(self.kind[w] == XOR)].append(w)
        return layers


def next_share(x):
    return (x >> 1) | ((x & 1) << 2)


def product(x, y, masks):
    return (x & y) ^ (x & next_share(y)) ^ (next_share(x) & y) ^ masks ^ next_share(masks)


def parity(x):
    return x.bit_count() & 1


def execute(circuit, outputs, layers, seed):
    shares = bytearray(len(circuit.kind))
    shares[1] = 1
    rng = random.Random(hashlib.sha256(b'public fixture/' + seed).digest())
    for i in range(8):
        value = int.from_bytes(seed[i * 8:i * 8 + 8], 'big')
        for j in range(64):
            pair = rng.getrandbits(2)
            shares[2 + 64 * i + j] = pair | ((parity(pair) ^ ((value >> j) & 1)) << 2)
    digest = hashlib.sha256()
    size = 0
    for multiplies, local_xors in layers:
        width = (len(multiplies) + 7) // 8
        links = [bytearray(width) for _ in range(3)]
        for i, w in enumerate(multiplies):
            value = product(shares[circuit.left[w]], shares[circuit.right[w]], rng.getrandbits(3))
            offset, bit = divmod(i, 8)
            for party in range(3):
                links[party][offset] |= ((value >> party) & 1) << bit
        for link in links:
            size += len(link)
            digest.update(link)
        # The next layer consumes shares decoded from the emitted bytes.
        for i, w in enumerate(multiplies):
            offset, bit = divmod(i, 8)
            shares[w] = sum(((link[offset] >> bit) & 1) << party for party, link in enumerate(links))
        for w in local_xors:
            shares[w] = shares[circuit.left[w]] ^ shares[circuit.right[w]]
    actual = b''.join(sum(parity(shares[w]) << j for j, w in enumerate(row)).to_bytes(8, 'big') for row in outputs)
    require(actual == hmac.digest(KEY, seed, 'sha512'), 'complete BIP-32 master HMAC mismatch')
    return {'hmac_hex': actual.hex(), 'three_link_payload_B': size, 'transcript_sha256': digest.hexdigest()}


def benchmark():
    for x in range(8):
        for y in range(8):
            for masks in range(8):
                require(parity(product(x, y, masks)) == (parity(x) & parity(y)), 'shared AND truth table')
    fixtures = {'zero': bytes(64), 'incrementing': bytes(range(64)), 'ones': b'\xff' * 64}
    rows = {}
    for mode in ('ripple', 'brent_kung'):
        circuit = Circuit(mode)
        outputs = circuit.build()
        layers = circuit.schedule(outputs)
        widths = [len(multiplies) for multiplies, _ in layers[1:]]
        require(not layers[0][0] and widths and all(widths), 'invalid AND layer schedule')
        runs = {name: execute(circuit, outputs, layers, seed) for name, seed in fixtures.items()}
        size = runs['zero']['three_link_payload_B']
        require(all(r['three_link_payload_B'] == 3 * sum((w + 7) // 8 for w in widths) for r in runs.values()), 'payload accounting')
        rows[mode] = {'and_rounds': len(widths), 'live_and_gates': sum(widths),
                      'live_xor_gates': sum(len(local) for _, local in layers), 'and_gates_per_round': widths,
                      'three_link_payload_B': size, 'fixtures': runs}
    delta = {k: rows['brent_kung'][k] - rows['ripple'][k] for k in ('and_rounds', 'live_and_gates', 'three_link_payload_B')}
    return {'schema': 1, 'computation': 'BIP32 master HMAC-SHA512, public key string, 64-byte secret input',
            'packing': 'One bit per live AND per link. Each synchronous round starts at a byte boundary on each of three links.',
            'scope': 'Public synthetic fixtures. Payload excludes transport headers, commitments, repetitions and proof encoding. No network latency measured.',
            'circuits': rows, 'prefix_minus_ripple': delta}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    result = benchmark()
    if args.replay:
        require(json.loads(DATA.read_text(encoding='utf-8')) == result, 'dataset replay mismatch')
    else:
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATA.parent, delete=False) as f:
            json.dump(result, f, separators=(',', ':'))
            f.write('\n')
        Path(f.name).replace(DATA)
    compact = {name: {k: row[k] for k in result['prefix_minus_ripple']} for name, row in result['circuits'].items()}
    print(json.dumps({'status': 'replay_passed' if args.replay else 'passed', 'dataset': str(DATA.relative_to(ROOT)),
                      'circuits': compact, 'prefix_minus_ripple': result['prefix_minus_ripple']}))


if __name__ == '__main__':
    main()
