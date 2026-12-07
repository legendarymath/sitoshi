"""Measure the interactive Boolean arithmetic for the BIP-32 master HMAC.

Each of three parties holds two adjacent shares in a replicated XOR sharing.
An AND sends one masked output bit from each party to its predecessor. XOR
and inversion are local. All ANDs at one nonlinear depth share one message
per sender. The circuit fixes the layout, so only final-byte padding is sent.
The tapes and secret inputs here are public, deterministic test fixtures.
"""

import argparse
import hashlib
import hmac
import json
import os
import tempfile
from collections import Counter
from math import isqrt
from pathlib import Path


MASK = (1 << 64) - 1
KEY = b'Bitcoin seed'
DATASET = Path('benchmarks/bip32_hmac_recovery_round_schedule.json')


def check(condition, message):
    if not condition:
        raise ValueError(message)


def cube_root(n):
    low, high = 0, 1 << ((n.bit_length() + 2) // 3)
    while low + 1 < high:
        middle = (low + high) // 2
        if middle ** 3 <= n:
            low = middle
        else:
            high = middle
    return low


primes = []
number = 2
while len(primes) < 80:
    if all(number % p for p in primes if p * p <= number):
        primes.append(number)
    number += 1
IV = tuple(isqrt(p << 128) & MASK for p in primes[:8])
K = tuple(cube_root(p << 192) & MASK for p in primes)


def rotate(x, n):
    return ((x >> n) | (x << (64 - n))) & MASK


def public_midstate(pad):
    # The first HMAC block is public and identical for all 64-byte seeds.
    block = bytes(x ^ pad for x in KEY.ljust(128, b'\0'))
    w = [int.from_bytes(block[i:i + 8], 'big') for i in range(0, 128, 8)]
    for t in range(16, 80):
        x, y = w[t - 15], w[t - 2]
        s0 = rotate(x, 1) ^ rotate(x, 8) ^ (x >> 7)
        s1 = rotate(y, 19) ^ rotate(y, 61) ^ (y >> 6)
        w.append((w[t - 16] + s0 + w[t - 7] + s1) & MASK)
    a, b, c, d, e, f, g, h = IV
    for k, word in zip(K, w):
        big1 = rotate(e, 14) ^ rotate(e, 18) ^ rotate(e, 41)
        big0 = rotate(a, 28) ^ rotate(a, 34) ^ rotate(a, 39)
        t1 = (h + big1 + (g ^ (e & (f ^ g))) + k + word) & MASK
        t2 = (big0 + (a ^ ((a ^ b) & (a ^ c)))) & MASK
        a, b, c, d, e, f, g, h = (t1 + t2) & MASK, a, b, c, (d + t1) & MASK, e, f, g
    return tuple((x + y) & MASK for x, y in zip(IV, (a, b, c, d, e, f, g, h)))


def constant(x):
    return tuple((x >> i) & 1 for i in range(64))


class Circuit:
    # Each literal is twice its wire index plus an optional inversion bit.
    # Wire zero is the public zero. Wires 1 through 512 are the seed bits.
    def __init__(self, schedule):
        self.schedule = schedule
        self.ops = [None] * 513
        self.depth = [0] * 513
        self.intern = {}

    def gate(self, kind, a, b):
        if a > b:
            a, b = b, a
        key = (kind, a, b)
        previous = self.intern.get(key)
        if previous is not None:
            return previous
        literal = len(self.ops) << 1
        self.intern[key] = literal
        self.ops.append(key)
        self.depth.append(max(self.depth[a >> 1], self.depth[b >> 1]) + (kind == 'and'))
        return literal

    def xor(self, a, b):
        inversion = (a ^ b) & 1
        a, b = a & ~1, b & ~1
        if a == b:
            return inversion
        if not a or not b:
            return (a | b) ^ inversion
        return self.gate('xor', a, b) ^ inversion

    def both(self, a, b):
        if a == 0 or b == 0 or a == (b ^ 1):
            return 0
        if a == 1 or a == b:
            return b
        if b == 1:
            return a
        return self.gate('and', a, b)

    def majority(self, x, y, z):
        return self.xor(x, self.both(self.xor(x, y), self.xor(x, z)))

    def add(self, a, b):
        carry = 0
        total = []
        for i, (x, y) in enumerate(zip(a, b)):
            parity = self.xor(x, y)
            total.append(self.xor(parity, carry))
            if i < 63:
                carry = self.xor(x, self.both(parity, self.xor(x, carry)))
        return tuple(total)

    def add_many(self, *words):
        terms = list(words)
        if self.schedule == 'carry_save':
            while len(terms) >= 3:
                a, b, c = terms[:3]
                parity = tuple(self.xor(self.xor(x, y), z) for x, y, z in zip(a, b, c))
                carry = (0,) + tuple(self.majority(a[i], b[i], c[i]) for i in range(63))
                terms = terms[3:] + [parity, carry]
        result = terms[0]
        for term in terms[1:]:
            result = self.add(result, term)
        return result

    def sigma(self, word, p, q, r, shift=False):
        x = word[p:] + word[:p]
        y = word[q:] + word[:q]
        z = word[r:] + ((0,) * r if shift else word[:r])
        return tuple(self.xor(self.xor(i, j), k) for i, j, k in zip(x, y, z))

    def finish_hash(self, midstate, message):
        # The public pad block and the 64-byte message total 1536 bits.
        w = list(message) + [constant(1 << 63)] + [constant(0)] * 6 + [constant(1536)]
        for t in range(16, 80):
            s0 = self.sigma(w[t - 15], 1, 8, 7, shift=True)
            s1 = self.sigma(w[t - 2], 19, 61, 6, shift=True)
            w.append(self.add_many(w[t - 16], s0, w[t - 7], s1))
        start = tuple(constant(x) for x in midstate)
        a, b, c, d, e, f, g, h = start
        for k, word in zip(K, w):
            choose = tuple(self.xor(z, self.both(x, self.xor(y, z))) for x, y, z in zip(e, f, g))
            maj = tuple(self.majority(x, y, z) for x, y, z in zip(a, b, c))
            t1 = self.add_many(h, self.sigma(e, 14, 18, 41), choose, constant(k), word)
            t2 = self.add(self.sigma(a, 28, 34, 39), maj)
            a, b, c, d, e, f, g, h = self.add(t1, t2), a, b, c, self.add(d, t1), e, f, g
        return tuple(self.add(x, y) for x, y in zip(start, (a, b, c, d, e, f, g, h)))

    def build(self):
        words = tuple(tuple(2 * (1 + 64 * j + i) for i in range(64)) for j in range(8))
        inner = self.finish_hash(public_midstate(0x36), words)
        self.output = self.finish_hash(public_midstate(0x5c), inner)
        self.intern.clear()
        # Retain only gates feeding at least one of the 512 output bits.
        live = bytearray(len(self.ops))
        for word in self.output:
            for literal in word:
                live[literal >> 1] = 1
        self.order = []
        for idx in range(len(live) - 1, 512, -1):
            if live[idx]:
                _, a, b = self.ops[idx]
                live[a >> 1] = live[b >> 1] = 1
                self.order.append(idx)
        self.order.reverse()
        counts = Counter(self.depth[i] for i in self.order if self.ops[i][0] == 'and')
        self.layers = [counts[d] for d in range(1, max(counts) + 1)]
        check(all(self.layers), 'empty communication round')
        # Messages are in round order, then sender order, then gate order.
        starts, strides, length = {}, {}, 0
        for depth, count in enumerate(self.layers, start=1):
            starts[depth] = length
            strides[depth] = (count + 7) // 8
            length += 3 * strides[depth]
        self.wire_bytes = length
        self.slots = {}
        seen = Counter()
        for i in self.order:
            if self.ops[i][0] == 'and':
                d = self.depth[i]
                slot = seen[d]
                self.slots[i] = (starts[d] + slot // 8, strides[d], slot % 8)
                seen[d] += 1
        return self


def next_shares(x):
    return (x >> 1) | ((x & 1) << 2)


def output_bytes(circuit, bit_value):
    return b''.join(sum(bit_value(lit) << i for i, lit in enumerate(word)).to_bytes(8, 'big')
                    for word in circuit.output)


def fixtures(circuit, seed):
    domain = b'Sitoshi BIP32 public fixture v1/' + circuit.schedule.encode() + seed
    coins = hashlib.shake_256(domain + b'/input').digest(512)
    masks = hashlib.shake_256(domain + b'/and').digest(len(circuit.ops))
    inputs = bytearray(513)
    for j in range(8):
        word = int.from_bytes(seed[8*j:8*j + 8], 'big')
        for i in range(64):
            pos = 64*j + i
            pair = coins[pos] & 3
            last = ((word >> i) & 1) ^ (pair.bit_count() & 1)
            inputs[pos + 1] = pair | (last << 2)
    return inputs, masks


def record(circuit, inputs, masks):
    shares = bytearray(len(circuit.ops))
    shares[:513] = inputs
    wire = bytearray(circuit.wire_bytes)
    for i in circuit.order:
        kind, a, b = circuit.ops[i]
        x = shares[a >> 1] ^ (a & 1)
        y = shares[b >> 1] ^ (b & 1)
        if kind == 'xor':
            shares[i] = x ^ y
            continue
        random_share = masks[i] & 7
        z = (x & y) ^ (x & next_shares(y)) ^ (next_shares(x) & y)
        z ^= random_share ^ next_shares(random_share)
        shares[i] = z
        start, stride, shift = circuit.slots[i]
        for party in range(3):
            wire[start + party * stride] |= ((z >> party) & 1) << shift
    result = output_bytes(circuit, lambda lit: (shares[lit >> 1].bit_count() ^ lit) & 1)
    return wire, result


class TranscriptMismatch(ValueError):
    pass


def replay_party(circuit, inputs, masks, wire, party):
    # Independently compute the sender's bit from just its two adjacent shares.
    neighbor = (party + 1) % 3
    def project(bits):
        return ((bits >> party) & 1) | (((bits >> neighbor) & 1) << 1)
    pairs = bytearray(len(circuit.ops))
    pairs[:513] = bytes(project(v) for v in inputs)
    public_one = project(1)
    def read(lit):
        return pairs[lit >> 1] ^ (public_one if lit & 1 else 0)
    for i in circuit.order:
        kind, a, b = circuit.ops[i]
        x, y = read(a), read(b)
        if kind == 'xor':
            pairs[i] = x ^ y
            continue
        x0, x1, y0, y1 = x & 1, x >> 1, y & 1, y >> 1
        random_pair = project(masks[i])
        sent = (x0 & y0) ^ (x0 & y1) ^ (x1 & y0) ^ (random_pair & 1) ^ (random_pair >> 1)
        start, stride, shift = circuit.slots[i]
        if sent != ((wire[start + party * stride] >> shift) & 1):
            raise TranscriptMismatch('sender bit disagrees with its local view')
        received = (wire[start + neighbor * stride] >> shift) & 1
        pairs[i] = sent | (received << 1)
    return (output_bytes(circuit, lambda lit: read(lit) & 1),
            output_bytes(circuit, lambda lit: read(lit) >> 1))


def benchmark(schedule):
    circuit = Circuit(schedule).build()
    seeds = [bytes(64), bytes([255]) * 64, hashlib.sha512(b'Sitoshi BIP32 schedule fixture').digest()]
    cases = []
    for seed in seeds:
        inputs, masks = fixtures(circuit, seed)
        wire, result = record(circuit, inputs, masks)
        expected = hmac.digest(KEY, seed, 'sha512')
        check(result == expected, 'complete HMAC differs from hashlib')
        views = [replay_party(circuit, inputs, masks, wire, p) for p in range(3)]
        for party in range(3):
            check(views[party][1] == views[(party + 1) % 3][0], 'adjacent output shares differ')
        opened = bytes(a ^ b ^ c for a, b, c in zip(*(view[0] for view in views)))
        check(opened == expected, 'independent views reconstruct the wrong HMAC')
        cases.append({'seed_hex': seed.hex(), 'hmac_sha512': result.hex(),
                      'message_bytes': len(wire), 'messages_sha256': hashlib.sha256(wire).hexdigest()})
    wire[0] ^= 1
    try:
        replay_party(circuit, inputs, masks, wire, 0)
    except TranscriptMismatch:
        pass
    else:
        raise ValueError('changed sender message passed replay')
    return {'schedule': schedule, 'and_gates': sum(circuit.layers),
            'xor_gates': len(circuit.order) - sum(circuit.layers), 'rounds': len(circuit.layers),
            'and_gates_by_round': circuit.layers, 'serialized_message_bytes': circuit.wire_bytes,
            'final_byte_padding_bits': 8 * circuit.wire_bytes - 3 * sum(circuit.layers),
            'changed_sender_bit_rejected': True, 'fixtures': cases}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    sequential = benchmark('sequential')
    carry_save = benchmark('carry_save')
    check([r['hmac_sha512'] for r in sequential['fixtures']] ==
          [r['hmac_sha512'] for r in carry_save['fixtures']], 'schedule disagreement')
    deltas = {field: carry_save[field] - sequential[field]
              for field in ('rounds', 'and_gates', 'serialized_message_bytes')}
    results = {'schema': 1, 'workload': 'BIP-32 master HMAC-SHA512 over a 64-byte seed',
               'scope': 'Honest replicated-sharing simulation with deterministic local tapes. Bytes include all three senders and per-round byte padding. They exclude setup, output opening, transport headers and any proof system. Rounds are circuit dependencies. No network latency, seed recovery proof or Core acceptance time was measured.',
               'schedules': [sequential, carry_save], 'carry_save_minus_sequential': deltas}
    if args.replay:
        check(json.loads(DATASET.read_text(encoding='utf-8')) == results, 'archived measurements differ')
    else:
        DATASET.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as temp:
            temp_path = Path(temp.name)
            try:
                json.dump(results, temp, indent=2, sort_keys=True)
                temp.write('\n')
            except BaseException:
                temp.close()
                temp_path.unlink(missing_ok=True)
                raise
        try:
            os.replace(temp_path, DATASET)
        finally:
            temp_path.unlink(missing_ok=True)
    print(json.dumps({'status': 'replay_passed' if args.replay else 'passed', 'dataset': str(DATASET),
                      'schedules': [{key: row[key] for key in ('schedule', 'rounds', 'and_gates', 'serialized_message_bytes')} for row in (sequential, carry_save)],
                      'carry_save_minus_sequential': deltas}, sort_keys=True))


if __name__ == '__main__':
    main()
