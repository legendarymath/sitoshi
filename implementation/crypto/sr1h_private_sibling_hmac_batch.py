"""Measure private BIP-32 ordinary child derivation for siblings of one branch.

Run with python3. The inputs and outputs of this circuit are private wires for a
larger relation. The local test reader inspects them using disposable fixtures.
The bytecode encodes only topology and verifier-selected indices. It is not a
proof. The two modes use the same SHA-512 and scalar arithmetic generators.
"""

import hashlib
import hmac
import json
import math
import os
import platform
import statistics
import struct
import subprocess
import sys
import time


ORDER = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)
MASK64 = (1 << 64) - 1
GATE = struct.Struct('<BII')
XOR, AND = 0, 1


def require(ok, message):
    if not ok:
        raise ValueError(message)


def cube_root(x):
    low, high = 0, 1 << ((x.bit_length() + 2) // 3)
    while high - low > 1:
        mid = (low + high) // 2
        if mid ** 3 <= x:
            low = mid
        else:
            high = mid
    return low


def sha_constants():
    primes = []
    p = 2
    while len(primes) < 80:
        if all(p % d for d in range(2, math.isqrt(p) + 1)):
            primes.append(p)
        p += 1
    iv = [math.isqrt(p << 128) & MASK64 for p in primes[:8]]
    rounds = [cube_root(p << 192) & MASK64 for p in primes]
    return iv, rounds


IV, ROUND = sha_constants()


def bits(x, n):
    return [(x >> j) & 1 for j in range(n)]


def octets(data):
    return [bits(x, 8) for x in data]


def little_word(big_endian_octets):
    return [bit for byte in reversed(big_endian_octets) for bit in byte]


def big_octets(word):
    return [word[i:i + 8] for i in range(len(word) - 8, -1, -8)]


class Tape:
    def __init__(self, input_bytes):
        self.input_bytes = input_bytes
        self.first_gate = 2 + 8 * input_bytes
        self.next_id = self.first_gate
        self.code = bytearray()
        self.count = [0, 0]
        self.compressions = 0

    def inputs(self):
        return [list(range(2 + 8 * i, 10 + 8 * i)) for i in range(self.input_bytes)]

    def gate(self, op, a, b):
        if op == XOR:
            if a == b:
                return 0
            if a == 0 or b == 0:
                return b if a == 0 else a
        else:
            if a == 0 or b == 0:
                return 0
            if a == b or b == 1:
                return a
            if a == 1:
                return b
        wire = self.next_id
        self.next_id += 1
        self.code.extend(GATE.pack(op, a, b))
        self.count[op] += 1
        return wire

    def xor(self, a, b):
        return self.gate(XOR, a, b)

    def both(self, a, b):
        return self.gate(AND, a, b)

    def either(self, a, b):
        return self.xor(self.xor(a, b), self.both(a, b))

    def select(self, flag, yes, no):
        return self.xor(no, self.both(flag, self.xor(yes, no)))

    def add(self, a, b):
        carry = 0
        out = []
        for x, y in zip(a, b, strict=True):
            xy = self.xor(x, y)
            out.append(self.xor(xy, carry))
            carry = self.xor(x, self.both(xy, self.xor(x, carry)))
        return out, carry

    def sum64(self, *terms):
        out = terms[0]
        for term in terms[1:]:
            out, _ = self.add(out, term)
        return out

    def sigma(self, w, a, b, c, shift=False):
        out = []
        for i in range(64):
            last = 0 if shift and i + c >= 64 else w[(i + c) % 64]
            out.append(self.xor(self.xor(w[(i + a) % 64], w[(i + b) % 64]), last))
        return out

    def compress(self, state, block, keep=8):
        require(len(state) == 8 and len(block) == 128, 'compression shape')
        self.compressions += 1
        w = [little_word(block[i:i + 8]) for i in range(0, 128, 8)]
        for t in range(16, 80):
            w.append(self.sum64(w[t - 16], self.sigma(w[t - 15], 1, 8, 7, True),
                                w[t - 7], self.sigma(w[t - 2], 19, 61, 6, True)))
        a, b, c, d, e, f, g, h = state
        for t in range(80):
            choose = [self.select(x, y, z) for x, y, z in zip(e, f, g)]
            majority = [self.xor(x, self.both(self.xor(x, y), self.xor(x, z)))
                        for x, y, z in zip(a, b, c)]
            t1 = self.sum64(h, self.sigma(e, 14, 18, 41), choose, bits(ROUND[t], 64), w[t])
            t2 = self.sum64(self.sigma(a, 28, 34, 39), majority)
            a, b, c, d, e, f, g, h = self.sum64(t1, t2), a, b, c, self.sum64(d, t1), e, f, g
        end = [a, b, c, d, e, f, g, h]
        return [self.sum64(state[i], end[i]) for i in range(keep)]

    def pads(self, chain):
        iv = [bits(x, 64) for x in IV]
        key_block = chain + octets(bytes(96))
        states = []
        for byte in (0x36, 0x5c):
            mask = bits(byte, 8)
            block = [[self.xor(x, y) for x, y in zip(part, mask)] for part in key_block]
            states.append(self.compress(iv, block))
        return states

    def offset(self, states, message):
        def tail(payload):
            length = ((128 + len(payload)) * 8).to_bytes(16, 'big')
            return payload + octets(b'\x80' + bytes(111 - len(payload)) + length)
        inner = self.compress(states[0], tail(message))
        digest = [byte for word in inner for byte in big_octets(word)]
        left = self.compress(states[1], tail(digest), keep=4)
        return [bit for word in reversed(left) for bit in word]

    def nonzero(self, word):
        out = 0
        for x in word:
            out = self.either(out, x)
        return out

    def below_order(self, word):
        _, at_least_order = self.add(word, bits((1 << 256) - ORDER, 256))
        return self.xor(1, at_least_order)

    def child(self, parent, parent_ok, offset):
        raw, overflow = self.add(parent, offset)
        reduced, crosses_order = self.add(raw, bits((1 << 256) - ORDER, 256))
        subtract = self.either(overflow, crosses_order)
        result = [self.select(subtract, r, s) for r, s in zip(reduced, raw)]
        valid = self.both(parent_ok, self.both(self.below_order(offset), self.nonzero(result)))
        return valid, result


def compile_siblings(indices, shared):
    require(bool(indices) and len(set(indices)) == len(indices), 'distinct child indices required')
    require(all(type(i) is int and 0 <= i < 2 ** 31 for i in indices), 'ordinary child indices required')
    tape = Tape(97)
    inputs = tape.inputs()
    chain, point = inputs[:32], inputs[32:65]
    parent = little_word(inputs[65:])
    parent_ok = tape.both(tape.nonzero(parent), tape.below_order(parent))
    saved = tape.pads(chain) if shared else None
    outputs = []
    for index in indices:
        states = saved if shared else tape.pads(chain)
        offset = tape.offset(states, point + octets(index.to_bytes(4, 'big')))
        outputs.append(tape.child(parent, parent_ok, offset))
    return tape, outputs


def evaluate(tape, cases):
    require(0 < len(cases) <= 8 and all(len(x) == tape.input_bytes for x in cases), 'input shape')
    values = bytearray([0, (1 << len(cases)) - 1])
    for column in zip(*cases, strict=True):
        for bit in range(8):
            values.append(sum(((v >> bit) & 1) << lane for lane, v in enumerate(column)))
    require(len(values) == tape.first_gate, 'wire numbering')
    for op, a, b in GATE.iter_unpack(tape.code):
        values.append(values[a] ^ values[b] if op == XOR else values[a] & values[b])
    require(len(values) == tape.next_id, 'instruction count')
    return values


def read_output(values, output, lane):
    valid, word = output
    value = sum(((values[wire] >> lane) & 1) << i for i, wire in enumerate(word))
    return (values[valid] >> lane) & 1, value


def enc(x):
    return x.to_bytes(32, 'big')


def compressed_point(scalar):
    # SEC1 DER for a disposable secp256k1 test scalar. No wallet files are read.
    der = bytes.fromhex('302e0201010420') + enc(scalar) + bytes.fromhex('a00706052b8104000a')
    proc = subprocess.run(['openssl', 'ec', '-inform', 'DER', '-pubout', '-outform', 'DER',
                           '-conv_form', 'compressed'], input=der, capture_output=True, check=True)
    prefix = bytes.fromhex('3036301006072a8648ce3d020106052b8104000a032200')
    require(proc.stdout.startswith(prefix) and len(proc.stdout) == len(prefix) + 33, 'unexpected OpenSSL SPKI')
    point = proc.stdout[len(prefix):]
    require(point[0] in (2, 3), 'compressed point prefix')
    return point


def fixtures():
    cases = []
    for lane in range(8):
        # Pairs share a scalar; alternating lanes share a chain code. Both inputs matter.
        seed = hashlib.sha256(b'Sitoshi/branch-scalar/' + bytes([lane // 2])).digest()
        parent = 1 + int.from_bytes(seed, 'big') % (ORDER - 1)
        chain = hashlib.sha256(b'Sitoshi/branch-chain/' + bytes([lane % 2])).digest()
        cases.append(chain + compressed_point(parent) + enc(parent))
    return cases


def reference(case, index):
    chain, point = case[:32], case[32:65]
    parent = int.from_bytes(case[65:], 'big')
    digest = hmac.digest(chain, point + index.to_bytes(4, 'big'), 'sha512')
    offset = int.from_bytes(digest[:32], 'big')
    child = (parent + offset) % ORDER
    return int(0 < parent < ORDER and offset < ORDER and child != 0), child


def boundary_test():
    pairs = [(1, 0), (ORDER - 1, 0), (ORDER - 1, 1), (ORDER - 1, 2),
             (ORDER - 1, ORDER - 1), (1, ORDER), (0, 1), (ORDER, 1)]
    tape = Tape(64)
    source = tape.inputs()
    parent, offset = little_word(source[:32]), little_word(source[32:])
    output = tape.child(parent, tape.both(tape.nonzero(parent), tape.below_order(parent)), offset)
    values = evaluate(tape, [enc(a) + enc(b) for a, b in pairs])
    for lane, (a, b) in enumerate(pairs):
        want = (a + b) % ORDER
        valid, result = read_output(values, output, lane)
        require(valid == int(0 < a < ORDER and b < ORDER and want != 0), 'scalar validity')
        require(not valid or result == want, 'scalar reduction')
    for bad in ([0, 0], [2 ** 31], [-1], []):
        try:
            compile_siblings(bad, True)
        except ValueError:
            continue
        raise RuntimeError('accepted out-of-domain child list')


def panel(indices, cases, shared):
    tape, outputs = compile_siblings(indices, shared)
    expected = [[reference(case, index) for index in indices] for case in cases]
    require(all(v for row in expected for v, _ in row), 'invalid ordinary fixture')
    require(len({x for row in expected for _, x in row}) == len(cases) * len(indices), 'fixture collision')
    timings = []
    for _ in range(3):
        start = time.process_time_ns()
        values = evaluate(tape, cases)
        timings.append(time.process_time_ns() - start)
        for lane, row in enumerate(expected):
            for output, want in zip(outputs, row, strict=True):
                require(read_output(values, output, lane) == want, 'BIP-32 reference mismatch')
    require(tape.compressions == (2 + 2 * len(indices) if shared else 4 * len(indices)), 'compression count')
    topology = hashlib.sha256(tape.code)
    for valid, word in outputs:
        for wire in [valid] + word:
            topology.update(struct.pack('<I', wire))
    return {'sha512_compressions': tape.compressions, 'and_gates': tape.count[AND],
            'xor_gates': tape.count[XOR], 'topology_and_outputs_sha256': topology.hexdigest(),
            'eight_lane_evaluation_cpu_ns': timings, 'median_evaluation_cpu_ns': statistics.median(timings)}


def main():
    if hasattr(os, 'sched_setaffinity'):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    boundary_test()
    cases = fixtures()
    results = []
    for indices in ([0], [0, 1, 256, 2 ** 31 - 1]):
        separate = panel(indices, cases, False)
        shared = panel(indices, cases, True)
        delta = separate['and_gates'] - shared['and_gates']
        if len(indices) == 1:
            require(separate['topology_and_outputs_sha256'] == shared['topology_and_outputs_sha256'], 'singleton drift')
        else:
            require(delta > 0 and shared['xor_gates'] < separate['xor_gates'], 'no circuit saving')
        results.append({'indices': indices, 'separate': separate, 'shared': shared, 'and_gates_saved': delta})
    print(json.dumps({'status': 'PASS', 'panels': results, 'branch_fixtures': len(cases),
                      'scalar_boundary_cases': 8, 'python': sys.version.split()[0], 'machine': platform.machine(),
                      'scope': 'Terminal ordinary child derivation within one private branch. Counts cover emitted Boolean gates in this compiler. CPU covers eight packed assignments in the Python bytecode reader. Parent scalar-to-point consistency, linkage to the hardened ancestor, spent scripts, payment authorization, proof serialization, soundness and proof verification are outside this measurement.'}, sort_keys=True))


if __name__ == '__main__':
    main()
