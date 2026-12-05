"""Compare two R1CS encodings of the three private CKD additions in BIP-86.

Both systems work over secp256k1's coordinate field P. Each HMAC left half
enters as 256 Boolean wires. The account scalar exits on the same kind of
wires. This file includes canonical ranges and the BIP-32 zero-key rules.
HMAC execution supplies test witnesses; HMAC itself is outside these rows.
"""
import hashlib
import hmac
import json
import os
import platform
import statistics
import struct
import time
from pathlib import Path

import z3

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
ONE = {0: 1}
ZERO = {}
LIMB = 1 << 64


def check(ok, message):
    if not ok:
        raise ValueError(message)


def lc(*terms):
    result = {}
    for coeff, expr in terms:
        for wire, value in expr.items():
            result[wire] = (result.get(wire, 0) + coeff * value) % P
    return {wire: value for wire, value in result.items() if value}


def pack(bits):
    return lc(*[(1 << i, bit) for i, bit in enumerate(bits)])


class Circuit:
    def __init__(self):
        self.values = [1]
        self.rows = []
        self.mults = 0

    def wire(self, value):
        idx = len(self.values)
        self.values.append(value % P)
        return {idx: 1}

    def mul(self, left, right, output):
        self.rows.append((left, right, output))
        self.mults += 1

    def equal_zero(self, expr):
        self.rows.append((expr, ONE, ZERO))

    def bit(self, value):
        wire = self.wire(value)
        self.mul(wire, lc((1, wire), (-1, ONE)), ZERO)
        return wire

    def canonical(self, value, nonzero):
        check(0 <= value < 1 << 256, 'fixture value exceeds bit width')
        bits = [self.bit((value >> i) & 1) for i in range(256)]
        # less tracks whether the low i bits of value are below those of N.
        less, less_value = ZERO, 0
        for i, bit in enumerate(bits):
            digit = (value >> i) & 1
            bound = (N >> i) & 1
            next_value = int(digit < bound or (digit == bound and less_value))
            nxt = self.wire(next_value)
            if bound:
                self.mul(bit, less, lc((1, nxt), (-1, ONE), (1, bit)))
            else:
                self.mul(lc((1, ONE), (-1, bit)), less, nxt)
            less, less_value = nxt, next_value
        self.equal_zero(lc((1, less), (-1, ONE)))
        if nonzero:
            inverse = self.wire(pow(value, -1, P) if value % P else 0)
            self.mul(pack(bits), inverse, ONE)
        return bits

    def accepts(self):
        def val(expr):
            return sum(c * self.values[i] for i, c in expr.items()) % P
        return all(val(a) * val(b) % P == val(c) for a, b, c in self.rows)

    def encode(self):
        # Same sparse format for both systems. Each term is a u32 wire index
        # and a canonical 32-byte field coefficient. Witnesses are excluded.
        out = bytearray(struct.pack('<II', len(self.values), len(self.rows)))
        for row in self.rows:
            for expr in row:
                out.extend(struct.pack('<I', len(expr)))
                for idx, coeff in sorted(expr.items()):
                    out.extend(struct.pack('<I', idx))
                    out.extend(coeff.to_bytes(32, 'little'))
        return bytes(out)


def parity_edge(cs, a, b, c, q, av, bv):
    # E = a+b-c-q*N. Canonical ranges imply -2P < E < 2P.
    # This row leaves E in {-P,0,P}. Since N is odd, equality of
    # (a0 XOR b0) and (c0 XOR q) makes E even. Only zero remains.
    cs.equal_zero(lc((1, pack(a)), (1, pack(b)), (-1, pack(c)), (-N, q)))
    parity = cs.wire((av ^ bv) & 1)
    for left, right in ((a[0], b[0]), (c[0], q)):
        cs.mul(lc((2, left)), right, lc((1, left), (1, right), (-1, parity)))


def limb_edge(cs, a, b, c, q, av, bv, cv, qv):
    carry, carry_value = ZERO, 0
    for i in range(4):
        pos = 64 * i
        def digit(x):
            return (x >> pos) & (LIMB - 1)
        current = digit(av) + digit(bv) - digit(cv) - qv * digit(N) + carry_value
        next_value = current // LIMB
        nxt = ZERO
        if i < 3:
            # With two positive and two negative digits the carry is signed.
            # v*(v-1)*(v+1)=0 constrains it to {-1,0,1}.
            nxt = cs.wire(next_value)
            square_minus = cs.wire(next_value * (next_value - 1))
            cs.mul(nxt, lc((1, nxt), (-1, ONE)), square_minus)
            cs.mul(square_minus, lc((1, nxt), (1, ONE)), ZERO)
        span = slice(pos, pos + 64)
        cs.equal_zero(lc((1, pack(a[span])), (1, pack(b[span])),
                         (-1, pack(c[span])), (-digit(N), q),
                         (1, carry), (-LIMB, nxt)))
        carry, carry_value = nxt, next_value


def build(mode, scalars, tweaks):
    cs = Circuit()
    # The same child bit wires enter the following edge as the parent.
    keys = [cs.canonical(x, True) for x in scalars]
    offsets = [cs.canonical(x, False) for x in tweaks]
    common_rows = len(cs.rows)
    for i, bv in enumerate(tweaks):
        av, cv = scalars[i:i + 2]
        qv = int(av + bv >= N)
        q = cs.bit(qv)
        args = (cs, keys[i], offsets[i], keys[i + 1], q, av, bv)
        if mode == 'parity':
            parity_edge(*args)
        else:
            limb_edge(*args, cv, qv)
    return cs, common_rows


def integer_lemma():
    a, b, c, q, k, half = z3.Ints('parent tweak child quotient alias half')
    e = a + b - c - q * N
    domain = [a > 0, a < N, b >= 0, b < N, c > 0, c < N, q >= 0, q <= 1]
    def prove(*constraints):
        s = z3.Solver()
        s.set(timeout=8000)
        s.add(*constraints)
        answer = s.check()
        check(answer == z3.unsat, 'integer lemma: ' + str(answer))
    prove(*domain, z3.Or(e <= -2 * P, e >= 2 * P))
    prove(e > -2 * P, e < 2 * P, e == k * P, z3.Or(k <= -2, k >= 2))
    prove(z3.Or(e == P, e == -P), e == 2 * half)
    for x in (0, 1):
        for y in (0, 1):
            for z in (0, 1):
                for t in (0, 1):
                    check(((x ^ y) == (z ^ t)) == ((x + y - z - t * N) % 2 == 0), 'low bits')
    return ['integer residual bounded', 'field alias at most one prime', 'odd aliases excluded']


def point_add(a, b):
    if a is None or b is None:
        return b if a is None else a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    slope = (3 * x * x * pow(2 * y, -1, P) if a == b else (v - y) * pow(u - x, -1, P)) % P
    rx = (slope * slope - x - u) % P
    return rx, (slope * (x - rx) - y) % P


def public_key(k):
    acc, point = None, G
    while k:
        if k & 1:
            acc = point_add(acc, point)
        point = point_add(point, point)
        k >>= 1
    return bytes([2 | (acc[1] & 1)]) + acc[0].to_bytes(32, 'big')


def bip86_fixture():
    mnemonic = ' '.join(['abandon'] * 11 + ['about']).encode()
    seed = hashlib.pbkdf2_hmac('sha512', mnemonic, b'mnemonic', 2048)
    master = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    key, chain = int.from_bytes(master[:32], 'big'), master[32:]
    keys, tweaks = [key], []
    for level, idx in enumerate((0x80000056, 0x80000000, 0x80000000, 0, 0)):
        prefix = b'\x00' + key.to_bytes(32, 'big') if idx >> 31 else public_key(key)
        digest = hmac.digest(chain, prefix + idx.to_bytes(4, 'big'), 'sha512')
        tweak, chain = int.from_bytes(digest[:32], 'big'), digest[32:]
        key = (key + tweak) % N
        check(tweak < N and key != 0, 'invalid BIP-32 child in published fixture')
        if level < 3:
            keys.append(key)
            tweaks.append(tweak)
    expected = 'cc8a4bc64d897bddc5fbc2f670f7a8ba0b386779106cf1223c6fc5d7cd6fc115'
    check(public_key(key)[1:].hex() == expected, 'BIP-86 first receive internal key')
    return keys, tweaks, expected


def controls():
    # The last two cases obey the packed field equation for the specified
    # Boolean quotient. They exercise both signs of the parity lemma.
    vectors = [('zero_tweak', 1, 0, 1, True), ('wrap', N-1, 2, 1, True),
               ('zero_child', N-1, 1, 0, False), ('large_tweak', 1, N, 1, False),
               ('zero_parent', 0, 1, 1, False), ('wrong_child', 7, 4, 12, False)]
    # Exercise +/-P explicitly with quotient assignments independent of the
    # honest witness generator. Range and Boolean constraints remain active.
    aliases = [(N-1, P-(N-1)+1, 1, 0), (1, 0, P-N+1, 1)]
    for mode in ('limbs', 'parity'):
        for label, a, b, c, expected in vectors:
            cs, _ = build(mode, [a, c], [b])
            check(cs.accepts() == expected, mode + '/' + label)
        for a, b, c, qv in aliases:
            cs = Circuit()
            ab, bb, cb = cs.canonical(a, True), cs.canonical(b, False), cs.canonical(c, True)
            q = cs.bit(qv)
            check(abs(a+b-c-qv*N) == P, 'alias fixture')
            args = (cs, ab, bb, cb, q, a, b)
            if mode == 'parity':
                parity_edge(*args)
            else:
                limb_edge(*args, c, qv)
            check(not cs.accepts(), mode + '/field alias')
    return [v[0] for v in vectors] + ['positive prime alias', 'negative prime alias']


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    lemma = integer_lemma()
    keys, tweaks, receive = bip86_fixture()
    negative_and_boundary = controls()
    systems, results = {}, {}
    for mode in ('limbs', 'parity'):
        cs, common = build(mode, keys, tweaks)
        check(cs.accepts(), mode + '/account fixture')
        wire = cs.encode()
        systems[mode] = cs
        terms = sum(len(expr) for row in cs.rows for expr in row)
        results[mode] = {'common_range_and_bit_rows': common, 'addition_rows': len(cs.rows)-common,
                         'multiplication_rows': cs.mults, 'linear_rows': len(cs.rows)-cs.mults,
                         'total_rows': len(cs.rows), 'coefficient_entries': terms,
                         'coefficient_value_bytes': terms * 32, 'encoded_system_bytes': len(wire),
                         'system_sha256': hashlib.sha256(wire).hexdigest(), 'thread_ns': []}
    for trial in range(8):
        order = ('limbs', 'parity') if trial % 2 == 0 else ('parity', 'limbs')
        for mode in order:
            start = time.thread_time_ns()
            passed = systems[mode].accepts()
            elapsed = time.thread_time_ns() - start
            check(passed, 'timed replay')
            results[mode]['thread_ns'].append(elapsed)
    for result in results.values():
        result['median_replay_ns'] = statistics.median(result['thread_ns'])
    check(results['parity']['addition_rows'] < results['limbs']['addition_rows'], 'row comparison')
    print(json.dumps({'status': 'PASS', 'cpu': cpu, 'machine': platform.machine(),
                      'python': platform.python_version(), 'z3': z3.get_version_string(),
                      'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                      'bip86_receive_internal_key': receive, 'hardened_edges': len(tweaks),
                      'carry_quotients': [int(a+b >= N) for a, b in zip(keys, tweaks)],
                      'integer_lemma': lemma, 'controls': negative_and_boundary, 'systems': results,
                      'scope': 'Private scalar-addition relation over the secp256k1 base field. Timings replay decoded constraints on one host. Proof generation, proof bytes, HMAC linkage, funded outpoint binding and verifier time remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
