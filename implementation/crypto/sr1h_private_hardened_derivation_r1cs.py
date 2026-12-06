"""Check a private hardened-child relation over the secp256k1 base field.

Run with Python 3 and the OpenSSL CLI. All fixtures are public test material.
The output describes an arithmetic circuit and local assignment checks. It is
not a proof transcript. The verifier selects the hardened index and the public
account point and chain code. No witness or signing scalar is printed.
"""
import gc
import hashlib
import hmac
import json
import os
import subprocess
import time
from pathlib import Path

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
MASK = 2**64 - 1


def const(value):
    return -1 - value % P


ZERO, ONE = const(0), const(1)
UNIT = ((ONE, 1),)
EMPTY = ()


class Circuit:
    """A row (A,B,C) means dot(A,w) * dot(B,w) = dot(C,w) modulo P.

    Negative wire handles denote field literals. Public and private variable
    handles are distinct even when their assigned values coincide.
    """
    def __init__(self):
        self.values = []
        self.rows = []

    def value(self, wire):
        return -wire - 1 if wire < 0 else self.values[wire]

    def wire(self, value):
        self.values.append(value % P)
        return len(self.values) - 1

    def dot(self, terms):
        return sum(self.value(w) * k for w, k in terms) % P

    def equal_zero(self, terms):
        self.rows.append((tuple(terms), UNIT, EMPTY))

    def linear(self, *terms):
        if all(w < 0 for w, _ in terms):
            return const(self.dot(terms))
        out = self.wire(self.dot(terms))
        self.equal_zero(terms + ((out, -1),))
        return out

    def mul(self, x, y):
        if x == ZERO or y == ZERO:
            return ZERO
        if x == ONE or y == ONE:
            return y if x == ONE else x
        if x < 0 and y < 0:
            return const(self.value(x) * self.value(y))
        out = self.wire(self.value(x) * self.value(y))
        self.rows.append((((x, 1),), ((y, 1),), ((out, 1),)))
        return out

    def bits(self, value, width):
        result = []
        for j in range(width):
            b = self.wire((value >> j) & 1)
            self.rows.append((((b, 1),), ((b, 1), (ONE, -1)), EMPTY))
            result.append(b)
        return result

    def select(self, bit, low, high):
        if low == high or bit == ZERO or bit == ONE:
            return high if bit == ONE else low
        out = self.wire(self.value(low) + self.value(bit) * (self.value(high) - self.value(low)))
        self.rows.append((((bit, 1),), ((high, 1), (low, -1)), ((out, 1), (low, -1))))
        return out

    def xor(self, x, y):
        if x == ZERO or y == ZERO:
            return y if x == ZERO else x
        if x == y:
            return ZERO
        if x < 0 and y < 0:
            return const(self.value(x) ^ self.value(y))
        out = self.wire(self.value(x) ^ self.value(y))
        self.rows.append((((x, 2),), ((y, 1),), ((x, 1), (y, 1), (out, -1))))
        return out

    def nonzero(self, terms):
        value = self.dot(terms)
        inv = self.wire(pow(value, -1, P) if value else 0)
        self.rows.append((tuple(terms), ((inv, 1),), UNIT))

    def valid(self):
        return all((self.dot(a) * self.dot(b) - self.dot(d)) % P == 0
                   for a, b, d in self.rows)


def literal_bits(value, width):
    return [const((value >> j) & 1) for j in range(width)]


def packed(bits, scale=1):
    return [(w, scale << j) for j, w in enumerate(bits)]


def as_int(c, bits):
    return sum(c.value(w) << j for j, w in enumerate(bits))


def byte_list(data):
    return [literal_bits(v, 8) for v in data]


def be_bits(octets):
    return [w for octet in reversed(octets) for w in octet]


def mod_word(c, *words):
    total = sum(as_int(c, word) for word in words)
    result = c.bits(total & MASK, 64)
    carry = c.bits(total >> 64, (len(words) - 1).bit_length())
    terms = [term for word in words for term in packed(word)]
    c.equal_zero(terms + packed(result, -1) + packed(carry, -(1 << 64)))
    return result


def sha_constants():
    primes = []
    candidate = 2
    while len(primes) < 80:
        if all(candidate % p for p in primes if p * p <= candidate):
            primes.append(candidate)
        candidate += 1

    def fraction(p, degree):
        value = p << (degree * 64)
        lo, hi = 0, 1 << ((value.bit_length() + degree - 1) // degree)
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if mid**degree <= value:
                lo = mid
            else:
                hi = mid
        return literal_bits(lo & MASK, 64)

    return ([fraction(p, 2) for p in primes[:8]], [fraction(p, 3) for p in primes])


IV, ROUND = sha_constants()


def sigma(c, word, offsets, shift=False):
    def rotate(i):
        return word[i:] + word[:i]
    a, b, d = offsets
    tail = word[d:] + [ZERO] * d if shift else rotate(d)
    return [c.xor(c.xor(x, y), z) for x, y, z in zip(rotate(a), rotate(b), tail)]


def sha512(c, data, fused):
    length = len(data)
    data = data + byte_list(b'\x80' + bytes((111 - length) % 128) + (8 * length).to_bytes(16, 'big'))
    state = IV[:]
    for start in range(0, len(data), 128):
        words = [be_bits(data[j:j+8]) for j in range(start, start + 128, 8)]
        for j in range(16, 80):
            words.append(mod_word(c, words[j-16], sigma(c, words[j-15], (1, 8, 7), True),
                                  words[j-7], sigma(c, words[j-2], (19, 61, 6), True)))
        a, b, d, e, f, g, h, k = state
        for j, word in enumerate(words):
            choose = [c.select(x, z, y) for x, y, z in zip(f, g, h)]
            majority = [c.select(c.xor(x, y), x, z) for x, y, z in zip(a, b, d)]
            first = (k, sigma(c, f, (14, 18, 41)), choose, ROUND[j], word)
            second = (sigma(c, a, (28, 34, 39)), majority)
            if fused:
                next_a = mod_word(c, *first, *second)
                next_f = mod_word(c, *first, e)
            else:
                t1, t2 = mod_word(c, *first), mod_word(c, *second)
                next_a, next_f = mod_word(c, t1, t2), mod_word(c, e, t1)
            a, b, d, e, f, g, h, k = next_a, a, b, d, next_f, f, g, h
        state = [mod_word(c, old, new) for old, new in zip(state, (a, b, d, e, f, g, h, k))]
    return [word[j:j+8] for word in state for j in range(56, -1, -8)]


def hmac_child(c, key, parent, index, fused):
    key_block = key + byte_list(bytes(96))
    def pad(mask):
        fixed = literal_bits(mask, 8)
        return [[c.xor(x, y) for x, y in zip(octet, fixed)] for octet in key_block]
    message = byte_list(b'\x00') + parent + byte_list(index.to_bytes(4, 'big'))
    inner = sha512(c, pad(0x36) + message, fused)
    return sha512(c, pad(0x5c) + inner, fused)


def canonical(c, bits, nonzero):
    less = ZERO
    for j, bit in enumerate(bits):
        if (N >> j) & 1:
            less = c.select(bit, ONE, less)
        else:
            less = c.select(bit, less, ZERO)
    c.equal_zero([(less, 1), (ONE, -1)])
    if nonzero:
        c.nonzero([(w, 1) for w in bits])


def bind_scalars(c, parent, offset, child):
    canonical(c, parent, True)
    canonical(c, offset, False)
    canonical(c, child, True)
    width = 1 << 128
    quotient = (as_int(c, parent) + as_int(c, offset)) // N
    q = c.bits(quotient, 1)[0]
    low = (as_int(c, parent[:128]) + as_int(c, offset[:128]) - as_int(c, child[:128])
           - c.value(q) * (N % width))
    carry = low // width
    pos, neg = c.bits(int(carry == 1), 1)[0], c.bits(int(carry == -1), 1)[0]
    c.rows.append((((pos, 1),), ((neg, 1),), EMPTY))
    for start in (0, 128):
        sl = slice(start, start + 128)
        terms = packed(parent[sl]) + packed(offset[sl]) + packed(child[sl], -1)
        scale = -width if start == 0 else 1
        c.equal_zero(terms + [(q, -((N >> start) % width)), (pos, scale), (neg, -scale)])
    return q


def affine_add(a, b):
    if a is None or b is None:
        return b if a is None else a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    slope = (3*x*x * pow(2*y, -1, P) if a == b else (v-y) * pow(u-x, -1, P)) % P
    rx = (slope*slope - x - u) % P
    return rx, (slope*(x-rx) - y) % P


def complete_add(c, left, right):
    # Complete homogeneous addition for a=0, 3b=21, with infinity (0:1:0).
    x, y, z = left
    u, v, w = right
    add = lambda a, b: c.linear((a, 1), (b, 1))
    sub = lambda a, b: c.linear((a, 1), (b, -1))
    xx, yy, zz = c.mul(x, u), c.mul(y, v), c.mul(z, w)
    xy = c.linear((c.mul(add(x, y), add(u, v)), 1), (xx, -1), (yy, -1))
    xz = c.linear((c.mul(add(x, z), add(u, w)), 1), (xx, -1), (zz, -1))
    yz = c.linear((c.mul(add(y, z), add(v, w)), 1), (yy, -1), (zz, -1))
    bz, bx, tx = c.linear((zz, 21)), c.linear((xz, 21)), c.linear((xx, 3))
    minus, plus = sub(yy, bz), add(yy, bz)
    return (sub(c.mul(xy, minus), c.mul(yz, bx)),
            add(c.mul(minus, plus), c.mul(tx, bx)),
            add(c.mul(yz, plus), c.mul(xy, tx)))


def bind_point(c, bits, public_x, public_y):
    total = (ZERO, ONE, ZERO)
    base = G
    for start in range(0, len(bits), 3):
        digit = bits[start:start+3]
        points = [None]
        for _ in range((1 << len(digit)) - 1):
            points.append(affine_add(points[-1], base))
        table = [(const(p[0]), const(p[1]), ONE) if p else (ZERO, ONE, ZERO) for p in points]
        for bit in digit:
            table = [tuple(c.select(bit, a, b) for a, b in zip(lo, hi))
                     for lo, hi in zip(table[::2], table[1::2])]
        total = complete_add(c, total, table[0])
        for _ in digit:
            base = affine_add(base, base)
    x, y, z = total
    c.nonzero([(z, 1)])
    for coord, public in ((x, public_x), (y, public_y)):
        c.rows.append((((z, 1),), ((public, 1),), ((coord, 1),)))


def openssl_point(scalar):
    der = bytes.fromhex('302e0201010420') + scalar.to_bytes(32, 'big') + bytes.fromhex('a00706052b8104000a')
    out = subprocess.run(['openssl', 'ec', '-inform', 'DER', '-pubout', '-outform', 'DER', '-conv_form', 'uncompressed'],
                         input=der, capture_output=True, check=True).stdout
    prefix = bytes.fromhex('3056301006072a8648ce3d020106052b8104000a03420004')
    if len(out) != len(prefix) + 64 or not out.startswith(prefix):
        raise ValueError('unexpected OpenSSL secp256k1 public key format')
    return int.from_bytes(out[-64:-32], 'big'), int.from_bytes(out[-32:], 'big')


def fixtures():
    master = hmac.digest(b'Bitcoin seed', bytes(range(16)), 'sha512')
    parent, key = master[:32], master[32:]
    result = {}
    for i in range(4096):
        index = (1 << 31) + i
        digest = hmac.digest(key, b'\x00' + parent + index.to_bytes(4, 'big'), 'sha512')
        il = int.from_bytes(digest[:32], 'big')
        q, child = divmod(int.from_bytes(parent, 'big') + il, N)
        if il < N and child and q not in result:
            result[q] = (parent, key, index, digest, child, openssl_point(child))
        if len(result) == 2:
            return result
    raise ValueError('fixture coverage')


def run(fixture, expected_q, fused):
    parent, key, index, digest, child, point = fixture
    if not 2**31 <= index < 2**32:
        raise ValueError('index must select hardened derivation')
    c = Circuit()
    secret = lambda data: [c.bits(b, 8) for b in data]
    pbytes, kbytes = secret(parent), secret(key)
    output = hmac_child(c, kbytes, pbytes, index, fused)
    if bytes(as_int(c, octet) for octet in output) != digest:
        raise ValueError('full HMAC differs from hashlib')
    chain = be_bits(output[32:])
    public_chain = []
    for j, part in enumerate((digest[48:], digest[32:48])):
        w = c.wire(int.from_bytes(part, 'big'))
        public_chain.append(w)
        c.equal_zero(packed(chain[128*j:128*j+128]) + [(w, -1)])
    hash_rows = len(c.rows)
    child_bits = c.bits(child, 256)
    q = bind_scalars(c, be_bits(pbytes), be_bits(output[:32]), child_bits)
    if c.value(q) != expected_q:
        raise ValueError('reduction fixture')
    scalar_end = len(c.rows)
    px, py = (c.wire(v) for v in point)
    bind_point(c, child_bits, px, py)
    start = time.process_time_ns()
    if not c.valid():
        raise ValueError('valid assignment rejected')
    verify_ns = time.process_time_ns() - start
    changes = {'parent_bit': pbytes[0][0], 'parent_chain_bit': kbytes[0][0],
               'offset_bit': output[0][0], 'child_bit': child_bits[0], 'reduction_bit': q,
               'public_point_x': px, 'public_point_y': py,
               'public_chain_low': public_chain[0], 'public_chain_high': public_chain[1]}
    for label, wire in changes.items():
        original = c.values[wire]
        c.values[wire] = original ^ 1
        if c.valid():
            raise ValueError('unchecked assignment change: ' + label)
        c.values[wire] = original
    return {'index': index, 'reduced_mod_n': bool(expected_q), 'hash_and_chain_rows': hash_rows,
            'scalar_rows': scalar_end - hash_rows, 'point_rows': len(c.rows) - scalar_end,
            'rows': len(c.rows), 'variables': len(c.values), 'assignment_check_cpu_ns': verify_ns,
            'stored_coefficient_terms': sum(len(side) for row in c.rows for side in row),
            'assignment_changes_rejected': sorted(changes)}


def check_scalar_edges():
    cases = [(1, 0, 1, True), (N-1, 2, 1, True), (N-1, 1, 0, False),
             (0, 1, 1, False), (N, 1, 1, False), (1, N, 1, False),
             (1, 1, N+2, False), (1, 1, 3, False)]
    for p, d, k, expected in cases:
        c = Circuit()
        bind_scalars(c, c.bits(p, 256), c.bits(d, 256), c.bits(k, 256))
        if c.valid() != expected:
            raise ValueError('scalar boundary case')
    return len(cases)


def main():
    if hasattr(os, 'sched_getaffinity'):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    edges = check_scalar_edges()
    results = []
    for q, fixture in sorted(fixtures().items()):
        pair = {}
        for name in (('staged', 'fused') if q == 0 else ('fused', 'staged')):
            pair[name] = run(fixture, q, name == 'fused')
            gc.collect()
        pair['rows_saved'] = pair['staged']['rows'] - pair['fused']['rows']
        if pair['rows_saved'] <= 0 or pair['staged']['point_rows'] != pair['fused']['point_rows']:
            raise ValueError('paired circuit comparison failed')
        results.append(pair)
    print(json.dumps({'status': 'PASS', 'scalar_boundary_cases': edges, 'pairs': results,
                      'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                      'openssl': subprocess.check_output(['openssl', 'version'], text=True).strip(),
                      'scope': 'One hardened child per fixture. Public inputs are verifier-selected index, child point and chain code. CPU is a Python check of a full private assignment. The public outputs require linkage to an independently identified spent output. Transaction authorization, TapTweak, proof bytes, proof-system security and consensus CPU remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
