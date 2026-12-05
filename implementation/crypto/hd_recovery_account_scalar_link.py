"""Measure the private scalar-to-account-point component of a BIP86 recovery relation.

The field is secp256k1's coordinate prime. Scalar inputs are 256 separate bits,
not one field element. The public interface exposes the full account point. A
future seed circuit must constrain the same scalar bits and the same chain code.
The checker receives the witness. This program produces no zero-knowledge proof.
"""

import hashlib
import hmac
import json
import time
from collections import Counter


P = 2**256 - 2**32 - 977
N = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)
G = (int('79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798', 16),
     int('483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8', 16))
INTERNAL = 'cc8a4bc64d897bddc5fbc2f670f7a8ba0b386779106cf1223c6fc5d7cd6fc115'
OUTPUT = 'a60869f0dbcf1dc659c9cecbaf8050135ea9e8cdc487053f1dc6880949dc684c'
CMD = 'python3 implementation/crypto/hd_recovery_account_scalar_link.py'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    slope = (3 * x * x * pow(2 * y, -1, P) if a == b else (v - y) * pow(u - x, -1, P)) % P
    out_x = (slope * slope - x - u) % P
    return out_x, (slope * (x - out_x) - y) % P


def native_mul(k):
    point = None
    for bit in bin(k)[2:]:
        point = add(point, point)
        if bit == '1':
            point = add(point, G)
    return point


def compressed(point):
    return bytes([2 + (point[1] & 1)]) + point[0].to_bytes(32, 'big')


def h512(key, data):
    return hmac.digest(key, data, 'sha512')


def account_fixture():
    # Published BIP86 vector, empty BIP39 passphrase, account m/86'/0'/0'.
    mnemonic = ('abandon ' * 11 + 'about').encode('ascii')
    seed = hashlib.pbkdf2_hmac('sha512', mnemonic, b'mnemonic', 2048)
    digest = h512(b'Bitcoin seed', seed)
    scalar = int.from_bytes(digest[:32], 'big')
    chain = digest[32:]
    require(0 < scalar < N, 'invalid master key')
    for child in (86, 0, 0):
        data = b'\x00' + scalar.to_bytes(32, 'big') + (child + 2**31).to_bytes(4, 'big')
        digest = h512(chain, data)
        tweak = int.from_bytes(digest[:32], 'big')
        require(tweak < N, 'invalid fixed hardened index')
        scalar = (scalar + tweak) % N
        require(scalar != 0, 'zero child')
        chain = digest[32:]
    return scalar, chain


def public_receiving_output(point, chain):
    for child in (0, 0):
        digest = h512(chain, compressed(point) + child.to_bytes(4, 'big'))
        tweak = int.from_bytes(digest[:32], 'big')
        require(tweak < N, 'invalid fixed public index')
        point = add(point, native_mul(tweak))
        require(point is not None, 'infinite child')
        chain = digest[32:]
    internal = point[0].to_bytes(32, 'big')
    even = (point[0], P - point[1]) if point[1] & 1 else point
    tag = hashlib.sha256(b'TapTweak').digest()
    tweak = int.from_bytes(hashlib.sha256(tag + tag + internal).digest(), 'big')
    require(tweak < N, 'invalid TapTweak')
    output = add(even, native_mul(tweak))
    require(output is not None, 'infinite output')
    return internal.hex(), (b'\x51\x20' + output[0].to_bytes(32, 'big')).hex()


class Circuit:
    def __init__(self):
        self.values = [1]
        self.rows = []

    def wire(self, value):
        self.values.append(value % P)
        return len(self.values) - 1

    def linear(self, *terms):
        result = self.wire(sum(coef * self.values[wire] for coef, wire in terms))
        self.rows.append(('linear', result, terms))
        return result

    def mul(self, a, b):
        result = self.wire(self.values[a] * self.values[b])
        self.rows.append(('mul', result, (a, b)))
        return result

    def equal(self, a, b):
        self.rows.append(('equal', a, b))


def fixed_bases():
    bases = [G]
    for _ in range(255):
        bases.append(add(bases[-1], bases[-1]))
    return bases


def build(scalar, bases):
    require(0 <= scalar < 2**256, 'input width')
    c = Circuit()
    one = 0  # Wire index zero carries the constant one.
    zero = c.linear()
    x = y = live = less = zero
    bits = []
    for index, (bx, by) in enumerate(bases):
        bit = c.wire((scalar >> index) & 1)
        bits.append(bit)
        c.equal(c.mul(bit, bit), bit)
        # Comparing low bits first lets each new, more significant bit override the result.
        both = c.mul(bit, less)
        if (N >> index) & 1:
            less = c.linear((1, one), (-1, bit), (1, both))
        else:
            less = c.linear((1, less), (-1, both))
        normal = c.mul(bit, live)
        first = c.linear((1, bit), (-1, normal))
        dx = c.linear((bx, one), (-1, x))
        dy = c.linear((by, one), (-1, y))
        # For an active addition, 0 < prior scalar < 2**index and
        # prior scalar + 2**index <= scalar < N. The two points can
        # neither coincide nor cancel. The inverse equation enforces this.
        delta = c.values[dx]
        inverse = c.wire(pow(delta, -1, P) if c.values[normal] and delta else 0)
        c.equal(c.mul(dx, inverse), normal)
        slope = c.mul(dy, inverse)
        square = c.mul(slope, slope)
        gx = c.linear((1, square), (-1, x), (-bx, one))
        x_gap = c.linear((1, x), (-1, gx))
        gy = c.linear((1, c.mul(slope, x_gap)), (-1, y))
        move_x = c.mul(normal, c.linear((1, gx), (-1, x)))
        move_y = c.mul(normal, c.linear((1, gy), (-1, y)))
        x = c.linear((1, x), (bx, first), (1, move_x))
        y = c.linear((1, y), (by, first), (1, move_y))
        live = c.linear((1, live), (1, first))
    c.equal(less, one)
    c.equal(live, one)
    return c, bits, (x, y)


def check(rows, values, ports, public_point):
    if values[0] != 1 or any(v < 0 or v >= P for v in values):
        return False
    if tuple(values[i] for i in ports) != public_point:
        return False
    for kind, dest, args in rows:
        if kind == 'linear':
            rhs = sum(coef * values[wire] for coef, wire in args) % P
        elif kind == 'mul':
            a, b = args
            rhs = values[a] * values[b] % P
        elif kind == 'equal':
            rhs = values[args]
        else:
            raise ValueError('unknown gate')
        if values[dest] != rhs:
            return False
    return True


def main():
    scalar, chain = account_fixture()
    account = native_mul(scalar)
    bases = fixed_bases()
    start = time.perf_counter_ns()
    circuit, bits, ports = build(scalar, bases)
    build_ns = time.perf_counter_ns() - start
    start = time.perf_counter_ns()
    require(check(circuit.rows, circuit.values, ports, account), 'account point constraint failure')
    check_ns = time.perf_counter_ns() - start
    public_account = tuple(circuit.values[i] for i in ports)
    internal, script = public_receiving_output(public_account, chain)
    require(internal == INTERNAL and script == '5120' + OUTPUT, 'published BIP86 vector mismatch')
    wrong_chain = bytes([chain[0] ^ 1]) + chain[1:]
    require(public_receiving_output(public_account, wrong_chain)[1] != script, 'chain code control')
    require(not check(circuit.rows, circuit.values, ports, (account[0], P - account[1])), 'parity control')
    bad_bit = circuit.values.copy()
    bad_bit[bits[0]] = 2
    require(not check(circuit.rows, bad_bit, ports, account), 'nonbinary input')
    damaged = circuit.values.copy()
    damaged[next(dest for kind, dest, args in circuit.rows if kind == 'mul' and damaged[dest] != 0)] ^= 1
    require(not check(circuit.rows, damaged, ports, account), 'changed multiplication wire')
    edge_results = {}
    for label, k, point, expected in (
        ('one', 1, G, True), ('two', 2, bases[1], True),
        ('highest_single_bit', 2**255, bases[-1], True),
        ('n_minus_one', N - 1, (G[0], P - G[1]), True),
        ('zero', 0, G, False), ('n', N, G, False), ('n_plus_one', N + 1, G, False)):
        other, other_bits, other_ports = build(k, bases)
        require((other.rows, other_bits, other_ports) == (circuit.rows, bits, ports), 'witness-dependent topology')
        accepted = check(circuit.rows, other.values, ports, point)
        require(accepted == expected, label)
        edge_results[label] = accepted
    require(native_mul(N + 1) == G, 'group-equivalent scalar control')
    shape = json.dumps(circuit.rows, separators=(',', ':')).encode('ascii')
    print(json.dumps({'result': 'PASS', 'schema': 'sitoshi/hd-recovery-account-scalar-link/1',
                      'verify_cmd': CMD, 'curve': 'secp256k1', 'account_path': "m/86'/0'/0'",
                      'public_suffix': '0/0 with empty Taproot script tree',
                      'published_internal_key': internal, 'scriptPubKey': script,
                      'wires_including_constant': len(circuit.values),
                      'rows_by_kind': dict(Counter(row[0] for row in circuit.rows)),
                      'row_table_sha256': hashlib.sha256(shape).hexdigest(),
                      'python_build_and_witness_ns_one_pass': build_ns,
                      'python_full_witness_check_ns_one_pass': check_ns,
                      'edge_acceptances': edge_results, 'wrong_account_parity_rejected': True,
                      'wrong_chain_code_changes_script': True, 'changed_private_wire_rejected': True,
                      'nonbinary_scalar_bit_rejected': True,
                      'scope': 'Native coordinate-field circuit and published wallet test vector. Times exclude setup and public derivation. No funded outpoint, serialized proof or quantum security level is established. Composition requires the hardened derivation to constrain these exact scalar bits and this chain code. Public account point and chain code together disclose the non-hardened subtree.'}, sort_keys=True))


if __name__ == '__main__':
    main()
