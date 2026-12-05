"""Count and check R1CS rows for an x-only, private secp256k1 scalar multiplication.

Run with Python 3 and the OpenSSL CLI. All wallet material is a public test fixture.
The constraint field is the secp256k1 base field. No proving system is assumed.
"""
import hashlib
import hmac
import json
import subprocess
from functools import lru_cache

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
WIDTHS = (1, 2, 3, 4, 5, 6, 8)
ONE = ((0, 1),)
ZERO = ()


def w(index):
    return ((index, 1),)


class Circuit:
    def __init__(self, public_x):
        self.values = [1, public_x]
        self.rows = []
        self.nonlinear = 0

    def alloc(self, value):
        self.values.append(value % P)
        return len(self.values) - 1

    def value(self, expr):
        return sum(self.values[i] * c for i, c in expr) % P

    def row(self, left, right, result):
        self.rows.append((left, right, result))
        if any(i for i, _ in left) and any(i for i, _ in right):
            self.nonlinear += 1

    def linear(self, expr):
        out = self.alloc(self.value(expr))
        self.row(expr, ONE, w(out))
        return out

    def mul(self, left, right):
        out = self.alloc(self.value(left) * self.value(right))
        self.row(left, right, w(out))
        return out

    def check(self):
        return all((self.value(a) * self.value(b) - self.value(c)) % P == 0
                   for a, b, c in self.rows)


def public_add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    slope = (3 * x * x * pow(2 * y, -1, P) if a == b
             else (v - y) * pow(u - x, -1, P)) % P
    z = (slope * slope - x - u) % P
    return z, (slope * (x - z) - y) % P


@lru_cache(maxsize=None)
def tables(width):
    result = []
    base = G
    for start in range(0, 256, width):
        size = min(width, 256 - start)
        points = [None]
        for _ in range(1, 1 << size):
            points.append(public_add(points[-1], base))
        result.append(tuple(points))
        for _ in range(size):
            base = public_add(base, base)
    return tuple(result)


def select_point(c, bits, points):
    # Indicator j is one exactly when the private window equals j.
    indicators = [0]  # wire zero is the constant one
    for bit in bits:
        upper = [c.mul(w(old), w(bit)) for old in indicators]
        lower = [c.linear(((old, 1), (hi, -1))) for old, hi in zip(indicators, upper)]
        indicators = lower + upper
    x, y = (c.linear(tuple((i, pt[axis]) for i, pt in zip(indicators, points) if pt is not None))
            for axis in (0, 1))
    return x, y, indicators[0]


def add_disjoint(c, left, right):
    # Each finite point represents a nonzero integer with disjoint digit support.
    # For canonical k, distinct positive parts are unequal and their sum is < N.
    # Thus they are neither equal nor inverses. The inverse row enforces dx != 0
    # whenever both parts are finite. Identity is encoded as (0, 0, 1).
    x, y, empty_a = left
    u, v, empty_b = right
    both = c.mul(((0, 1), (empty_a, -1)), ((0, 1), (empty_b, -1)))
    empty = c.mul(w(empty_a), w(empty_b))
    dx = ((u, 1), (x, -1))
    delta = c.value(dx)
    inv = c.alloc(pow(delta, -1, P) if delta and c.values[both] else 0)
    c.row(dx, w(inv), w(both))
    slope = c.mul(((v, 1), (y, -1)), w(inv))
    square = c.mul(w(slope), w(slope))
    rx = c.linear(((square, 1), (x, -1), (u, -1)))
    vertical = c.mul(w(slope), ((x, 1), (rx, -1)))
    ry = c.linear(((vertical, 1), (y, -1)))
    out = []
    for a, b, regular in ((x, u, rx), (y, v, ry)):
        correction = c.mul(w(both), ((regular, 1), (a, -1), (b, -1)))
        out.append(c.linear(((a, 1), (b, 1), (correction, 1))))
    return out[0], out[1], empty


def build(k, public_x, width):
    if not (0 <= k < 2**256 and 0 <= public_x < P):
        raise ValueError('noncanonical fixture encoding')
    c = Circuit(public_x)
    bits = []
    less = c.linear(ZERO)
    for j in range(256):
        bit = c.alloc((k >> j) & 1)
        bits.append(bit)
        c.row(w(bit), ((bit, 1), (0, -1)), ZERO)
        # At each step the new bit is more significant than the old prefix.
        if (N >> j) & 1:
            product = c.mul(w(bit), ((0, 1), (less, -1)))
            less = c.linear(((0, 1), (product, -1)))
        else:
            less = c.mul(((0, 1), (bit, -1)), w(less))
    c.row(w(less), ONE, ONE)
    acc = None
    for j, table in enumerate(tables(width)):
        term = select_point(c, bits[j * width:(j + 1) * width], table)
        acc = term if acc is None else add_disjoint(c, acc, term)
    x, _, empty = acc
    c.row(w(empty), ONE, ZERO)
    c.row(w(x), ONE, w(1))
    return c, bits


@lru_cache(maxsize=None)
def openssl_point(k):
    # SEC1 ECPrivateKey with explicit secp256k1 curve OID, no cached public point.
    der = bytes.fromhex('302e0201010420') + k.to_bytes(32, 'big') + bytes.fromhex('a00706052b8104000a')
    spki = subprocess.run(['openssl', 'ec', '-inform', 'DER', '-pubout', '-outform', 'DER',
                           '-conv_form', 'uncompressed'], input=der, capture_output=True, check=True).stdout
    prefix = bytes.fromhex('3056301006072a8648ce3d020106052b8104000a03420004')
    if len(spki) != len(prefix) + 64 or not spki.startswith(prefix):
        raise ValueError('unexpected OpenSSL SubjectPublicKeyInfo')
    return int.from_bytes(spki[-64:-32], 'big'), int.from_bytes(spki[-32:], 'big')


def wallet_fixture():
    seed = hashlib.sha512(b'Sitoshi/public fixture/private scalar window circuit/v1').digest()
    digest = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    k = int.from_bytes(digest[:32], 'big')
    assert 0 < k < N
    for index in (2**31 + 86, 2**31, 2**31, 0, 0):
        if index >= 2**31:
            prefix = bytes(1) + k.to_bytes(32, 'big')
        else:
            x, y = openssl_point(k)
            prefix = bytes([2 + (y & 1)]) + x.to_bytes(32, 'big')
        digest = hmac.digest(digest[32:], prefix + index.to_bytes(4, 'big'), 'sha512')
        tweak = int.from_bytes(digest[:32], 'big')
        assert tweak < N
        k = (k + tweak) % N
        assert k
    x, y = openssl_point(k)
    tag = hashlib.sha256(b'TapTweak').digest()
    tweak = int.from_bytes(hashlib.sha256(tag + tag + x.to_bytes(32, 'big')).digest(), 'big')
    assert tweak < N
    output_scalar = ((N - k if y & 1 else k) + tweak) % N
    assert output_scalar
    return output_scalar


def main():
    if not __debug__:
        raise RuntimeError('run without -O to enable all checks')
    assert openssl_point(1) == G
    k = wallet_fixture()
    output_x = openssl_point(k)[0]
    profiles = []
    for width in WIDTHS:
        circuit, bits = build(k, output_x, width)
        assert circuit.check()
        profiles.append({'window_bits': width, 'nonlinear_rows': circuit.nonlinear,
                         'total_rows': len(circuit.rows), 'witness_wires': len(circuit.values) - 2,
                         'table_entries_including_identity': sum(map(len, tables(width)))})
        # Keep the witness and all rows fixed while changing the public key or a bit.
        circuit.values[1] = (output_x + 1) % P
        assert not circuit.check()
        circuit.values[1] = output_x
        circuit.values[bits[17]] ^= 1
        assert not circuit.check()
        for other in (1, 2**255, N - 1, N - k):
            trial, _ = build(other, openssl_point(other)[0], width)
            assert trial.rows == circuit.rows and trial.check()
        assert openssl_point(N - k)[0] == output_x
        for bad in (0, N, N + 1, 2**256 - 1):
            reduced = bad % N
            target = openssl_point(reduced)[0] if reduced else G[0]
            trial, _ = build(bad, target, width)
            assert trial.rows == circuit.rows and not trial.check()
    best = min(profiles, key=lambda p: (p['nonlinear_rows'], p['total_rows']))
    print(json.dumps({'status': 'PASS', 'source_sha256': hashlib.sha256(__import__('pathlib').Path(__file__).read_bytes()).hexdigest(),
                      'openssl': subprocess.check_output(['openssl', 'version'], text=True).strip(),
                      'public_output_script_hex': '5120' + output_x.to_bytes(32, 'big').hex(),
                      'profiles': profiles, 'fewest_nonlinear_rows': best,
                      'nonlinear_rows_saved_vs_width_one': profiles[0]['nonlinear_rows'] - best['nonlinear_rows'],
                      'scope': 'Native base-field constraint counts. Private inputs are the 256 scalar bits. The sole public input is the existing output x-coordinate. Knowledge of this scalar alone gives no post-quantum ownership guarantee. A recovery verifier must constrain the same bits to the private seed derivation and tweak, bind the spend, and use a reviewed post-quantum proof system. Proof size, zero knowledge, prover memory and verifier latency are unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
