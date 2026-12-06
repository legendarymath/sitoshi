"""Compare fixed-base R1CS gadgets for the private account scalar in SR-1H.

The field is secp256k1's base field. Inputs are 256 private little-endian
scalar bits. Public affine coordinates are fixture endpoints. In a private
recovery circuit the output wires can instead feed the next derivation step.
This script emits counts for real constraints and checks witness assignments.
It creates no proof and never accepts wallet data.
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
ZERO = {}
ONE = {0: 1}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def linear(*terms):
    result = {}
    for scale, expression in terms:
        for wire, coefficient in expression.items():
            result[wire] = (result.get(wire, 0) + scale * coefficient) % P
    return {wire: value for wire, value in result.items() if value}


def add(a, b):
    return linear((1, a), (1, b))


def sub(a, b):
    return linear((1, a), (-1, b))


def evaluate(expression, witness):
    return sum(coefficient * witness[wire] for wire, coefficient in expression.items()) % P


class Circuit:
    def __init__(self):
        self.witness = [1]
        self.rows = []

    def variable(self, value):
        wire = len(self.witness)
        self.witness.append(value % P)
        return {wire: 1}

    def value(self, expression):
        return evaluate(expression, self.witness)

    def product(self, left, right):
        out = self.variable(self.value(left) * self.value(right))
        self.rows.append((left, right, out))
        return out

    def copy(self, expression):
        out = self.variable(self.value(expression))
        self.rows.append((expression, ONE, out))
        return out


def satisfied(rows, witness):
    if witness[0] != 1:
        return False
    return all((evaluate(a, witness) * evaluate(b, witness) - evaluate(c, witness)) % P == 0
               for a, b, c in rows)


def affine_add(left, right):
    if left is None:
        return right
    if right is None:
        return left
    x, y = left
    u, v = right
    if x == u:
        if (y + v) % P == 0:
            return None
        slope = 3 * x * x * pow(2 * y, -1, P) % P
    else:
        slope = (v - y) * pow((u - x) % P, -1, P) % P
    out = (slope * slope - x - u) % P
    return out, (slope * (x - out) - y) % P


def multilinear_coefficients(values, width):
    coefficients = list(values)
    for bit in range(width):
        step = 1 << bit
        for mask in range(len(values)):
            if mask & step:
                coefficients[mask] = (coefficients[mask] - coefficients[mask ^ step]) % P
    return coefficients


@lru_cache(maxsize=None)
def tables(width):
    base = G
    result = []
    for start in range(0, 256, width):
        size = min(width, 256 - start)
        points = [None]
        for _ in range(1, 1 << size):
            points.append(affine_add(points[-1], base))
        columns = [[point[axis] if point is not None else 0 for point in points] for axis in (0, 1)]
        columns.append([int(point is not None) for point in points])
        result.append(tuple(multilinear_coefficients(col, size) for col in columns))
        for _ in range(size):
            base = affine_add(base, base)
    return result


def lookup(circuit, bits, columns):
    # All three coordinates share the same multilinear monomials.
    monomials = [ONE]
    for mask in range(1, 1 << len(bits)):
        low = mask & -mask
        bit = bits[low.bit_length() - 1]
        rest = mask ^ low
        monomials.append(circuit.product(bit, monomials[rest]) if rest else bit)
    return tuple(linear(*zip(column, monomials)) for column in columns)


def combine(circuit, lower, higher):
    # Each live lower scalar is strictly smaller than the next place value.
    # A live higher scalar is at least that place value. Their sum is at
    # most the full scalar, which the circuit constrains to be below N.
    # Hence two live points can neither coincide nor be additive inverses.
    # The inverse constraint also explicitly checks the active denominator.
    x, y, live = lower
    u, v, used = higher
    active = circuit.product(live, used)
    dx = sub(u, x)
    denominator = circuit.value(dx)
    inverse = circuit.variable(pow(denominator, -1, P) if denominator and circuit.value(active) else 0)
    circuit.rows.append((dx, inverse, active))
    slope = circuit.product(sub(v, y), inverse)
    sx, sy = add(x, u), add(y, v)
    candidate_x = sub(circuit.product(slope, slope), sx)
    candidate_y = sub(circuit.product(slope, sub(x, candidate_x)), y)
    # An unused table entry is (0,0,0). If either point is absent,
    # coordinate-wise sums select the other point, including when both are absent.
    out_x = circuit.copy(add(sx, circuit.product(active, sub(candidate_x, sx))))
    out_y = circuit.copy(add(sy, circuit.product(active, sub(candidate_y, sy))))
    out_live = circuit.copy(sub(add(live, used), active))
    return out_x, out_y, out_live


def build(scalar, endpoint, width):
    require(0 <= scalar < 2**256, 'fixture scalar must fit 256 bits')
    circuit = Circuit()
    public_x, public_y = [circuit.variable(coord) for coord in endpoint]
    bits = [circuit.variable((scalar >> i) & 1) for i in range(256)]
    less = ZERO
    for i, bit in enumerate(bits):
        circuit.rows.append((bit, sub(bit, ONE), ZERO))
        # Compare prefixes from the least significant end. A more significant
        # differing bit overrides the previous comparison. No field wraparound.
        if (N >> i) & 1:
            less = add(sub(ONE, bit), circuit.product(bit, less))
        else:
            less = circuit.product(sub(ONE, bit), less)
    circuit.rows.append((less, ONE, ONE))
    total = None
    for j, columns in enumerate(tables(width)):
        digit = lookup(circuit, bits[j * width:(j + 1) * width], columns)
        total = digit if total is None else combine(circuit, total, digit)
    x, y, live = total
    circuit.rows.extend([(live, ONE, ONE), (x, ONE, public_x), (y, ONE, public_y)])
    return circuit


def openssl_point(scalar):
    # SEC1 ECPrivateKey with secp256k1 named parameters and no cached public key.
    der = bytes.fromhex('302e0201010420') + scalar.to_bytes(32, 'big') + bytes.fromhex('a00706052b8104000a')
    cmd = ['openssl', 'ec', '-inform', 'DER', '-pubout', '-outform', 'DER', '-conv_form', 'uncompressed']
    spki = subprocess.run(cmd, input=der, capture_output=True, check=True, timeout=10).stdout
    prefix = bytes.fromhex('3056301006072a8648ce3d020106052b8104000a03420004')
    require(len(spki) == len(prefix) + 64 and spki.startswith(prefix), 'unexpected OpenSSL SPKI')
    return int.from_bytes(spki[-64:-32], 'big'), int.from_bytes(spki[-32:], 'big')


def account_fixture(number):
    seed = hashlib.sha512(f'Sitoshi disposable SR1H fixture {number}'.encode()).digest()
    digest = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    key = int.from_bytes(digest[:32], 'big')
    chain = digest[32:]
    require(0 < key < N, 'invalid fixture master')
    for index in (84, 0, 0):
        message = b'\x00' + key.to_bytes(32, 'big') + (index + 2**31).to_bytes(4, 'big')
        digest = hmac.digest(chain, message, 'sha512')
        offset = int.from_bytes(digest[:32], 'big')
        key = (key + offset) % N
        chain = digest[32:]
        require(offset < N and key != 0, 'invalid fixture child')
    return key


def main():
    scalars = [1, 2, 15, 16, 17, 1 << 128, 1 << 255, N - 2, N - 1]
    scalars.extend(account_fixture(i) for i in range(4))
    endpoints = [openssl_point(k) for k in scalars]
    require(endpoints[0] == G and endpoints[8] == (G[0], -G[1] % P), 'OpenSSL boundary vector')
    results = {}
    for width in (1, 2, 3, 4):
        template = build(scalars[0], endpoints[0], width)
        rows = template.rows
        for scalar, endpoint in zip(scalars, endpoints):
            circuit = build(scalar, endpoint, width)
            require(circuit.rows == rows, 'constraint shape depends on the witness')
            require(satisfied(rows, circuit.witness), 'valid OpenSSL point rejected')
            for wire, value in ((1, (endpoint[0] + 1) % P), (2, -endpoint[1] % P), (3, 2)):
                mutated = circuit.witness.copy()
                mutated[wire] = value
                require(not satisfied(rows, mutated), 'endpoint or nonbinary digit mutation accepted')
        for scalar in (0, N, N + 1, 2**256 - 1):
            # Supply the matching reduced point whenever one exists, so the
            # endpoint comparison alone cannot reject a noncanonical alias.
            reduced = scalar % N
            endpoint = openssl_point(reduced) if reduced else (0, 0)
            invalid = build(scalar, endpoint, width)
            require(invalid.rows == rows and not satisfied(rows, invalid.witness), 'range gate')
        results[width] = {'r1cs_rows': len(rows), 'variables_excluding_constant': len(template.witness) - 1,
                          'valid_points': len(scalars), 'mutated_assignments_rejected': 3 * len(scalars),
                          'out_of_range_rejected': 4}
    best = min(results, key=lambda width: results[width]['r1cs_rows'])
    saved = results[1]['r1cs_rows'] - results[best]['r1cs_rows']
    require(saved > 0, 'no measured reduction from windowing')
    print(json.dumps({'status': 'PASS', 'field': 'secp256k1 base field', 'profiles': results,
                      'smallest_tested_width_in_bits_by_row_count': best, 'rows_saved_over_binary': saved,
                      'openssl': subprocess.check_output(['openssl', 'version'], text=True).strip(),
                      'scope': 'Fixed-base scalar-to-point constraints only. Counts include Booleanity, strict range and both endpoint coordinates. Public constant-table storage is excluded from row counts. Integration with private HMAC outputs, ordinary child derivation, TapTweak, payment binding and a PQ proof backend remains open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
