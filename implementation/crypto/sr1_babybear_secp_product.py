"""Compare two exact R1CS encodings of secp256k1 field multiplication in BabyBear.

For radix B and L limbs let X,Y,Z,K,P be digit polynomials, with P(B) the
secp256k1 base prime. With integer carries c_0=c_(2L-1)=0, the identity is
  X(T)Y(T) = P(T)K(T) + Z(T) + (B-T) sum_i c_(i+1) T^i.
Its degree is at most 2L-2. Checking it at 2L-1 distinct public BabyBear
points therefore checks all coefficients. The integer bound checked below
lifts each zero coefficient residual out of BabyBear without an alias.
Canonical X,Y,Z and an unsigned 256-bit K then give ordinary modular
multiplication. Both circuits allocate and constrain the same range witnesses.
"""
import hashlib
import json
import os
import platform
import statistics
import struct
import time
from collections import Counter
from pathlib import Path

F = 2013265921
P = (1 << 256) - (1 << 32) - 977
ONE = {0: 1}
ZERO = {}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def wire(index):
    return {index: 1}


def combine(*weighted):
    result = {}
    for factor, form in weighted:
        for index, coefficient in form.items():
            result[index] = (result.get(index, 0) + factor * coefficient) % F
    return {index: value for index, value in sorted(result.items()) if value}


def digits(value, width, count):
    mask = (1 << width) - 1
    return [(value >> (width * i)) & mask for i in range(count)]


class Circuit:
    def __init__(self):
        self.values = [1]
        self.rows = []
        self.counts = Counter()

    def alloc(self, value):
        index = len(self.values)
        self.values.append(value % F)
        return wire(index)

    def row(self, label, left, right, output):
        self.rows.append(tuple(tuple(form.items()) for form in (left, right, output)))
        self.counts[(label, 'linear' if right == ONE else 'multiplication')] += 1

    def packed(self, value, width, label, bias=0):
        code = value + bias
        require(0 <= code < 1 << width, 'witness exceeds allocated range')
        result = self.alloc(value)
        bits = []
        for j in range(width):
            bit = self.alloc((code >> j) & 1)
            self.row(label, bit, bit, bit)
            bits.append(bit)
        terms = [(1 << j, bit) for j, bit in enumerate(bits)]
        self.row(label, combine(*terms, (-bias, ONE)), ONE, result)
        return result, bits

    def word(self, value, width, canonical):
        count = (256 + width - 1) // width
        limbs, bits = [], []
        for i, digit in enumerate(digits(value, width, count)):
            limb, chunk = self.packed(digit, min(width, 256 - i * width), 'word_bits')
            limbs.append(limb)
            bits.extend(chunk)
        if canonical:
            # Process low bits first. At the next unequal bit the higher bit wins.
            less = ZERO
            less_value = 0
            for j, bit in enumerate(bits):
                a = (value >> j) & 1
                b = (P >> j) & 1
                next_value = int(a < b or (a == b and less_value))
                nxt = self.alloc(next_value)
                if b:
                    self.row('canonical', bit, less, combine((1, nxt), (-1, ONE), (1, bit)))
                else:
                    self.row('canonical', combine((1, ONE), (-1, bit)), less, nxt)
                less, less_value = nxt, next_value
            self.row('canonical', less, ONE, ONE)
        return limbs

    def encode(self):
        # Public sparse circuit encoding. Wire 0 always contains one.
        data = bytearray(struct.pack('<III', F, len(self.values), len(self.rows)))
        for row in self.rows:
            for form in row:
                data.extend(struct.pack('<I', len(form)))
                for index, value in form:
                    data.extend(struct.pack('<II', index, value))
        return bytes(data)


def evaluate(form, witness):
    return sum(coefficient * witness[index] for index, coefficient in form) % F


def accepts(rows, witness):
    if witness[0] != 1:
        return False
    for left, right, output in rows:
        if (evaluate(left, witness) * evaluate(right, witness) - evaluate(output, witness)) % F:
            return False
    return True


def build(width, method, x, y, z, quotient, carry_change=0):
    require(all(0 <= v < 1 << 256 for v in (x, y, z, quotient)), 'word outside fixture ABI')
    radix = 1 << width
    size = (256 + width - 1) // width
    points = 2 * size - 1
    # Honest carries stay within +/- (L*(B-1)+1) by induction on the column.
    # Allocate a signed interval containing that bound and use its full width
    # in the soundness check, including for dishonest carry witnesses.
    bias = 1 << (size * (radix - 1) + 1).bit_length()
    residual_bound = size * (radix - 1)**2 + radix - 1 + (radix + 1) * bias
    require(residual_bound < F and points < F, 'no coefficient lift for this geometry')
    circuit = Circuit()
    xs, ys, zs, ks = [circuit.word(v, width, canonical) for v, canonical in
                      ((x, True), (y, True), (z, True), (quotient, False))]
    xd, yd, zd, kd, pd = [digits(v, width, size) for v in (x, y, z, quotient, P)]
    carries = []
    previous = 0
    for i in range(points - 1):
        indices = range(max(0, i-size+1), min(size, i+1))
        column = sum(xd[j]*yd[i-j] - pd[j]*kd[i-j] for j in indices)
        previous = (column + previous - (zd[i] if i < size else 0)) // radix
        candidate = previous + (carry_change if i == 0 else 0)
        form, _ = circuit.packed(candidate, bias.bit_length(), 'carry_bits', bias)
        carries.append(form)
    if method == 'columns':
        products = {}
        for i in range(size):
            for j in range(size):
                products[i, j] = circuit.alloc(xd[i] * yd[j])
                circuit.row('product', xs[i], ys[j], products[i, j])
        for i in range(points):
            terms = []
            for j in range(max(0, i-size+1), min(size, i+1)):
                terms.extend(((1, products[j, i-j]), (-pd[j], ks[i-j])))
            if i < size:
                terms.append((-1, zs[i]))
            if i:
                terms.append((1, carries[i-1]))
            if i < len(carries):
                terms.append((-radix, carries[i]))
            circuit.row('column_identity', combine(*terms), ONE, ZERO)
    elif method == 'evaluations':
        for point in range(points):
            powers = [pow(point, j, F) for j in range(max(size, len(carries)))]
            def at(forms):
                return combine(*zip(powers, forms))
            prime_at_point = sum(a*b for a, b in zip(powers, pd)) % F
            right = combine((prime_at_point, at(ks)), (1, at(zs)), (radix-point, at(carries)))
            circuit.row('product_identity', at(xs), at(ys), right)
    else:
        raise ValueError(method)
    return circuit, residual_bound


def fixture(label):
    return int.from_bytes(hashlib.sha256(label.encode('ascii')).digest(), 'big') % P


def run(width):
    methods = ('columns', 'evaluations')
    pairs = [(0, P-1), (1, P-1), (P-1, P-1), (F, F+1)]
    pairs.extend((fixture('sr1/x/' + str(i)), fixture('sr1/y/' + str(i))) for i in range(8))
    rows, reports, witnesses = {}, {}, {}
    for method in methods:
        witnesses[method] = []
        for i, (x, y) in enumerate(pairs):
            quotient, z = divmod(x*y, P)
            circuit, bound = build(width, method, x, y, z, quotient)
            if i == 0:
                rows[method] = circuit.rows
                encoded = circuit.encode()
                reports[method] = {'rows': len(circuit.rows), 'row_counts': {
                    '/'.join(k): v for k, v in sorted(circuit.counts.items())},
                    'wire_count_including_one': len(circuit.values), 'public_circuit_bytes': len(encoded),
                    'public_circuit_sha256': hashlib.sha256(encoded).hexdigest()}
            require(circuit.rows == rows[method], 'witness-dependent constraint system')
            require(accepts(rows[method], circuit.values), 'honest modular product rejected')
            witnesses[method].append(circuit.values)
        controls = {
            'noncanonical_result': (P-1, P-1, P+1, P-3, 0),
            'noncanonical_operand': (P, 1, 0, 1, 0),
            'wrong_quotient': (P-1, P-1, 1, P-3, 0),
            'wrong_residue': (P-1, P-1, 2, P-2, 0),
            'altered_carry': (P-1, P-1, 1, P-2, 1),
            'base_field_alias': (F, 1, 0, 0, 0)}
        for name, args in controls.items():
            bad, _ = build(width, method, *args)
            require(not accepts(rows[method], bad.values), method + ' accepted ' + name)
        reports[method]['rejected_controls'] = list(controls)
        reports[method]['thread_ns'] = []
    # Each timed pair replays the same product. Alternate order on the pinned CPU.
    for i in range(len(pairs)):
        for method in (methods if i % 2 == 0 else methods[::-1]):
            start = time.thread_time_ns()
            ok = accepts(rows[method], witnesses[method][i])
            elapsed = time.thread_time_ns() - start
            require(ok, 'timed replay failed')
            reports[method]['thread_ns'].append(elapsed)
    for report in reports.values():
        report['median_thread_ns'] = statistics.median(report['thread_ns'])
    return {'limb_bits': width, 'max_abs_coefficient_residual': bound,
            'babybear_modulus': F, 'honest_products': len(pairs), 'profiles': reports,
            'rows_saved_by_evaluations': reports['columns']['rows'] - reports['evaluations']['rows'],
            'public_bytes_saved_by_evaluations': reports['columns']['public_circuit_bytes'] - reports['evaluations']['public_circuit_bytes']}


if __name__ == '__main__':
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    results = [run(width) for width in (8, 12)]
    print(json.dumps({'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
          'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
          'python': platform.python_version(), 'machine': platform.machine(), 'cpu': cpu,
          'results': results, 'scope': 'One canonical modular product. Public circuit bytes and clear-witness replay CPU time. Account-point circuit integration, proof bytes and proof verification time remain open.'}, sort_keys=True))
