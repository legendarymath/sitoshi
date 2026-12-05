"""Benchmark the private scalar-to-public-point step of SR-1 account recovery.

Public inputs are the two affine coordinates of a BIP-86 account public key.
Private inputs are the 256 little-endian bits of its BIP-32 account scalar.
The arithmetic field is the secp256k1 base field. The emitted rows are R1CS
constraints A(w) * B(w) = C(w), with w[0] fixed to one. A transparent
witness replay measures circuit cost. It does not provide a private proof.
"""
import ctypes as ct
import ctypes.util
import hashlib
import hmac
import json
import os
import platform
import statistics
import struct
import sys
import tempfile
import time
from pathlib import Path

P = 2**256 - 2**32 - 977
N = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)
ONE = {0: 1}
ZERO = {}
ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/sr1_account_point_constraints.json'
WIDTHS = (2, 4, 5)
MODES = ('coordinate_mux', 'shared_monomials')


class PointOracle:
    """OpenSSL supplies fixed public tables and independent expected points."""
    def __init__(self):
        lib = self.lib = ct.CDLL(ctypes.util.find_library('crypto') or 'libcrypto.so')
        ptr, integer, size = ct.c_void_p, ct.c_int, ct.c_size_t
        functions = {
            'OBJ_txt2nid': (integer, [ct.c_char_p]),
            'EC_GROUP_new_by_curve_name': (ptr, [integer]),
            'EC_GROUP_free': (None, [ptr]),
            'EC_POINT_new': (ptr, [ptr]),
            'EC_POINT_free': (None, [ptr]),
            'BN_CTX_new': (ptr, []), 'BN_CTX_free': (None, [ptr]),
            'BN_bin2bn': (ptr, [ct.c_char_p, integer, ptr]), 'BN_free': (None, [ptr]),
            'EC_POINT_mul': (integer, [ptr, ptr, ptr, ptr, ptr, ptr]),
            'EC_POINT_point2oct': (size, [ptr, ptr, integer, ptr, size, ptr]),
            'OpenSSL_version': (ct.c_char_p, [integer]),
        }
        for name, (restype, argtypes) in functions.items():
            fn = getattr(lib, name)
            fn.restype, fn.argtypes = restype, argtypes
        self.group = lib.EC_GROUP_new_by_curve_name(lib.OBJ_txt2nid(b'secp256k1'))
        if not self.group:
            raise RuntimeError('OpenSSL secp256k1 group unavailable')
        self.ctx = lib.BN_CTX_new()
        self.point = lib.EC_POINT_new(self.group)
        if not self.ctx or not self.point:
            self.close()
            raise MemoryError('OpenSSL EC allocation')

    def close(self):
        self.lib.EC_POINT_free(self.point)
        self.lib.BN_CTX_free(self.ctx)
        self.lib.EC_GROUP_free(self.group)

    def xy(self, scalar):
        raw = scalar.to_bytes(32, 'big')
        bn = self.lib.BN_bin2bn(raw, len(raw), None)
        if not bn:
            raise MemoryError('BN_bin2bn')
        try:
            if self.lib.EC_POINT_mul(self.group, self.point, bn, None, None, self.ctx) != 1:
                raise RuntimeError('EC_POINT_mul')
            buf = ct.create_string_buffer(65)
            size = self.lib.EC_POINT_point2oct(self.group, self.point, 4, buf, len(buf), self.ctx)
            if size != 65 or buf.raw[0] != 4:
                raise ValueError('expected a finite uncompressed public point')
            return int.from_bytes(buf.raw[1:33], 'big'), int.from_bytes(buf.raw[33:], 'big')
        finally:
            self.lib.BN_free(bn)


def account_fixture():
    seed = hashlib.sha512(b'Sitoshi public SR-1 account-point circuit fixture v1').digest()
    block = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    key = int.from_bytes(block[:32], 'big')
    assert 0 < key < N
    for child in (86, 1, 0):
        message = bytes(1) + key.to_bytes(32, 'big') + struct.pack('>I', (1 << 31) + child)
        block = hmac.digest(block[32:], message, 'sha512')
        left = int.from_bytes(block[:32], 'big')
        key = (key + left) % N
        assert left < N and key != 0, 'invalid child in fixed fixture'
    return key


def const(value):
    value %= P
    return {0: value} if value else {}


def linear(terms):
    result = {}
    for factor, expression in terms:
        for wire, coefficient in expression.items():
            result[wire] = result.get(wire, 0) + factor * coefficient
    return {wire: value % P for wire, value in result.items() if value % P}


def plus(a, b):
    return linear(((1, a), (1, b)))


def minus(a, b):
    return linear(((1, a), (-1, b)))


def evaluate(expression, witness):
    return sum(coef * witness[wire] for wire, coef in expression.items()) % P


class Circuit:
    def __init__(self, public_point, scalar):
        self.witness = [1, *public_point]
        self.rows = []
        self.labels = []
        self.bits = [self.wire((scalar >> i) & 1) for i in range(256)]
        for bit in self.bits:
            self.row(bit, minus(bit, ONE), ZERO, 'bit')

    def wire(self, value):
        index = len(self.witness)
        self.witness.append(value % P)
        return {index: 1}

    def row(self, a, b, c, label):
        self.rows.append((a, b, c))
        self.labels.append(label)

    def mul(self, a, b, label):
        if not a or not b:
            return ZERO
        if len(a) == 1 and 0 in a:
            return linear(((a[0], b),))
        if len(b) == 1 and 0 in b:
            return linear(((b[0], a),))
        value = evaluate(a, self.witness) * evaluate(b, self.witness)
        output = self.wire(value)
        self.row(a, b, output, label)
        return output

    def bind(self, expression, label):
        output = self.wire(evaluate(expression, self.witness))
        self.row(expression, ONE, output, label)
        return output


def check(rows, labels, witness):
    if witness[0] != 1:
        raise ValueError('constant wire must equal one')
    errors = []
    for (a, b, c), label in zip(rows, labels, strict=True):
        if (evaluate(a, witness) * evaluate(b, witness) - evaluate(c, witness)) % P:
            errors.append(label)
    return errors


def table_for(oracle, width):
    windows = []
    for offset in range(0, 256, width):
        bits = min(width, 256 - offset)
        points = [(0, 0)] + [oracle.xy(digit << offset) for digit in range(1, 1 << bits)]
        windows.append(tuple(zip(*points)))
    return windows


def mux_coordinate(circuit, bits, values):
    layer = [const(value) for value in values]
    for bit in bits:
        layer = [plus(lo, circuit.mul(bit, minus(hi, lo), 'lookup'))
                 for lo, hi in zip(layer[::2], layer[1::2], strict=True)]
    return layer[0]


def multilinear_coefficients(values, width):
    coefficients = list(values)
    for bit in range(width):
        for mask in range(len(coefficients)):
            if mask & (1 << bit):
                coefficients[mask] = (coefficients[mask] - coefficients[mask ^ (1 << bit)]) % P
    return coefficients


def lookup(circuit, bits, table, mode):
    if mode == 'coordinate_mux':
        values = [mux_coordinate(circuit, bits, column) for column in table]
    else:
        products = [ONE]
        for mask in range(1, 1 << len(bits)):
            low = mask & -mask
            products.append(circuit.mul(products[mask ^ low], bits[low.bit_length() - 1], 'lookup'))
        values = [linear(zip(multilinear_coefficients(column, len(bits)), products, strict=True))
                  for column in table]
    return tuple(circuit.bind(value, 'lookup_output') for value in values)


def synthesize(public_point, scalar, width, tables, mode):
    c = Circuit(public_point, scalar)
    # Compare the bits as an integer, independently of packing modulo P.
    greater = ZERO
    for i, bit in enumerate(c.bits):
        both = c.mul(bit, greater, 'range_step')
        greater = both if ((N - 1) >> i) & 1 else minus(plus(bit, greater), both)
    c.row(greater, ONE, ZERO, 'range')
    ax = ay = alive = ZERO
    for j, table in enumerate(tables):
        bits = c.bits[j * width:(j + 1) * width]
        qx, qy = lookup(c, bits, table, mode)
        empty = ONE
        for bit in bits:
            empty = c.mul(empty, minus(ONE, bit), 'digit_zero')
        present = minus(ONE, empty)
        active = c.mul(alive, present, 'active')
        dx = minus(qx, ax)
        delta = evaluate(dx, c.witness)
        inv_value = pow(delta, -1, P) if delta and evaluate(active, c.witness) else 0
        inverse = c.wire(inv_value)
        c.row(dx, inverse, active, 'affine_inverse')
        slope = c.mul(minus(qy, ay), inverse, 'slope')
        sum_x, sum_y = plus(ax, qx), plus(ay, qy)
        cx = minus(c.mul(slope, slope, 'affine_x'), sum_x)
        cy = minus(c.mul(slope, minus(ax, cx), 'affine_y'), ay)
        # An absent point has the sentinel coordinates (0,0). An active
        # addition joins a smaller nonzero partial scalar to a larger digit
        # multiple. Their sum is <= k < n, excluding inverse points as well.
        ax = c.bind(plus(sum_x, c.mul(active, minus(cx, sum_x), 'select_x')), 'acc_x')
        ay = c.bind(plus(sum_y, c.mul(active, minus(cy, sum_y), 'select_y')), 'acc_y')
        alive = c.bind(minus(plus(alive, present), active), 'acc_present')
    c.row(alive, ONE, ONE, 'nonzero')
    c.row(ax, ONE, {1: 1}, 'public_x')
    c.row(ay, ONE, {2: 1}, 'public_y')
    return c


def encode_rows(rows):
    # Each sparse linear form has a u32 term count and sorted pairs of
    # u32 wire index and canonical 32-byte little-endian field coefficient.
    payload = bytearray()
    terms = 0
    for row in rows:
        for expression in row:
            payload.extend(struct.pack('<I', len(expression)))
            for wire, value in sorted(expression.items()):
                payload.extend(struct.pack('<I', wire))
                payload.extend(value.to_bytes(32, 'little'))
                terms += 1
    return len(payload), hashlib.sha256(payload).hexdigest(), terms


def profile(oracle, key, public, width, tables, mode):
    base = synthesize(public, key, width, tables, mode)
    replay_ns = []
    for _ in range(5):
        start = time.thread_time_ns()
        errors = check(base.rows, base.labels, base.witness)
        replay_ns.append(time.thread_time_ns() - start)
        assert not errors, errors[:5]
    size, digest, terms = encode_rows(base.rows)
    gx, gy = oracle.xy(1)
    vectors = [(1, (gx, gy), []), (N - 1, (gx, (-gy) % P), []),
               (0, (gx, gy), ['nonzero', 'public_x', 'public_y']),
               (N + 1, (gx, gy), ['range'])]
    for test_key, statement, expected in vectors:
        test = synthesize(statement, test_key, width, tables, mode)
        assert test.rows == base.rows and test.labels == base.labels, 'witness-dependent circuit'
        assert check(base.rows, base.labels, test.witness) == expected, (width, mode, test_key)
    changed = list(base.witness)
    changed[2] = (-changed[2]) % P
    assert check(base.rows, base.labels, changed) == ['public_y']
    changed = list(base.witness)
    changed[3] = 2
    assert 'bit' in check(base.rows, base.labels, changed)
    return {'window_bits': width, 'lookup': mode, 'constraints': len(base.rows),
            'lookup_product_rows': base.labels.count('lookup'), 'wire_count_including_one': len(base.witness),
            'coefficient_entries': terms, 'encoded_row_bytes': size, 'row_sha256': digest,
            'python_witness_replay_thread_ns': replay_ns, 'median_replay_ns': statistics.median(replay_ns)}


def main():
    if not __debug__:
        raise RuntimeError('run with Python assertions enabled')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    oracle = PointOracle()
    try:
        key = account_fixture()
        public = oracle.xy(key)
        rows = []
        for width in WIDTHS:
            tables = table_for(oracle, width)
            for mode in MODES:
                rows.append(profile(oracle, key, public, width, tables, mode))
        openssl = oracle.lib.OpenSSL_version(0).decode()
    finally:
        oracle.close()
    comparisons = []
    for mux, shared in zip(rows[::2], rows[1::2], strict=True):
        assert mux['window_bits'] == shared['window_bits'] and mux['lookup'] != shared['lookup']
        comparisons.append({'window_bits': mux['window_bits'],
                            'mux_minus_shared_constraints': mux['constraints'] - shared['constraints'],
                            'mux_minus_shared_row_bytes': mux['encoded_row_bytes'] - shared['encoded_row_bytes']})
    compressed = bytes([2 + public[1] % 2]) + public[0].to_bytes(32, 'big')
    result = {'schema': 1, 'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
              'path': "m/86'/1'/0'", 'account_pubkey_hex': compressed.hex(), 'field_modulus_hex': hex(P),
              'profiles': rows, 'paired_encoding_deltas': comparisons, 'cpu': cpu, 'machine': platform.machine(),
              'python': sys.version.split()[0], 'openssl': openssl,
              'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'scope': 'Fixed-base account-point circuit over the secp256k1 base field. Row bytes encode the static constraint system. CPU samples replay a disclosed witness in Python. The hardened HMACs were evaluated outside the circuit. A private proof, non-native field costs, Taproot derivation and spend authorization are outside this benchmark.'}
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATA.parent, delete=False, encoding='utf-8') as out:
        tmp = Path(out.name)
        try:
            json.dump(result, out, indent=2, sort_keys=True, allow_nan=False)
            out.write('\n')
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    try:
        os.replace(tmp, DATA)
    finally:
        tmp.unlink(missing_ok=True)
    assert json.loads(DATA.read_text(encoding='utf-8')) == result
    print(json.dumps({'status': 'PASS', 'dataset': str(DATA.relative_to(ROOT)),
                      'dataset_sha256': hashlib.sha256(DATA.read_bytes()).hexdigest(),
                      'profiles': rows, 'paired_encoding_deltas': comparisons}, sort_keys=True))


if __name__ == '__main__':
    main()
