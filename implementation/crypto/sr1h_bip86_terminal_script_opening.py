"""Measure the private TapTweak hash removed by opening the BIP-86 internal key.

All keys are deterministic public test fixtures. Run with Python 3.8 or later.
The private-child-to-opening equality is a required proof constraint. The harness
checks its intended semantics on fixtures and does not implement that proof.
"""
import hashlib
import hmac
import json
import platform
from collections import Counter


P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
HARD = 1 << 31
TAG = hashlib.sha256(b'TapTweak').digest()
IV = tuple(int(x, 16) for x in '''6a09e667 bb67ae85 3c6ef372 a54ff53a
510e527f 9b05688c 1f83d9ab 5be0cd19'''.split())
K = tuple(int(x, 16) for x in '''428a2f98 71374491 b5c0fbcf e9b5dba5 3956c25b 59f111f1 923f82a4 ab1c5ed5
 d807aa98 12835b01 243185be 550c7dc3 72be5d74 80deb1fe 9bdc06a7 c19bf174
 e49b69c1 efbe4786 0fc19dc6 240ca1cc 2de92c6f 4a7484aa 5cb0a9dc 76f988da
 983e5152 a831c66d b00327c8 bf597fc7 c6e00bf3 d5a79147 06ca6351 14292967
 27b70a85 2e1b2138 4d2c6dfc 53380d13 650a7354 766a0abb 81c2c92e 92722c85
 a2bfe8a1 a81a664b c24b8b70 c76c51a3 d192e819 d6990624 f40e3585 106aa070
 19a4c116 1e376c08 2748774c 34b0bcb5 391c0cb3 4ed8aa4a 5b9cca4f 682e6ff3
 748f82ee 78a5636f 84c87814 8cc70208 90befffa a4506ceb bef9a3f7 c67178f2'''.split())


def check(ok, label):
    if not ok:
        raise RuntimeError(label)


def b32(x):
    return x.to_bytes(32, 'big')


# Wallet-side reference: left-to-right multiplication in Jacobian coordinates.
def double_j(point):
    x, y, z = point
    yy = y * y % P
    s = 4 * x * yy % P
    m = 3 * x * x % P
    nx = (m * m - 2 * s) % P
    return nx, (m * (s - nx) - 8 * yy * yy) % P, 2 * y * z % P


def add_generator(point):
    x, y, z = point
    if z == 0:
        return G[0], G[1], 1
    zz = z * z % P
    h = (G[0] * zz - x) % P
    r = (G[1] * zz * z - y) % P
    if h == 0:
        return double_j(point) if r == 0 else (0, 1, 0)
    hh = h * h % P
    hhh = h * hh % P
    v = x * hh % P
    nx = (r * r - hhh - 2 * v) % P
    return nx, (r * (v - nx) - y * hhh) % P, z * h % P


def wallet_point(secret):
    check(0 < secret < N, 'fixture scalar range')
    point = (0, 1, 0)
    for digit in bin(secret)[2:]:
        point = double_j(point)
        if digit == '1':
            point = add_generator(point)
    x, y, z = point
    inv = pow(z, -1, P)
    return x * inv**2 % P, y * inv**3 % P


def child(parent, index):
    secret, chain = parent
    if index & HARD:
        material = b'\x00' + b32(secret)
    else:
        x, y = wallet_point(secret)
        material = bytes([2 + (y & 1)]) + b32(x)
    digest = hmac.digest(chain, material + index.to_bytes(4, 'big'), 'sha512')
    offset = int.from_bytes(digest[:32], 'big')
    result = (secret + offset) % N
    check(offset < N and result != 0, 'invalid deterministic child fixture')
    return result, digest[32:]


def wallet_fixtures(lane):
    seed = hashlib.sha512(b'Sitoshi/SR1H/terminal-opening/v1' + bytes([lane])).digest()
    root = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    node = int.from_bytes(root[:32], 'big'), root[32:]
    check(0 < node[0] < N, 'invalid master fixture')
    for index in (86 | HARD, 1 | HARD, lane | HARD):
        node = child(node, index)
    branches = [child(node, branch) for branch in (0, 1)]
    rows = []
    for branch, index in ((0, 0), (1, 0), (0, 257), (1, HARD - 1)):
        secret = child(branches[branch], index)[0]
        x, y = wallet_point(secret)
        internal = b32(x)
        tweak = int.from_bytes(hashlib.sha256(TAG + TAG + internal).digest(), 'big')
        check(tweak < N, 'invalid fixture tweak')
        signing_key = ((N - secret if y & 1 else secret) + tweak) % N
        qx, qy = wallet_point(signing_key)
        rows.append((internal, b'\x51\x20' + b32(qx), (y & 1, qy & 1)))
    return rows


# Public verifier: even-y lift and right-to-left affine multiplication.
def affine_add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u:
        if (y + v) % P == 0:
            return None
        slope = 3 * x * x * pow(2 * y, -1, P) % P
    else:
        slope = (v - y) * pow((u - x) % P, -1, P) % P
    nx = (slope * slope - x - u) % P
    return nx, (slope * (x - nx) - y) % P


def public_script(internal):
    if len(internal) != 32:
        return None
    x = int.from_bytes(internal, 'big')
    if x >= P:
        return None
    rhs = (x**3 + 7) % P
    y = pow(rhs, (P + 1) // 4, P)
    if y * y % P != rhs:
        return None
    result = (x, P - y if y & 1 else y)
    scalar = int.from_bytes(hashlib.sha256(TAG * 2 + internal).digest(), 'big')
    if scalar >= N:
        return None
    base = G
    while scalar:
        if scalar & 1:
            result = affine_add(result, base)
        scalar >>= 1
        base = affine_add(base, base)
    return None if result is None else b'\x51\x20' + b32(result[0])


def accepts_record(record, derived_keys, prevout_scripts):
    count = len(prevout_scripts)
    if count == 0 or len(derived_keys) != count or len(record) != 32 * count:
        return False
    for i, script in enumerate(prevout_scripts):
        opening = record[32*i:32*(i+1)]
        if opening != derived_keys[i] or public_script(opening) != script:
            return False
    return True


# Wire IDs 0 and 1 are constants. Every other ID is symbolic even when all
# eight fixture values happen to agree. Each emitted operation evaluates all
# eight assignments. The counter folds constants, with no global gate sharing.
class Circuit:
    def __init__(self):
        self.values = bytearray([0, 255])
        self.gates = Counter()

    def wire(self, value):
        self.values.append(value)
        return len(self.values) - 1

    def xor(self, a, b):
        if a == b:
            return 0
        if a == 0 or b == 0:
            return a or b
        self.gates['xor'] += 1
        return self.wire(self.values[a] ^ self.values[b])

    def product(self, a, b):
        if a == 0 or b == 0:
            return 0
        if a == 1 or a == b:
            return b
        if b == 1:
            return a
        self.gates['and'] += 1
        return self.wire(self.values[a] & self.values[b])

    def majority(self, a, b, c):
        return self.xor(a, self.product(self.xor(a, b), self.xor(a, c)))

    def add(self, *words):
        result = words[0]
        for word in words[1:]:
            summed = []
            carry = 0
            for i, (a, b) in enumerate(zip(result, word)):
                summed.append(self.xor(self.xor(a, b), carry))
                if i < 31:
                    carry = self.majority(a, b, carry)
            result = summed
        return result

    def sigma(self, w, a, b, c, shift=False):
        return [self.xor(self.xor(w[(i+a) % 32], w[(i+b) % 32]),
                         0 if shift and i+c >= 32 else w[(i+c) % 32]) for i in range(32)]


def word(value):
    return [(value >> bit) & 1 for bit in range(32)]


def words(data):
    return [word(int.from_bytes(data[i:i+4], 'big')) for i in range(0, len(data), 4)]


def compress(net, state, block):
    schedule = list(block)
    for i in range(16, 64):
        schedule.append(net.add(schedule[i-16], net.sigma(schedule[i-15], 7, 18, 3, True),
                                schedule[i-7], net.sigma(schedule[i-2], 17, 19, 10, True)))
    a, b, c, d, e, f, g, h = state
    for const, message in zip(K, schedule):
        choose = [net.xor(z, net.product(x, net.xor(y, z))) for x, y, z in zip(e, f, g)]
        maj = [net.majority(x, y, z) for x, y, z in zip(a, b, c)]
        t1 = net.add(h, net.sigma(e, 6, 11, 25), choose, word(const), message)
        t2 = net.add(net.sigma(a, 2, 13, 22), maj)
        a, b, c, d, e, f, g, h = net.add(t1, t2), a, b, c, net.add(d, t1), e, f, g
    return [net.add(old, new) for old, new in zip(state, (a, b, c, d, e, f, g, h))]


def private_hash_gate(keys):
    check(len(keys) == 8 and all(len(k) == 32 for k in keys), 'circuit fixture dimensions')
    net = Circuit()
    mid = compress(net, [word(v) for v in IV], words(TAG + TAG))
    check(not net.gates, 'public tag prefix must fold to constants')
    block = []
    for offset in range(0, 32, 4):
        values = [int.from_bytes(k[offset:offset+4], 'big') for k in keys]
        block.append([net.wire(sum(((v >> bit) & 1) << lane for lane, v in enumerate(values)))
                      for bit in range(32)])
    padding = b'\x80' + bytes(23) + (96 * 8).to_bytes(8, 'big')
    result = compress(net, mid, block + words(padding))
    for lane, key in enumerate(keys):
        digest = b''.join(sum(((net.values[w] >> lane) & 1) << i for i, w in enumerate(row))
                          .to_bytes(4, 'big') for row in result)
        check(digest == hashlib.sha256(TAG + TAG + key).digest(), 'private digest mismatch')
    check(net.gates['and'] > 0, 'missing nonlinear gates')
    return net.gates


def panel(wallets, count):
    totals = Counter()
    for i in range(count):
        totals.update(private_hash_gate([wallet[i][0] for wallet in wallets]))
    payload_lengths = set()
    mutations = Counter()
    for index, wallet in enumerate(wallets):
        rows = wallet[:count]
        keys = [row[0] for row in rows]
        scripts = [row[1] for row in rows]
        record = b''.join(keys)
        check(accepts_record(record, keys, scripts), 'honest opening rejected')
        payload_lengths.add(len(record))
        other = wallets[(index + 1) % len(wallets)][0]
        cases = {'short': (record[:-1], keys, scripts),
                 'trailing': (record + b'\x00', keys, scripts),
                 'wrong_prevout': (record, keys, [other[1]] + scripts[1:]),
                 'foreign_key_and_matching_script': (other[0] + record[32:], keys, [other[1]] + scripts[1:])}
        if count > 1:
            cases['reordered_openings'] = (b''.join(keys[::-1]), keys, scripts)
            cases['reordered_prevouts'] = (record, keys, scripts[::-1])
        for label, args in cases.items():
            check(not accepts_record(*args), label)
            mutations[label] += 1
    check(payload_lengths == {count * 32}, 'wire accounting')
    return {'inputs': count, 'wallets': len(wallets), 'opening_payload_bytes': payload_lengths.pop(),
            'private_taptweak_only_gates_removed': dict(totals), 'digest_comparisons': len(wallets) * count,
            'rejected_fixture_mutations': dict(mutations)}


def main():
    check(len(K) == 64, 'SHA-256 constants')
    check(wallet_point(1) == G and wallet_point(N-1) == (G[0], P-G[1]), 'group endpoints')
    check(public_script(b32(P)) is None and public_script(b32(0)) is None, 'invalid x-only encodings')
    wallets = [wallet_fixtures(i) for i in range(8)]
    parity = Counter(f'{p}{q}' for wallet in wallets for _, _, (p, q) in wallet)
    check(set(parity) == {'00', '01', '10', '11'}, 'parity coverage')
    panels = [panel(wallets, count) for count in (1, 4)]
    for kind, single in panels[0]['private_taptweak_only_gates_removed'].items():
        check(panels[1]['private_taptweak_only_gates_removed'][kind] == 4 * single, 'gate accounting')
    print(json.dumps({'status': 'PASS', 'python': platform.python_version(), 'panels': panels,
                      'internal_output_parity_histogram': dict(parity), 'serialized_recovery_proof_bytes': None,
                      'scope': 'Opening payload assumes the internal key was previously private. Gate counts cover only the hash in this Boolean circuit. Opening equality, private scalar-to-point costs, complete proof size, disclosure safety, payment authorization and block CPU require separate evidence.'}, sort_keys=True))


if __name__ == '__main__':
    main()
