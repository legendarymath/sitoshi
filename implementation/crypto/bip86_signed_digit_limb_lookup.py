"""Compare fixed-base lookup circuits for a canonical four-limb secp256k1 scalar.

Run with python3. OpenSSL supplies the independent full-public-key oracle.
A product means multiplication of two witness-dependent field expressions. Linear
combinations, including multiplication by a fixed table coefficient, are free in
this metric. Point accumulation uses complete reference arithmetic outside the
count. The caller supplies canonical scalar limbs. Each circuit range-checks its
own digit representation and binds it to all four limbs independently.
"""
import hashlib
import json
import subprocess
from collections import Counter
from pathlib import Path

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
HALF = (N + 1) // 2
MASK64 = 2**64 - 1
MODES = ('ordinary', 'shifted', 'signed')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u:
        if (y + v) % P == 0:
            return None
        slope = 3 * x * x * pow(2 * y, -1, P)
    else:
        slope = (v - y) * pow(u - x, -1, P)
    xx = (slope * slope - x - u) % P
    return xx, (slope * (x - xx) - y) % P


def scale(k, point):
    acc = None
    while k:
        if k & 1:
            acc = add(acc, point)
        point = add(point, point)
        k >>= 1
    return acc


class Gates:
    def __init__(self):
        self.count = Counter()

    def mul(self, category, a, b):
        self.count[category] += 1
        return a * b % P

    def bit(self, x):
        require(self.mul('boolean', x, x - 1) == 0, 'non-Boolean witness')
        return x


def subset_basis(bits, gates):
    values = [1]
    for bit in bits:
        extra = [bit] + [gates.mul('lookup', bit, v) for v in values[1:]]
        values.extend(extra)
    return values


def coefficients(values):
    out = list(values)
    step = 1
    while step < len(out):
        for i in range(len(out)):
            if i & step:
                out[i] = (out[i] - out[i - step]) % P
        step *= 2
    return out


def prepare(points):
    # At the identity the ordinary circuit uses (0, 0) and a separate tag.
    xy = [p if p is not None else (0, 0) for p in points]
    return tuple(coefficients([p[j] for p in xy]) for j in range(2))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b)) % P


def interpolate(table, bits, gates):
    lo = subset_basis(bits[:3], gates)
    hi = subset_basis(bits[3:], gates)
    coords = []
    for column in table:
        terms = [dot(lo, column[i:i + 8]) for i in range(0, len(column), 8)]
        coords.append((terms[0] + sum(gates.mul('lookup', a, b)
                      for a, b in zip(terms[1:], hi[1:]))) % P)
    return tuple(coords), lo, hi


def zero_indicator(basis):
    return sum((-1 if i.bit_count() & 1 else 1) * v
               for i, v in enumerate(basis)) % P


def bits_of(v, count):
    return [(v >> j) & 1 for j in range(count)]


def witness(d, mode):
    high = d >> 4
    magnitude = d & 15 if high else 15 - (d & 15)
    return bits_of(magnitude, 4) + [high] if mode == 'signed' else bits_of(d, 5)


def lookup(table, raw_bits, mode, gates):
    bits = [gates.bit(b) for b in raw_bits]
    if mode == 'signed':
        # d = 15 - m + b(2m + 1). The point is (2b-1)(2m+1) times G_i/2.
        m = sum(bit << j for j, bit in enumerate(bits[:4]))
        b = bits[4]
        digit = (15 - m + gates.mul('decode', b, 2 * m + 1)) % P
        (x, y), _, _ = interpolate(table, bits[:4], gates)
        return (x, gates.mul('sign', 2 * b - 1, y)), digit, bits
    point, lo, hi = interpolate(table, bits, gates)
    if mode == 'ordinary':
        tag = gates.mul('identity_tag', zero_indicator(lo), zero_indicator(hi))
        point = None if tag else point
    return point, sum(bit << j for j, bit in enumerate(bits)), bits


def make_tables():
    tables = {mode: [] for mode in MODES}
    oracles = []
    base = G
    halfbase = scale(HALF, G)
    for _ in range(51):
        consecutive = [None]
        for _ in range(32):
            consecutive.append(add(consecutive[-1], base))
        # HALF is the inverse of 2 in the scalar group, not in the base field.
        odd_halves = [add(halfbase, p) for p in consecutive[:16]]
        require(all(p is not None for p in consecutive[1:] + odd_halves), 'finite table')
        tables['ordinary'].append(prepare(consecutive[:32]))
        tables['shifted'].append(prepare(consecutive[1:]))
        tables['signed'].append(prepare(odd_halves))
        oracles.append((consecutive, halfbase))
        for _ in range(5):
            base = add(base, base)
            halfbase = add(halfbase, halfbase)
    series = sum(1 << (5 * i) for i in range(51))
    anchors = {}
    for mode, offset in [('ordinary', 0), ('shifted', -series), ('signed', 31 * series * HALF)]:
        anchors[mode] = [scale((offset + (t << 255)) % N, G) for t in range(2)]
        if mode != 'ordinary':
            require(all(p is not None for p in anchors[mode]), 'finite anchors')
    return tables, anchors, oracles


def add_to_limbs(limbs, pos, digit, bits, mode, gates):
    word, shift = divmod(pos, 64)
    take = 64 - shift
    if take >= 5:
        limbs[word] += digit << shift
        return
    if mode != 'signed':
        low = sum(b << j for j, b in enumerate(bits[:take]))
    elif take == 4:
        low = digit - 16 * bits[4]
    else:
        part = sum(b << j for j, b in enumerate(bits[:take]))
        mask = (1 << take) - 1
        low = (mask - part + gates.mul('limb_split', bits[4], 2 * part - mask)) % P
    high = (digit - low) * pow(1 << take, -1, P) % P
    limbs[word] += low << shift
    limbs[word + 1] += high


def evaluate(tables, anchors, mode, scalar, claimed_limbs):
    gates = Gates()
    limbs = [0] * 4
    top = gates.bit(scalar >> 255)
    # A one-bit choice between two constant affine tuples is linear in top,
    # including an identity tag if needed. The complete group oracle uses tuples.
    acc = anchors[mode][top]
    for i, table in enumerate(tables[mode]):
        digit = (scalar >> (5 * i)) & 31
        point, decoded, bits = lookup(table, witness(digit, mode), mode, gates)
        add_to_limbs(limbs, 5 * i, decoded, bits, mode, gates)
        acc = add(acc, point)
    limbs[3] += top << 63
    require(len(claimed_limbs) == 4 and all(0 <= v <= MASK64 for v in claimed_limbs), 'limb domain')
    require(all((x - y) % P == 0 for x, y in zip(limbs, claimed_limbs)), 'limb binding')
    k = sum(v << (64 * j) for j, v in enumerate(claimed_limbs))
    require(0 < k < N, 'scalar domain')
    return acc, dict(gates.count)


def compressed(point):
    x, y = point
    return bytes([2 + (y & 1)]) + x.to_bytes(32, 'big')


def openssl_public(k):
    der = bytes.fromhex('302e0201010420') + k.to_bytes(32, 'big') + bytes.fromhex('a00706052b8104000a')
    run = subprocess.run(['openssl', 'ec', '-inform', 'DER', '-pubout', '-outform', 'DER',
                          '-conv_form', 'compressed'], input=der, capture_output=True, check=True)
    prefix = bytes.fromhex('3036301006072a8648ce3d020106052b8104000a032200')
    require(len(run.stdout) == len(prefix) + 33 and run.stdout.startswith(prefix), 'OpenSSL SPKI')
    return run.stdout[len(prefix):]


def exhaustive(tables, oracles):
    checked = 0
    for i, (ordinary, halfbase) in enumerate(oracles):
        bias = add(scale(15, ordinary[1]), halfbase)
        for d in range(32):
            expected = {'ordinary': ordinary[d], 'shifted': ordinary[d + 1],
                        'signed': add(ordinary[d], (bias[0], -bias[1] % P))}
            for mode in MODES:
                point, decoded, bits = lookup(tables[mode][i], witness(d, mode), mode, Gates())
                require(decoded == d and point == expected[mode], 'window oracle')
                limbs = [0] * 4
                add_to_limbs(limbs, 5 * i, decoded, bits, mode, Gates())
                require(limbs == words(d << (5 * i)), 'digit placement')
                checked += 1
    return checked


def words(k):
    return [(k >> (64 * j)) & MASK64 for j in range(4)]


def rejects(fn, reason):
    try:
        fn()
    except ValueError as exc:
        require(str(exc) == reason, 'unexpected rejection: ' + str(exc))
        return
    raise AssertionError('accepted invalid control: ' + reason)


def main():
    tables, anchors, oracles = make_tables()
    checked = exhaustive(tables, oracles)
    corpus = {1, 2, 31, 32, N - 1, N - 2}
    for j in (64, 128, 192, 255):
        corpus.update((1 << j) + delta for delta in (-1, 0, 1))
    for i in range(16):
        h = hashlib.sha256(('Sitoshi public lookup fixture ' + str(i)).encode()).digest()
        corpus.add(1 + int.from_bytes(h, 'big') % (N - 1))
    counts = {}
    for k in sorted(corpus):
        reference = openssl_public(k)
        for mode in MODES:
            point, count = evaluate(tables, anchors, mode, k, words(k))
            require(compressed(point) == reference, 'OpenSSL public key mismatch')
            require(count == counts.setdefault(mode, count), 'data-dependent product count')
    for mode in MODES:
        for j in range(4):
            wrong = words(1)
            wrong[j] ^= 1
            rejects(lambda: evaluate(tables, anchors, mode, 1, wrong), 'limb binding')
        for k in (0, N):
            rejects(lambda: evaluate(tables, anchors, mode, k, words(k)), 'scalar domain')
        for slot in range(5):
            bad = [0] * 5
            bad[slot] = 2
            rejects(lambda: lookup(tables[mode][0], bad, mode, Gates()), 'non-Boolean witness')
    totals = {mode: sum(values.values()) for mode, values in counts.items()}
    require(totals['signed'] < totals['shifted'] < totals['ordinary'], 'product ordering')
    print(json.dumps({'status': 'PASS', 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                      'openssl': subprocess.check_output(['openssl', 'version'], text=True).strip(),
                      'checked_mode_window_digit_cases': checked, 'independent_public_keys': len(corpus),
                      'field_products_per_scalar': counts, 'totals_including_digit_booleanity': totals,
                      'scope': 'Four prevalidated canonical limbs in the secp256k1 base field. Signed mode replaces the ordinary bit decomposition. If ordinary bits are already required elsewhere, use the shifted comparison or charge the signed circuit for additional witness bits. The count excludes the common scalar-order comparison, group additions, linear-row cost, HMAC, transaction binding and proof serialization. No timing or proof-size claim.'}, sort_keys=True))


if __name__ == '__main__':
    main()
