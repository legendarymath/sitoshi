"""SIT-BIP-0501 research fixture. Run with Python 3 and public test data only.

For each enrolled row (account, change, index, scriptPubKey), the same private
64-byte seed must derive that exact script at m/84'/0'/account'/change/index.
The caller supplies the enrollment. Chainstate lookup, ownership of a particular
outpoint, payment authorization and zero-knowledge verification are separate.
The public test mnemonic below is never suitable for funding. The elliptic
curve arithmetic is variable-time and is only used to evaluate synthetic rows.
"""

import hashlib
import hmac
import json
import struct
from collections import Counter
from math import isqrt


MASK = (1 << 64) - 1
HARD = 1 << 31
P = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f
N = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
GX = 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
GY = 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8
INF = (0, 1, 0)
MODES = ('independent_paths', 'shared_prefixes', 'shared_prefixes_and_pads')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def cube_root(number):
    lo = 0
    hi = 1 << ((number.bit_length() + 2) // 3)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** 3 <= number:
            lo = mid
        else:
            hi = mid
    return lo


# Generate the standard SHA-512 constants from exact integer roots.
primes = [n for n in range(2, 410) if all(n % d for d in range(2, isqrt(n) + 1))]
IV = tuple(isqrt(p << 128) & MASK for p in primes[:8])
K = tuple(cube_root(p << 192) & MASK for p in primes[:80])


def rotate(x, count):
    return ((x >> count) | (x << (64 - count))) & MASK


def compress(state, block, counts, kind):
    words = list(struct.unpack('>16Q', block))
    counts[kind] += 1
    for i in range(16, 80):
        x, y = words[i - 15], words[i - 2]
        small0 = rotate(x, 1) ^ rotate(x, 8) ^ (x >> 7)
        small1 = rotate(y, 19) ^ rotate(y, 61) ^ (y >> 6)
        words.append((words[i - 16] + small0 + words[i - 7] + small1) & MASK)
    a, b, c, d, e, f, g, h = state
    for k, word in zip(K, words):
        big1 = rotate(e, 14) ^ rotate(e, 18) ^ rotate(e, 41)
        big0 = rotate(a, 28) ^ rotate(a, 34) ^ rotate(a, 39)
        choose = (e & f) ^ (~e & g)
        majority = (a & b) ^ (a & c) ^ (b & c)
        t1 = h + big1 + choose + k + word
        a, b, c, d, e, f, g, h = ((t1 + big0 + majority) & MASK, a, b, c,
                                    (d + t1) & MASK, e, f, g)
    return tuple((old + new) & MASK for old, new in zip(state, (a, b, c, d, e, f, g, h)))


def finish_after_pad(state, message, counts):
    # Each fixture message fits one final block after one full HMAC pad block.
    require(len(message) <= 111, 'message outside fixed SHA-512 profile')
    block = message + b'\x80' + bytes(111 - len(message))
    block += (8 * (128 + len(message))).to_bytes(16, 'big')
    return struct.pack('>8Q', *compress(state, block, counts, 'payload_compressions'))


class CountedHmac:
    def __init__(self, reuse_pads):
        self.pads = {} if reuse_pads else None
        self.counts = Counter()

    def __call__(self, key, message):
        pair = self.pads.get(key) if self.pads is not None else None
        if pair is None:
            require(len(key) <= 128, 'key outside fixed HMAC profile')
            padded = key.ljust(128, b'\x00')
            pair = tuple(compress(IV, bytes(x ^ pad for x in padded), self.counts,
                                  'pad_compressions') for pad in (0x36, 0x5c))
            if self.pads is not None:
                self.pads[key] = pair
        inner = finish_after_pad(pair[0], message, self.counts)
        result = finish_after_pad(pair[1], inner, self.counts)
        require(result == hmac.digest(key, message, 'sha512'), 'native HMAC disagreement')
        self.counts['hmac_calls'] += 1
        return result


def double(point):
    x, y, z = point
    if z == 0 or y == 0:
        return INF
    yy = y * y % P
    s = 4 * x * yy % P
    m = 3 * x * x % P
    nx = (m * m - 2 * s) % P
    return nx, (m * (s - nx) - 8 * yy * yy) % P, 2 * y * z % P


def add_generator(point):
    x, y, z = point
    if z == 0:
        return GX, GY, 1
    zz = z * z % P
    h = (GX * zz - x) % P
    r = (GY * zz * z - y) % P
    if h == 0:
        return double(point) if r == 0 else INF
    hh = h * h % P
    v = x * hh % P
    hhh = hh * h % P
    nx = (r * r - hhh - 2 * v) % P
    return nx, (r * (v - nx) - y * hhh) % P, z * h % P


def public_key(secret):
    require(0 < secret < N, 'invalid private scalar')
    point = INF
    for bit in bin(secret)[2:]:
        point = double(point)
        if bit == '1':
            point = add_generator(point)
    x, y, z = point
    inv = pow(z, -1, P)
    ax, ay = x * inv ** 2 % P, y * inv ** 3 % P
    return bytes([2 + (ay & 1)]) + ax.to_bytes(32, 'big')


def master(seed, mac):
    require(len(seed) == 64, 'expected a 64-byte seed')
    data = mac(b'Bitcoin seed', seed)
    secret = int.from_bytes(data[:32], 'big')
    require(0 < secret < N, 'invalid master scalar')
    return secret, data[32:]


def child(parent, number, mac):
    secret, chain = parent
    if number & HARD:
        prefix = b'\x00' + secret.to_bytes(32, 'big')
    else:
        prefix = public_key(secret)
    data = mac(chain, prefix + struct.pack('>I', number))
    tweak = int.from_bytes(data[:32], 'big')
    value = (secret + tweak) % N
    # The row commits to an exact index. Never skip forward on invalid CKD.
    require(tweak < N and value != 0, 'invalid child at the enrolled index')
    return value, data[32:]


def path_for(locator):
    account, change, index = locator
    require(all(type(v) is int for v in locator), 'non-integer locator')
    require(0 <= account < HARD and change in (0, 1) and 0 <= index < HARD,
            'locator outside BIP84 profile')
    return HARD + 84, HARD, HARD + account, change, index


def script_for(node):
    digest = hashlib.sha256(public_key(node[0])).digest()
    return b'\x00\x14' + hashlib.new('ripemd160', digest).digest()


def derive(seed, locators, mac, share_prefixes):
    require(len(locators) > 0, 'empty enrollment batch')
    cache = {}
    scripts = []
    for locator in locators:
        path = path_for(locator)
        if not share_prefixes:
            cache.clear()
        if () not in cache:
            cache[()] = master(seed, mac)
        for depth, number in enumerate(path, start=1):
            prefix = path[:depth]
            if prefix not in cache:
                cache[prefix] = child(cache[prefix[:-1]], number, mac)
        scripts.append(script_for(cache[path]))
    return scripts


def native_hmac(key, message):
    return hmac.digest(key, message, 'sha512')


def expected_scripts(seed, locators):
    return derive(seed, locators, native_hmac, False)


def matches(seed, locators, enrollment):
    derived = expected_scripts(seed, locators)
    return derived == enrollment


def vector_check():
    mnemonic = ' '.join(['abandon'] * 11 + ['about'])
    seed = hashlib.pbkdf2_hmac('sha512', mnemonic.encode('ascii'), b'mnemonic', 2048)
    # Decode the 32 five-bit program symbols in the published BIP84 address.
    # The fixture is a fixed literal. This is not an address input parser.
    address = 'bc1qcr8te4kr609gcawutmrza0j4xv80jy8z306fyu'
    alphabet = 'qpzry9x8gf2tvdw0s3jn54khce6mua7l'
    symbols = address[4:-6]
    require(len(symbols) == 32, 'bad reference address fixture')
    program = 0
    for symbol in symbols:
        program = (program << 5) | alphabet.index(symbol)
    expected = b'\x00\x14' + program.to_bytes(20, 'big')
    mac = CountedHmac(True)
    require(derive(seed, [(0, 0, 0)], mac, True) == [expected], 'BIP84 vector mismatch')
    require(public_key(1) == b'\x02' + GX.to_bytes(32, 'big'), 'generator vector')
    require(public_key(N - 1) == b'\x03' + GX.to_bytes(32, 'big'), 'negated generator vector')


def check_invalid_child():
    for left in (N, N - 1):
        def invalid_mac(key, message):
            return left.to_bytes(32, 'big') + bytes(32)
        try:
            child((1, bytes(32)), HARD, invalid_mac)
        except ValueError as error:
            require(str(error) == 'invalid child at the enrolled index', 'wrong failure')
        else:
            raise AssertionError('silently accepted or skipped invalid child')


def test_panel(seed, count, layout):
    locators = ([(0, 0, i) for i in range(count)] if layout == 'shared_account'
                else [(i, 0, 0) for i in range(count)])
    enrollment = expected_scripts(seed, locators)
    require(len(set(enrollment)) == count, 'duplicate fixture output')
    records = {}
    for mode in MODES:
        mac = CountedHmac(mode == MODES[2])
        result = derive(seed, locators, mac, mode != MODES[0])
        require(result == enrollment, 'derived scripts differ from enrolled scripts')
        counts = dict(mac.counts)
        counts['total_compressions'] = counts['pad_compressions'] + counts['payload_compressions']
        records[mode] = counts
    paths = [path_for(row) for row in locators]
    nodes = {path[:depth] for path in paths for depth in range(len(path) + 1)}
    parents = {node[:-1] for node in nodes if node}
    # Independent structural check. The master label contributes one pad pair.
    expected_calls = [sum(len(path) + 1 for path in paths), len(nodes), len(nodes)]
    expected_pad_pairs = [expected_calls[0], len(nodes), 1 + len(parents)]
    for mode, calls, pairs in zip(MODES, expected_calls, expected_pad_pairs):
        row = records[mode]
        require(row['hmac_calls'] == calls and row['payload_compressions'] == 2 * calls
                and row['pad_compressions'] == 2 * pairs, 'execution disagrees with path tree')
    independent, shared, padded = [records[mode]['total_compressions'] for mode in MODES]
    if count == 1:
        require(independent == shared == padded, 'singleton must have equal work')
    else:
        require(independent > shared > padded, 'expected strict work reductions')
    return {'deposits': count, 'layout': layout, 'schedules': records,
            'saved_by_sharing_prefixes': independent - shared,
            'additional_saving_from_pad_reuse': shared - padded}


def negative_controls(seed):
    locators = [(0, 0, 0), (0, 1, 3)]
    scripts = expected_scripts(seed, locators)
    changed = scripts[1][:-1] + bytes([scripts[1][-1] ^ 1])
    cases = {
        'other_seed': (bytes([seed[0] ^ 1]) + seed[1:], locators, scripts),
        'other_account': (seed, [(1, 0, 0), locators[1]], scripts),
        'other_branch': (seed, [locators[0], (0, 0, 3)], scripts),
        'other_index': (seed, [locators[0], (0, 1, 4)], scripts),
        'swapped_enrollments': (seed, locators, scripts[::-1]),
        'changed_program': (seed, locators, [scripts[0], changed]),
        'missing_enrollment': (seed, locators, scripts[:1]),
    }
    require(matches(seed, locators, scripts), 'positive relation failed')
    for label, args in cases.items():
        require(not matches(*args), 'unexpected acceptance of ' + label)
    return list(cases)


def main():
    vector_check()
    check_invalid_child()
    seed = hashlib.sha512(b'Sitoshi/SR-1/BIP84/public-batch-fixture/v1').digest()
    negatives = negative_controls(seed)
    panels = [test_panel(seed, n, layout) for n in (1, 16, 64)
              for layout in ('shared_account', 'distinct_accounts')]
    print(json.dumps({'status': 'verified', 'reference_vector': 'BIP84 first receiving script',
                      'panels': panels, 'rejected_enrollment_changes': negatives,
                      'scope': 'Cleartext seed-to-script evaluation on synthetic enrollments. Counts cover instrumented BIP32 SHA-512 compression only. Native cross-checks, mnemonic processing, elliptic-curve work and script hashing are excluded. Full recovery proof bytes, privacy, CPU release ratio and chainstate binding remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
