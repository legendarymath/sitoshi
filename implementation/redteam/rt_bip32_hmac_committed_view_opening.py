"""Measure one committed opening of a three-party BIP-32 master HMAC circuit.

Public synthetic fixture only. All challenge choices are exercised against the
same commitments in memory. This is a component encoding test, with no
Fiat-Shamir transform, soundness amplification, scalar check or SR-1 wrapper.
"""
import hashlib
import hmac
import json
import math
import struct


MASK = (1 << 64) - 1
DOMAIN = b'Sitoshi/redteam/HMAC-opening/v1/'
KEY = b'Bitcoin seed'
# Two secret compression blocks. Each expands 64 words with three additions,
# runs 80 rounds with seven additions and two 64-bit ANDs, and adds eight
# feed-forward words. A modulo-2^64 ripple addition needs 63 carry bits.
LOG_BITS = 2 * ((64 * 3 + 80 * 7 + 8) * 63 + 80 * 2 * 64)
LOG_BYTES = (LOG_BITS + 7) // 8


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(label, data):
    return hashlib.sha256(DOMAIN + label + b'\x00' + data).digest()


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


primes = []
p = 2
while len(primes) < 80:
    if all(p % q for q in primes if q * q <= p):
        primes.append(p)
    p += 1
IV = [math.isqrt(p << 128) & MASK for p in primes[:8]]
K = [cube_root(p << 192) & MASK for p in primes]


class BitWriter:
    def __init__(self):
        self.data = bytearray()
        self.pending = self.width = self.count = 0

    def put(self, value, bits):
        self.pending |= value << self.width
        self.width += bits
        self.count += bits
        whole = self.width // 8
        if whole:
            low = self.pending & ((1 << (8 * whole)) - 1)
            self.data.extend(low.to_bytes(whole, 'little'))
            self.pending >>= 8 * whole
            self.width -= 8 * whole

    def finish(self):
        require(self.count == LOG_BITS, 'unexpected circuit gate count')
        return bytes(self.data) + (bytes([self.pending]) if self.width else b'')


class BitReader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, width):
        end = self.pos + width
        require(end <= LOG_BITS, 'read past circuit log')
        raw = self.data[self.pos // 8:(end + 7) // 8]
        value = (int.from_bytes(raw, 'little') >> (self.pos % 8)) & ((1 << width) - 1)
        self.pos = end
        return value


def xor(a, b):
    return tuple(x ^ y for x, y in zip(a, b))


def rotate(a, n):
    return tuple((x >> n) | ((x << (64 - n)) & MASK) for x in a)


def sigma(a, p, q, r, shift=False):
    last = tuple(x >> r for x in a) if shift else rotate(a, r)
    return xor(xor(rotate(a, p), rotate(a, q)), last)


class Circuit:
    def __init__(self, seeds=(), neighbor=None):
        self.n = len(seeds) or 1
        require((self.n, neighbor is not None) in ((1, False), (3, False), (2, True)), 'bad party configuration')
        self.masks = [BitReader(hashlib.shake_256(DOMAIN + b'tape/' + s).digest(LOG_BYTES)) for s in seeds]
        self.logs = [BitWriter() for _ in seeds]
        self.neighbor = BitReader(neighbor) if neighbor is not None else None

    def public(self, value):
        # Replicating a constant in three XOR shares reconstructs that constant.
        return (value,) * self.n

    def both(self, a, b, width):
        if self.n == 1:
            return (a[0] & b[0],)
        r = [t.take(width) for t in self.masks]
        result = []
        for i in range(3 if self.n == 3 else 1):
            j = (i + 1) % self.n
            result.append((a[i] & b[i]) ^ (a[i] & b[j]) ^ (a[j] & b[i]) ^ r[i] ^ r[j])
        if self.neighbor is not None:
            result.append(self.neighbor.take(width))
        for log, value in zip(self.logs, result):
            log.put(value, width)
        return tuple(result)

    def add(self, a, b):
        if self.n == 1:
            return ((a[0] + b[0]) & MASK,)
        different = xor(a, b)
        result = list(different)
        carry = self.public(0)
        for bit in range(63):
            x = tuple((v >> bit) & 1 for v in a)
            d = tuple((v >> bit) & 1 for v in different)
            carry = xor(x, self.both(d, xor(x, carry), 1))
            for i, v in enumerate(carry):
                result[i] ^= v << (bit + 1)
        return tuple(result)


def compress(c, state, block):
    words = list(block)
    for t in range(16, 80):
        x = sigma(words[t - 15], 1, 8, 7, True)
        y = sigma(words[t - 2], 19, 61, 6, True)
        words.append(c.add(c.add(words[t - 16], x), c.add(words[t - 7], y)))
    a, b, cc, d, e, f, g, h = state
    for k, word in zip(K, words):
        choice = xor(g, c.both(e, xor(f, g), 64))
        majority = xor(a, c.both(xor(a, b), xor(a, cc), 64))
        t1 = c.add(c.add(h, sigma(e, 14, 18, 41)), c.add(choice, c.add(c.public(k), word)))
        t2 = c.add(sigma(a, 28, 34, 39), majority)
        a, b, cc, d, e, f, g, h = c.add(t1, t2), a, b, cc, c.add(d, t1), e, f, g
    return [c.add(x, y) for x, y in zip(state, (a, b, cc, d, e, f, g, h))]


def pad_state(byte):
    c = Circuit()
    pad = bytes(v ^ byte for v in KEY.ljust(128, b'\x00'))
    state = compress(c, [c.public(v) for v in IV], [c.public(v) for v in struct.unpack('>16Q', pad)])
    return [v[0] for v in state]


MIDSTATES = [pad_state(v) for v in (0x36, 0x5c)]


def evaluate(c, shares):
    words = list(zip(*(struct.unpack('>8Q', s) for s in shares)))
    suffix = [c.public(v) for v in [1 << 63, 0, 0, 0, 0, 0, 0, 192 * 8]]
    for state in MIDSTATES:
        words = compress(c, [c.public(v) for v in state], words + suffix)
    return [struct.pack('>8Q', *row) for row in zip(*words)]


def join_shares(parts):
    return bytes(a ^ b ^ c for a, b, c in zip(*parts))


def view_commit(i, seed, share, log, output):
    return digest(b'view', bytes([i]) + seed + share + log + output)


def verify(raw, target, root, challenge):
    require(len(raw) >= 6 and raw[:4] == b'HOV1', 'opening header')
    mode, index = raw[4:6]
    require(mode in (0, 1) and index == challenge and index < 3, 'challenge or format')
    require(len(raw) == 6 + 288 + 192 + (2 - mode) * LOG_BYTES, 'opening length')
    header = raw[6:294]
    require(digest(b'root', target + header) == root, 'precommitted root')
    commits = [header[32*i:32*i+32] for i in range(3)]
    outputs = [header[96+64*i:160+64*i] for i in range(3)]
    require(join_shares(outputs) == target, 'public HMAC output')
    seeds = [raw[294:326], raw[326:358]]
    shares = [raw[358:422], raw[422:486]]
    neighbor = raw[-LOG_BYTES:]
    replay = Circuit(seeds, neighbor)
    calculated = evaluate(replay, shares)
    logs = [log.finish() for log in replay.logs]
    if mode == 0:
        require(raw[486:486+LOG_BYTES] == logs[0], 'explicit first log')
    require(neighbor == logs[1], 'noncanonical neighbor log')
    for k in range(2):
        party = (index + k) % 3
        require(calculated[k] == outputs[party], 'opened output')
        require(view_commit(party, seeds[k], shares[k], logs[k], calculated[k]) == commits[party], 'opened commitment')


def must_reject(raw, target, root, challenge):
    try:
        verify(raw, target, root, challenge)
    except ValueError:
        return
    raise AssertionError('changed opening accepted')


def main():
    master = hashlib.sha512(DOMAIN + b'public synthetic master seed').digest()
    target = hmac.digest(KEY, master, 'sha512')
    shares = [hashlib.sha512(DOMAIN + bytes([i])).digest() for i in range(2)]
    shares.append(join_shares([master, *shares]))
    seeds = [digest(b'fixture randomness', bytes([i])) for i in range(3)]
    prover = Circuit(seeds)
    outputs = evaluate(prover, shares)
    require(join_shares(outputs) == target, 'stdlib HMAC mismatch')
    logs = [log.finish() for log in prover.logs]
    commits = [view_commit(i, seeds[i], shares[i], logs[i], outputs[i]) for i in range(3)]
    header = b''.join(commits + outputs)
    root = digest(b'root', target + header)
    rows = []
    for i in range(3):
        j = (i + 1) % 3
        body = header + seeds[i] + seeds[j] + shares[i] + shares[j]
        explicit = b'HOV1' + bytes([0, i]) + body + logs[i] + logs[j]
        compact = b'HOV1' + bytes([1, i]) + body + logs[j]
        verify(explicit, target, root, i)
        verify(compact, target, root, i)
        require(len(explicit) - len(compact) == LOG_BYTES, 'serialized saving')
        changed = bytearray(compact)
        changed[486 + LOG_BYTES // 2] ^= 1
        must_reject(bytes(changed), target, root, i)
        must_reject(compact, target, root, j)
        must_reject(compact + b'\x00', target, root, i)
        rows.append({'challenge': i, 'two_log_opening_B': len(explicit), 'one_log_opening_B': len(compact), 'omitted_B': len(explicit) - len(compact)})
    print(json.dumps({'status': 'verified', 'openings': rows, 'rejected_changes': 3 * len(rows), 'external_root_B': len(root), 'public_digest_B': len(target), 'scope': 'One challenge for one fixed-length HMAC. Each opening includes the commitment vector and all output shares. The public digest and prechallenge root are supplied separately. The two-log baseline is local to this test. Full SR-1 proof size and security are unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
