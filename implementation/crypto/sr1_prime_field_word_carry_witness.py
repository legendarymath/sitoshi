"""SIT-BIP-0501 experiment: an odd-prime, degree-three BIP-32 master-HMAC relation.

The prover supplies private bits for seed words, expanded schedule words, new
round registers, the inner digest and small overflow quotients. Public final
registers replace the last four pairs of outer round outputs. The checker
uses integer lifts of field expressions and tests every residual modulo P.
The packed trace contains the seed. It is a private prover input, never a
recovery message. This experiment implements no commitment or proof system.
"""
import hashlib
import hmac
import json
import math
import struct
import time
from collections import Counter


P = (1 << 255) - 19
BASE = 1 << 64
MASK = BASE - 1
KEY = b'Bitcoin seed'
TAIL = [1 << 63] + [0] * 6 + [192 * 8]
BIG_A = (28, 34, 39)
BIG_E = (14, 18, 41)
SMALL_0 = (1, 8, 7)
SMALL_1 = (19, 61, 6)


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


primes = [n for n in range(2, 410) if all(n % d for d in range(2, math.isqrt(n) + 1))]
K = [cube_root(n << 192) & MASK for n in primes[:80]]
IV = [math.isqrt(n << 128) & MASK for n in primes[:8]]


def words(data):
    return list(struct.unpack('>' + 'Q' * (len(data) // 8), data))


def rotate(x, k):
    return ((x >> k) | (x << (64 - k))) & MASK


def sigma(x, shifts, small=False):
    r, s, t = shifts
    return rotate(x, r) ^ rotate(x, s) ^ ((x >> t) if small else rotate(x, t))


def bits(x, width=64):
    return tuple((x >> i) & 1 for i in range(width))


def number(seq):
    return sum(x << i for i, x in enumerate(seq))


def compress(initial, block, emit=None, public_end=False):
    schedule = list(block)
    for t in range(16, 80):
        total = (schedule[t - 16] + sigma(schedule[t - 15], SMALL_0, True)
                 + schedule[t - 7] + sigma(schedule[t - 2], SMALL_1, True))
        schedule.append(total & MASK)
        if emit is not None:
            emit(total & MASK, 64)
            emit(total >> 64, 2)
    state = list(initial)
    for t, w in enumerate(schedule):
        a, b, c, d, e, f, g, h = state
        common = h + sigma(e, BIG_E) + ((e & f) ^ (~e & g)) + K[t] + w
        new_a = common + sigma(a, BIG_A) + ((a & b) ^ (a & c) ^ (b & c))
        new_e = common + d
        if emit is not None:
            for total in (new_a, new_e):
                if not public_end or t < 76:
                    emit(total & MASK, 64)
                emit(total >> 64, 3)
        state = [new_a & MASK, a, b, c, new_e & MASK, e, f, g]
    totals = [x + y for x, y in zip(initial, state)]
    if emit is not None and not public_end:
        for x in totals:
            emit(x & MASK, 64)
            emit(x >> 64, 1)
    return [x & MASK for x in totals]


def pad_state(byte):
    padded_key = KEY.ljust(128, bytes(1))
    return compress(IV, words(bytes(x ^ byte for x in padded_key)))


INNER = pad_state(0x36)
OUTER = pad_state(0x5c)


def build(seed):
    if len(seed) != 64:
        raise ValueError('seed length')
    trace = []

    def emit(x, width):
        if not 0 <= x < (1 << width):
            raise AssertionError('overflow quotient outside field layout')
        trace.extend(bits(x, width))

    seed_words = words(seed)
    for x in seed_words:
        emit(x, 64)
    inner = compress(INNER, seed_words + TAIL, emit)
    outer = compress(OUTER, inner + TAIL, emit, public_end=True)
    packet = bytearray((len(trace) + 7) // 8)
    for i, x in enumerate(trace):
        packet[i // 8] |= x << (i % 8)
    return bytes(packet), len(trace), struct.pack('>8Q', *outer)


class Invalid(ValueError):
    pass


class Checker:
    def __init__(self, coordinates):
        self.coordinates = coordinates
        self.pos = 0
        self.rows = Counter()

    def equation(self, kind, residual):
        self.rows[kind] += 1
        if residual % P:
            raise Invalid(kind)

    def take(self, width):
        end = self.pos + width
        if end > len(self.coordinates):
            raise Invalid('short witness')
        part = self.coordinates[self.pos:end]
        self.pos = end
        for x in part:
            self.equation('boolean', x * (x - 1))
        return part


def xor3(x, y, z):
    xy = x + y - 2 * x * y
    return xy + z - 2 * xy * z


def field_sigma(word, offsets, small=False):
    r, s, t = offsets
    return number(xor3(word[(i + r) % 64], word[(i + s) % 64],
                       0 if small and i + t >= 64 else word[(i + t) % 64])
                  for i in range(64))


def choose(x, y, z):
    return number(c + a * (b - c) for a, b, c in zip(x, y, z))


def majority(x, y, z):
    return number(a * b + c * (a + b - 2 * a * b) for a, b, c in zip(x, y, z))


def check_block(check, initial, input_words, digest=None):
    schedule = list(input_words) + [bits(x) for x in TAIL]
    for t in range(16, 80):
        expected = (field_sigma(schedule[t - 2], SMALL_1, True) + number(schedule[t - 7])
                    + field_sigma(schedule[t - 15], SMALL_0, True) + number(schedule[t - 16]))
        word = check.take(64)
        quotient = number(check.take(2))
        check.equation('schedule', expected - number(word) - BASE * quotient)
        schedule.append(word)
    state = [bits(x) for x in initial]
    # The final registers are (a79,a78,a77,a76,e79,e78,e77,e76).
    # Subtraction modulo 2^64 here uses only the public statement and constants.
    end = None if digest is None else [bits((x - y) & MASK) for x, y in zip(words(digest), initial)]
    for t, word in enumerate(schedule):
        a, b, c, d, e, f, g, h = state
        shared = number(h) + field_sigma(e, BIG_E) + choose(e, f, g) + K[t] + number(word)
        expected = (shared + field_sigma(a, BIG_A) + majority(a, b, c), shared + number(d))
        new = []
        for group, value in enumerate(expected):
            out = end[4 * group + 79 - t] if end is not None and t >= 76 else check.take(64)
            quotient = number(check.take(3))
            check.equation('round_a' if group == 0 else 'round_e', value - number(out) - BASE * quotient)
            new.append(out)
        state = [new[0], a, b, c, new[1], e, f, g]
    if end is not None:
        return None
    inner_digest = []
    for before, after in zip(initial, state):
        word = check.take(64)
        quotient = number(check.take(1))
        check.equation('inner_feedforward', before + number(after) - number(word) - BASE * quotient)
        inner_digest.append(word)
    return inner_digest


def check_coordinates(coords, digest):
    if len(digest) != 64:
        raise Invalid('digest length')
    check = Checker(coords)
    seed = [check.take(64) for _ in range(8)]
    inner = check_block(check, INNER, seed)
    check_block(check, OUTER, inner, digest)
    if check.pos != len(coords):
        raise Invalid('trailing coordinates')
    return check.rows


def unpack(packet):
    return [bit for byte in packet for bit in bits(byte, 8)]


def flip(data, index):
    changed = bytearray(data)
    changed[index // 8] ^= 1 << (index % 8)
    return bytes(changed)


def must_reject(coords, digest):
    try:
        check_coordinates(coords, digest)
    except Invalid as exc:
        return str(exc)
    raise AssertionError('accepted altered fixture')


def main():
    assert len(K) == 80 and K[-1] == 0x6c44198c4a475817
    # On Boolean inputs, each lifted word equation has absolute residual below
    # 8 * BASE. Field equality therefore implies the required integer equality.
    assert 8 * BASE < P
    seeds = [bytes(64), bytes([255]) * 64, bytes(range(64)), bytes(reversed(range(64)))]
    seeds += [hashlib.shake_256(b'SR1 word carry fixture' + bytes([i])).digest(64) for i in range(4)]
    checks_ns = []
    for seed in seeds:
        reference = hmac.digest(KEY, seed, 'sha512')
        packet, bit_count, claimed = build(seed)
        assert claimed == reference and bit_count == 8 * len(packet)
        start = time.thread_time_ns()
        rows = check_coordinates(unpack(packet), reference)
        checks_ns.append(time.thread_time_ns() - start)
        assert rows == Counter(boolean=bit_count, schedule=128, round_a=160,
                               round_e=160, inner_feedforward=8)
    # Exercise both compressions and both kinds of outer public boundary.
    inner_schedule = 512
    inner_rounds = inner_schedule + 64 * 66
    inner_digest = inner_rounds + 80 * 134
    outer_schedule = inner_digest + 8 * 65
    outer_rounds = outer_schedule + 64 * 66
    outer_public_rounds = outer_rounds + 76 * 134
    assert bit_count == outer_public_rounds + 4 * 6
    index = {'seed': 0, 'inner_schedule_word': inner_schedule, 'inner_schedule_carry': inner_schedule + 64,
             'inner_a_carry': inner_rounds + 64, 'inner_e_word': inner_rounds + 67,
             'inner_digest': inner_digest, 'inner_feedforward_carry': inner_digest + 64,
             'outer_schedule': outer_schedule, 'outer_round': outer_rounds,
             'public_a_carry': outer_public_rounds, 'public_e_carry': bit_count - 1}
    controls = {name: must_reject(unpack(flip(packet, i)), reference) for name, i in index.items()}
    coords = unpack(packet)
    for i in range(8):
        controls['public_digest_word_' + str(i)] = must_reject(coords, flip(reference, 64 * i))
    controls['short'] = must_reject(unpack(packet[:-1]), reference)
    controls['trailing'] = must_reject(unpack(packet + bytes(1)), reference)
    controls['nonboolean_field_coordinate'] = must_reject([P - 1] + coords[1:], reference)
    print(json.dumps({'status': 'PASS', 'hmac_vectors': len(seeds), 'private_witness_bits': bit_count,
                      'packed_private_witness_bytes': len(packet), 'constraint_rows_by_kind': dict(rows),
                      'max_constraint_total_degree': 3, 'field_modulus': str(P),
                      'checker_thread_ns_including_unpack': checks_ns, 'rejected_controls': controls,
                      'complete_proof_bytes': None, 'quantum_soundness_bits': None,
                      'scope': 'Private trace and direct polynomial evaluation for a 64-byte seed. A prime-field backend must price its own masking, polynomial checks and openings. BIP-32 child derivation and spend binding are outside this relation.'}, sort_keys=True))


if __name__ == '__main__':
    main()
