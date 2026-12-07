"""Audit independent, byte-aligned radix-5 chunks for imported ML-DSA-44 keys.

The chunk schedule is fixed by the format and costs no per-key metadata. Each
chunk directly encodes an unrestricted base-5 tuple in a fixed-width unsigned
integer. Bounds apply to this model. This is a coefficient codec experiment.
The stored objects contain secret material; only aggregate counts are printed.
"""
import json
from fractions import Fraction

import oqs


DIGITS = 2048
SECTION_BYTES = 768
SECTION_OFFSET = 128  # rho[32], K[32], tr[64], then packed s1 and s2


def require(condition, message):
    if not condition:
        raise ValueError(message)


def byte_width(digits):
    return ((5 ** digits - 1).bit_length() + 7) // 8


def optimal_chunks(word_bits):
    # An injective direct index for d digits needs exactly ceil(log_256(5**d)) bytes.
    widths = []
    d = 1
    while 5 ** d <= 1 << word_bits:
        widths.append((d, byte_width(d)))
        d += 1
    # Every legal encoding has a last chunk. Removing it gives a smaller
    # instance. Break equal-byte ties by the number of chunks.
    best = [(0, 0)]
    last = [0]
    for count in range(1, DIGITS + 1):
        options = ((best[count - d][0] + size, best[count - d][1] + 1, d)
                   for d, size in widths if d <= count)
        size, chunks, chosen = min(options)
        best.append((size, chunks))
        last.append(chosen)
    schedule = []
    remaining = DIGITS
    while remaining:
        d = last[remaining]
        schedule.append(d)
        remaining -= d
    schedule.reverse()
    # Independent certificate. Every chunk pays at least the minimum rational
    # byte cost per digit. A schedule attaining its rounded bound proves optimality.
    lower = DIGITS * min(Fraction(size, d) for d, size in widths)
    lower_bytes = -(-lower.numerator // lower.denominator)
    require(sum(schedule) == DIGITS, 'schedule coverage')
    require(sum(map(byte_width, schedule)) == best[-1][0] == lower_bytes,
            'independent lower bound and exhibited schedule disagree')
    return schedule, lower_bytes


def unpack_standard(section):
    require(len(section) == SECTION_BYTES, 'standard coefficient section length')
    digits = []
    for offset in range(0, len(section), 3):
        word = int.from_bytes(section[offset:offset + 3], 'little')
        digits.extend((word >> shift) & 7 for shift in range(0, 24, 3))
    require(len(digits) == DIGITS and max(digits) <= 4, 'standard eta encoding')
    return digits


def pack_standard(digits):
    require(len(digits) == DIGITS and all(0 <= d <= 4 for d in digits),
            'decoded coefficient range')
    section = bytearray()
    for start in range(0, DIGITS, 8):
        word = sum(d << (3 * i) for i, d in enumerate(digits[start:start + 8]))
        section.extend(word.to_bytes(3, 'little'))
    return bytes(section)


def encode(digits, schedule, word_bits):
    require(len(digits) == sum(schedule), 'digit count')
    out = bytearray()
    offset = 0
    for width in schedule:
        value = 0
        for digit in digits[offset:offset + width]:
            require(0 <= digit <= 4, 'coefficient outside alphabet')
            value = 5 * value + digit
        require(value.bit_length() <= word_bits, 'encoder exceeded word')
        out.extend(value.to_bytes(byte_width(width), 'little'))
        offset += width
    return bytes(out)


def decode(payload, schedule, word_bits):
    require(len(payload) == sum(map(byte_width, schedule)), 'payload length')
    result = []
    offset = 0
    for width in schedule:
        size = byte_width(width)
        value = int.from_bytes(payload[offset:offset + size], 'little')
        require(value.bit_length() <= word_bits, 'decoder exceeded word')
        digits = [0] * width
        for i in reversed(range(width)):
            value, digits[i] = divmod(value, 5)
        require(value == 0, 'unused chunk code')
        result.extend(digits)
        offset += size
    return result


def expect_rejection(payload, schedule, bits):
    try:
        decode(payload, schedule, bits)
    except ValueError:
        return
    raise AssertionError('decoder accepted invalid record')


def check_boundaries(schedule, bits):
    for digit in (0, 4):
        original = [digit] * DIGITS
        encoded = encode(original, schedule, bits)
        require(decode(encoded, schedule, bits) == original, 'endpoint round trip')
    expect_rejection(encoded[:-1], schedule, bits)
    expect_rejection(encoded + bytes(1), schedule, bits)
    # Test the first unused index in every chunk position independently.
    offset = 0
    for width in schedule:
        size = byte_width(width)
        altered = bytearray(encoded)
        altered[offset:offset + size] = (5 ** width).to_bytes(size, 'little')
        expect_rejection(bytes(altered), schedule, bits)
        offset += size


def main():
    whole_rank_bytes = byte_width(DIGITS)
    require(64 + whole_rank_bytes == 659, 'T2672 payload accounting')
    profiles = {}
    for bits in (32, 64):
        schedule, minimum = optimal_chunks(bits)
        check_boundaries(schedule, bits)
        profiles[bits] = (schedule, minimum)
    keys = 16
    for _ in range(keys):
        with oqs.Signature('ML-DSA-44') as signer:
            signer.generate_keypair()
            secret = signer.export_secret_key()
            require(len(secret) == 2560, 'unexpected liboqs secret layout')
            original = secret[SECTION_OFFSET:SECTION_OFFSET + SECTION_BYTES]
            digits = unpack_standard(original)
            for bits, (schedule, minimum) in profiles.items():
                encoded = encode(digits, schedule, bits)
                require(len(encoded) == minimum, 'encoded byte cost')
                restored = pack_standard(decode(encoded, schedule, bits))
                require(restored == original, 'liboqs coefficient bytes changed')
    rows = []
    for bits, (schedule, minimum) in profiles.items():
        rows.append({'unsigned_word_bits': bits, 'chunks': len(schedule),
                     'chunk_width_histogram': {d: schedule.count(d) for d in sorted(set(schedule))},
                     'proven_minimum_coefficient_bytes': minimum,
                     'extra_bytes_over_single_rank': minimum - whole_rank_bytes,
                     'record_bytes_with_T2672_framing': 64 + minimum + 1 + 32})
    print(json.dumps({'status': 'passed', 'liboqs_keys': keys,
                      'coefficient_bytes_checked_per_key_per_profile': SECTION_BYTES,
                      'profiles': rows,
                      'scope': 'Exact size and coefficient round trips for fixed independent chunks. Record sizes include T2672 framing by arithmetic. Full-key recovery, authentication, device RAM and timing were outside this test.'}))


if __name__ == '__main__':
    main()
