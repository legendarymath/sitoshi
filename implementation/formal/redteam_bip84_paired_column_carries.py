"""Check the private record for sum(w_i*x_i) = q*N + r.

Each scalar and weight is a canonical integer in [0,N). The model assumes
these ranges are already enforced. It compares two explicit witness records
for the same relation. It does not estimate serialized proof size or CPU.
"""
import json
import random

from z3 import Int, Or, Solver, unsat


N = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)
P = (1 << 64) - (1 << 32) + 1
B = 1 << 16
LIMBS = 16
COLUMNS = 32
SIGN = 1 << 31
PANELS = ((3, 157), (18, 157), (66, 157), (258, 158))


def limbs(value, count):
    assert 0 <= value < B ** count
    return [(value >> (16 * i)) & (B - 1) for i in range(count)]


def add_product(columns, left, right, sign):
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            columns[i + j] += sign * a * b


def quotient_layout(terms):
    maximum = terms * (N - 1) ** 2 // N
    width = (maximum.bit_length() + 7) // 8
    assert width <= 34
    return maximum, width


def prove_field_lift():
    # Each product contributes at most 16 digit products per column.
    # q has at most 17 limbs and N has 16, so q*N has the same bound.
    # One further digit accounts for r. The triangle bound covers both signs.
    bound = (258 + 1) * LIMBS * (B - 1) ** 2 + (B - 1)
    honest_carry_bound = (bound + B - 2) // (B - 1)
    assert honest_carry_bound < SIGN
    # If |carry_in| <= H, then |carry_out| <= H follows by induction
    # on an honest column, since H + bound <= B*H. This also covers
    # every retained even boundary when the odd boundaries are omitted.
    assert honest_carry_bound + bound <= B * honest_carry_bound
    results = []
    for span in (1, 2):
        solver = Solver()
        start, end = Int('carry_in'), Int('carry_out')
        solver.add(start >= -SIGN, start < SIGN, end >= -SIGN, end < SIGN)
        residual = start - B ** span * end
        for j in range(span):
            digit = Int('difference_' + str(j))
            solver.add(digit >= -bound, digit <= bound)
            residual += B ** j * digit
        solver.add(Or(residual >= P, residual <= -P))
        result = solver.check()
        if result != unsat:
            raise RuntimeError(f'Field-lift obligation for {span} column(s): {result}')
        results.append({'columns': span, 'wraparound': str(result)})
    return results


def differences(left, quotient, residue):
    out = left.copy()
    add_product(out, limbs(quotient, 17), limbs(N, LIMBS), -1)
    for j, digit in enumerate(limbs(residue, LIMBS)):
        out[j] -= digit
    return out


def folded(columns, offset, span):
    return sum(columns[offset + j] * B ** j for j in range(span))


def encode(left, quotient, residue, width, span):
    record = bytearray(quotient.to_bytes(width, 'little'))
    columns = differences(left, quotient, residue)
    carry = 0
    for offset in range(0, COLUMNS, span):
        carry, remainder = divmod(carry + folded(columns, offset, span), B ** span)
        assert remainder == 0 and -SIGN <= carry < SIGN
        if offset + span < COLUMNS:
            record.extend(carry.to_bytes(4, 'little', signed=True))
    assert carry == 0
    return bytes(record)


def accepts(left, terms, residue, span, record):
    maximum, width = quotient_layout(terms)
    boundaries = COLUMNS // span - 1
    if not 0 <= residue < N or len(record) != width + 4 * boundaries:
        return False
    quotient = int.from_bytes(record[:width], 'little')
    if quotient > maximum:
        return False
    columns = differences(left, quotient, residue)
    carry = 0
    for group, offset in enumerate(range(0, COLUMNS, span)):
        pos = width + 4 * group
        following = 0 if group == boundaries else int.from_bytes(record[pos:pos + 4], 'little', signed=True)
        residual = carry + folded(columns, offset, span) - B ** span * following
        if residual % P:
            return False
        carry = following
    # Multiplying each lifted equality by B**offset and summing cancels
    # every stored carry. Both endpoint carries are fixed to zero.
    return True


def check_panel(terms, previous_bytes):
    rng = random.Random(2743 + terms)
    maximum, width = quotient_layout(terms)
    fixtures = {
        'zero': [(0, 0)] * terms,
        'maximum': [(N - 1, N - 1)] * terms,
        'mixed': [(rng.randrange(N), rng.randrange(N)) for _ in range(terms)],
    }
    checked_positions = 0
    for name, pairs in fixtures.items():
        total = sum(weight * scalar for weight, scalar in pairs)
        quotient, residue = divmod(total, N)
        if name == 'maximum':
            assert quotient == maximum
        left = [0] * COLUMNS
        for weight, scalar in pairs:
            add_product(left, limbs(weight, LIMBS), limbs(scalar, LIMBS), 1)
        assert sum(digit * B ** j for j, digit in enumerate(left)) == total
        old = encode(left, quotient, residue, width, 1)
        paired = encode(left, quotient, residue, width, 2)
        assert len(old) == previous_bytes and len(old) - len(paired) == 64
        assert accepts(left, terms, residue, 1, old)
        assert accepts(left, terms, residue, 2, paired)
        # Compare the actual encodings. Paired records retain exactly the
        # old carries after columns 2,4,...,30, including their signs.
        retained = b''.join(old[width + 4*i:width + 4*i + 4] for i in range(1, 31, 2))
        assert paired == old[:width] + retained
        assert not accepts(left, terms, (residue + 1) % N, 2, paired)
        assert not accepts(left, terms, residue, 2, paired[:-1])
        assert not accepts(left, terms, residue, 2, paired + bytes(1))
        assert not accepts(left, terms, residue, 2, (maximum + 1).to_bytes(width, 'little') + paired[width:])
        for pos in range(len(paired)):
            changed = bytearray(paired)
            changed[pos] ^= 1
            assert not accepts(left, terms, residue, 2, changed)
            checked_positions += 1
    return {'terms': terms, 'spending_keys': terms - 2, 'quotient_B': width,
            'single_column_record_B': len(old), 'paired_column_record_B': len(paired),
            'fixtures': list(fixtures), 'rejected_byte_mutations': checked_positions}


if __name__ == '__main__':
    obligations = prove_field_lift()
    panels = [check_panel(terms, size) for terms, size in PANELS]
    print(json.dumps({'status': 'verified', 'field_modulus': P, 'field_lift': obligations,
                      'panels': panels, 'scope': 'Exact scalar subrelation with canonical input limbs and signed 32-bit carries. Full seed proof size, range-check cost and verification CPU are unmeasured.'}))
