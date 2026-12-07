"""SIT-BIP-0501 experimental arithmetic annex for the masked BIP84 response.

Given effective public coefficients a[i], private canonical scalars x[i], a
private mask r and the public response z, prove the integer identity

    r + sum(a[i] * x[i]) = z + k * ORDER.

The outer verifier must derive the effective coefficients from the complete
parent protocol transcript. If the response uses an outer public multiplier,
fold it into each coefficient modulo ORDER before limb splitting. The outer
proof must constrain x[i] to the derived keys in the correct order, constrain
r to the protocol's mask relation, and bind z to the public curve check. This
annex supplies only the arithmetic equality. It changes no Bitcoin wire field.

All scalar operands have 16 unsigned radix-65536 limbs, with a separate
canonical range check against ORDER. The quotient is an unsigned integer.
Its byte width follows from the public term count. Range-check every quotient
limb including the partial high limb. Carries are signed bounded integers in
the proof field, with zero endpoints. A circuit must enforce each range check.
The record below is a private diagnostic encoding. Publishing it could reveal
secret-derived information. The test uses only deterministic synthetic keys.
"""

import hashlib
import json
import struct


ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
FIELD = (1 << 64) - (1 << 32) + 1
BASE = 1 << 16
MASK = BASE - 1
LIMBS = 16
COLUMNS = 32
MAX_TERMS = 258
CARRY_LIMIT = 1 << 30
CARRY_RECORD = struct.Struct('<31i')


def limbs(value, width):
    return [(value >> (16 * index)) & MASK for index in range(width)]


def quotient_width(count):
    maximum = ((ORDER - 1) + count * (ORDER - 1) ** 2) // ORDER
    return (maximum.bit_length() + 7) // 8


def valid_statement(mask, response, coefficients, secrets):
    return (1 <= len(coefficients) <= MAX_TERMS
            and len(coefficients) == len(secrets)
            and all(0 <= value < ORDER for value in (mask, response))
            and all(0 <= value < ORDER for value in coefficients)
            and all(0 <= value < ORDER for value in secrets))


def add_product(columns, left, right, sign):
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            columns[i + j] += sign * a * b


def make_record(mask, coefficients, secrets):
    if not valid_statement(mask, 0, coefficients, secrets):
        raise ValueError('noncanonical statement')
    total = mask + sum(a * x for a, x in zip(coefficients, secrets))
    quotient, response = divmod(total, ORDER)
    columns = [0] * COLUMNS
    for index, (r, z) in enumerate(zip(limbs(mask, LIMBS), limbs(response, LIMBS))):
        columns[index] = r - z
    for a, x in zip(coefficients, secrets):
        add_product(columns, limbs(a, LIMBS), limbs(x, LIMBS), 1)
    add_product(columns, limbs(quotient, 17), limbs(ORDER, LIMBS), -1)
    carries = []
    carry = 0
    for value in columns:
        carry, remainder = divmod(value + carry, BASE)
        if remainder or abs(carry) > CARRY_LIMIT:
            raise ArithmeticError('invalid honest carry')
        carries.append(carry)
    if carries[-1] != 0:
        raise ArithmeticError('terminal carry')
    width = quotient_width(len(secrets))
    return response, quotient.to_bytes(width, 'little') + CARRY_RECORD.pack(*carries[:-1])


def verify_record(mask, response, coefficients, secrets, encoded):
    if not valid_statement(mask, response, coefficients, secrets):
        return False
    width = quotient_width(len(secrets))
    if len(encoded) != width + CARRY_RECORD.size:
        return False
    quotient = int.from_bytes(encoded[:width], 'little')
    carries = (0,) + CARRY_RECORD.unpack(encoded[width:]) + (0,)
    if any(abs(carry) > CARRY_LIMIT for carry in carries):
        return False
    q_digits = limbs(ORDER, LIMBS)
    k_digits = limbs(quotient, 17)
    mask_digits = limbs(mask, LIMBS)
    response_digits = limbs(response, LIMBS)
    pairs = [(limbs(a, LIMBS), limbs(x, LIMBS)) for a, x in zip(coefficients, secrets)]
    # Read diagonals directly, independently of the writer's column accumulator.
    for col in range(COLUMNS):
        residual = carries[col] - BASE * carries[col + 1]
        if col < LIMBS:
            residual += mask_digits[col] - response_digits[col]
        for i in range(max(0, col - LIMBS + 1), min(col + 1, LIMBS)):
            j = col - i
            residual += sum(a[i] * x[j] for a, x in pairs)
        for j, q_digit in enumerate(q_digits):
            if 0 <= col - j < len(k_digits):
                residual -= q_digit * k_digits[col - j]
        if residual % FIELD:
            return False
    return True


def check_field_lift():
    # Each data product and the quotient product contribute at most 16 digit
    # products per column. This also covers malicious full-width quotients.
    column_bound = (MAX_TERMS + 1) * LIMBS * MASK ** 2 + MASK
    residual_bound = column_bound + (BASE + 1) * CARRY_LIMIT
    assert quotient_width(MAX_TERMS) <= 34
    assert residual_bound < FIELD
    assert column_bound + CARRY_LIMIT <= BASE * CARRY_LIMIT
    # Field equality now implies integer equality per column. Multiplying the
    # columns by BASE**col and summing cancels all internal carries exactly.
    return residual_bound


def fixture_scalar(role, index):
    label = f'SIT-BIP-0501/single-quotient/fixture/{role}/{index}'.encode('ascii')
    return int.from_bytes(hashlib.sha512(label).digest(), 'big') % ORDER


def run_panel(deposits):
    count = deposits + 2
    coefficients = [fixture_scalar('weight', i) for i in range(count)]
    secrets = [fixture_scalar('secret', i) for i in range(count)]
    mask = fixture_scalar('mask', count)
    response, batch = make_record(mask, coefficients, secrets)
    assert verify_record(mask, response, coefficients, secrets, batch)
    acc = mask
    separate_bytes = 0
    for a, x in zip(coefficients, secrets):
        next_acc, record = make_record(acc, [a], [x])
        assert verify_record(acc, next_acc, [a], [x], record)
        separate_bytes += len(record)
        acc = next_acc
    assert acc == response
    assert not verify_record(mask, (response + 1) % ORDER, coefficients, secrets, batch)
    altered_coefficients = coefficients.copy()
    altered_coefficients[-1] = (altered_coefficients[-1] + 1) % ORDER
    assert secrets[-1] != 0
    assert not verify_record(mask, response, altered_coefficients, secrets, batch)
    return {'spending_keys': deposits, 'total_terms': count,
            'separate_private_record_B': separate_bytes, 'shared_private_record_B': len(batch),
            'private_record_B_saved': separate_bytes - len(batch)}


def check_boundaries():
    for count in (1, MAX_TERMS):
        for mask, a, x in ((0, 0, 0), (ORDER - 1, ORDER - 1, ORDER - 1),
                           (ORDER - 1, 0, ORDER - 1), (1, ORDER - 1, 1)):
            weights = [a] * count
            secrets = [x] * count
            response, record = make_record(mask, weights, secrets)
            assert verify_record(mask, response, weights, secrets, record)
    weights, secrets = [ORDER - 1], [ORDER - 1]
    response, record = make_record(ORDER - 1, weights, secrets)
    def accepts(data):
        return verify_record(ORDER - 1, response, weights, secrets, data)
    assert not accepts(record[:-1]) and not accepts(record + b'\x00')
    for byte_index in range(len(record)):
        changed = bytearray(record)
        changed[byte_index] ^= 1
        assert not accepts(changed)
    width = quotient_width(1)
    for value in (-CARRY_LIMIT - 1, CARRY_LIMIT + 1):
        changed = bytearray(record)
        struct.pack_into('<i', changed, width, value)
        assert not accepts(changed)
    assert not verify_record(ORDER, response, weights, secrets, record)
    assert not verify_record(ORDER - 1, ORDER, weights, secrets, record)
    assert not verify_record(ORDER - 1, response, [ORDER], secrets, record)
    assert not verify_record(ORDER - 1, response, weights, [ORDER], record)
    return len(record)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('self-test requires enabled assertions')
    bound = check_field_lift()
    mutation_positions = check_boundaries()
    panels = [run_panel(n) for n in (1, 16, 64, 256)]
    print(json.dumps({'status': 'verified', 'max_abs_column_residual_bound': bound,
                      'field_modulus': FIELD, 'single_byte_mutation_positions': mutation_positions,
                      'panels': panels, 'scope': 'Exact scalar subrelation on synthetic data. Byte counts cover explicit private quotients and signed carries only. Both counts exclude input scalars and intermediate residues. No proof serialization, proof timing or activation result.'}))
