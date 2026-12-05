"""Fixed-schedule privacy test for the SR-1 Booleanity quotient.

Write the masked trace as U = T + (X^n - 1)R and its quotient as
Q = (U^2 - U)/(X^n - 1). After a public coordinate translation, commit
separately to S and Q-S, with S uniform in the whole quotient degree space.
Both FRI instances use the same base query positions and independent fold
challenges. At a shared base opening the verifier checks the sum against U.

Let A and B map a quotient polynomial to the opened field values of each FRI
instance, including its terminal coefficients. For fixed Q the share view
is (AS, BQ-BS). Every linear invariant of this affine distribution comes
from a common row of A and B. If their row-space intersection consists exactly
of the shared point evaluations, the conditional distribution depends on Q
only through those evaluations. This argument allows Q to be quadratic in R.
Separately, the trace rank test checks whether a uniform R hides the entire
trace field view. Passing both tests gives a field-view simulator on that
schedule: use the all-zero Boolean trace and draw fresh uniform R and S.

No hash commitments, grinding, adaptive challenges or funded-wallet relation
are modeled. A rank excess records an inconclusive privacy certificate. All
pseudorandom inputs below are reproducible public test fixtures.
"""

import hashlib
import json
import random
import struct


P = 2013265921
GEN = 31
TERMINAL_WIDTH = 4


def evaluate(poly, x):
    result = 0
    for coefficient in reversed(poly):
        result = (result * x + coefficient) % P
    return result


def multiply(left, right):
    product = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            product[i + j] += a * b
    return [v % P for v in product]


def translate(poly, shift):
    # Horner composition with X + shift, retaining the public width.
    output = []
    for coefficient in reversed(poly):
        output = [(coefficient + shift * (output[0] if output else 0)) % P] + [
            (output[j - 1] + shift * output[j]) % P for j in range(1, len(output))
        ] + (output[-1:] if output else [])
    return output


def coset_coefficients(values, offset, root, count):
    size = len(values)
    inverse_size = pow(size, -1, P)
    return [
        evaluate(values, pow(root, -k, P)) * inverse_size * pow(offset, -k, P) % P
        for k in range(count)
    ]


def witness(n, rng):
    bits = [rng.randrange(2) for _ in range(n)]
    root = pow(GEN, (P - 1) // n, P)
    trace = coset_coefficients(bits, 1, root, n)
    assert [evaluate(trace, pow(root, j, P)) for j in range(n)] == bits
    mask = [rng.randrange(P) for _ in range(n)]
    masked = [(a - b) % P for a, b in zip(trace, mask)] + mask
    numerator = multiply(masked, masked)
    for j, coefficient in enumerate(masked):
        numerator[j] = (numerator[j] - coefficient) % P
    quotient = [0] * (len(numerator) - n)
    for j in range(len(numerator) - 1, n - 1, -1):
        quotient[j - n] = numerator[j]
        numerator[j - n] = (numerator[j - n] + numerator[j]) % P
        numerator[j] = 0
    assert not any(numerator)
    return masked, quotient


def round_count(width):
    rounds = 0
    while width > TERMINAL_WIDTH:
        rounds += 1
        width = (width + 1) // 2
    return rounds


def opened_positions(queries, size):
    half = size // 2
    pairs = {j % half for j in queries}
    return sorted(pairs | {j + half for j in pairs})


def observation_rows(width, size, queries, challenges):
    # At level l, each coefficient is a weighted sum over a block of 2^l
    # consecutive original coefficients. An odd final block is truncated.
    weights = [1]
    rows = []
    root = pow(GEN, (P - 1) // size, P)
    offset = GEN
    for beta in challenges:
        block = len(weights)
        for j in opened_positions(queries, size):
            x = offset * pow(root, j, P) % P
            powers = [1]
            for _ in range((width - 1) // block):
                powers.append(powers[-1] * x % P)
            rows.append([weights[k % block] * powers[k // block] % P for k in range(width)])
        weights += [beta * w % P for w in weights]
        size //= 2
        offset = offset * offset % P
        root = root * root % P
    block = len(weights)
    for index in range((width + block - 1) // block):
        rows.append([weights[k % block] if k // block == index else 0 for k in range(width)])
    return rows


def replay(poly, size, queries, challenges):
    # Independent evaluation-form implementation of each FRI fold.
    width = len(poly)
    root = pow(GEN, (P - 1) // size, P)
    offset = GEN
    table = [evaluate(poly, offset * pow(root, j, P) % P) for j in range(size)]
    output = []
    inv_two = (P + 1) // 2
    for beta in challenges:
        output.extend(table[j] for j in opened_positions(queries, size))
        half = size // 2
        next_table = []
        inv_x = pow(offset, -1, P)
        inv_root = pow(root, -1, P)
        for j in range(half):
            plus, minus = table[j], table[j + half]
            next_table.append(((plus + minus) + beta * inv_x * (plus - minus)) * inv_two % P)
            inv_x = inv_x * inv_root % P
        size = half
        width = (width + 1) // 2
        offset = offset * offset % P
        root = root * root % P
        table = next_table
    tail = coset_coefficients(table, offset, root, width)
    assert all(evaluate(tail, offset * pow(root, j, P) % P) == y for j, y in enumerate(table))
    return output + tail


def rank(rows):
    basis = {}
    for original in rows:
        row = original.copy()
        for i in range(len(row)):
            value = row[i]
            if value == 0:
                continue
            if i not in basis:
                inverse = pow(value, -1, P)
                basis[i] = [v * inverse % P for v in row[i:]]
                break
            pivot = basis[i]
            row[i:] = [(a - value * b) % P for a, b in zip(row[i:], pivot)]
    return len(basis)


def trace_rank_gap(rows, n, shift):
    # Column k is (X + shift)^k in the oracle coordinate system.
    columns = [[1]]
    for _ in range(1, 2 * n):
        columns.append(multiply(columns[-1], [shift, 1]))
    mask_rows = []
    joint_rows = []
    for row in rows:
        native = [sum(a * b for a, b in zip(row, col)) % P for col in columns]
        mask = [(native[n + j] - native[j]) % P for j in range(n)]
        mask_rows.append(mask)
        joint_rows.append(mask + native[:n])
    return rank(joint_rows) - rank(mask_rows)


def encode(values):
    return struct.pack('<' + 'I' * len(values), *values)


def fixture(n, query_count, schedule):
    size = 16 * n
    root = pow(GEN, (P - 1) // size, P)
    assert pow(root, size // 2, P) == P - 1
    domain = [GEN * pow(root, j, P) % P for j in range(size)]
    shift = next(a for a in range(2, 64) if all(pow((x + a) % P, n, P) != 1 for x in domain))
    label = f'sr1-split-field-v1/{n}/{schedule}/'
    queries = random.Random(label + 'queries').sample(range(size // 2), query_count)
    positions = opened_positions(queries, size)
    masked, quotient = witness(n, random.Random(label + 'fixture'))
    u = translate(masked, shift)
    q = translate(quotient, shift)
    share_rng = random.Random(label + 'shares')
    s = [share_rng.randrange(P) for _ in q]
    other = [(a - b) % P for a, b in zip(q, s)]
    matrices = []
    views = []
    for name, polynomial in [('trace', u), ('share-a', s), ('share-b', other)]:
        rng = random.Random(label + name)
        challenges = [rng.randrange(P) for _ in range(round_count(len(polynomial)))]
        rows = observation_rows(len(polynomial), size, queries, challenges)
        view = replay(polynomial, size, queries, challenges)
        assert view == [sum(a * b for a, b in zip(row, polynomial)) % P for row in rows]
        matrices.append(rows)
        views.append(view)
    trace, left, right = views
    for i, j in enumerate(positions):
        z = (pow((domain[j] + shift) % P, n, P) - 1) % P
        assert z and ((left[i] + right[i]) * z - trace[i] * (trace[i] - 1)) % P == 0
    trace_rows, a_rows, b_rows = matrices
    base_count = len(positions)
    assert a_rows[:base_count] == b_rows[:base_count]
    assert rank(a_rows[:base_count]) == base_count
    rank_a = rank(a_rows)
    common = rank_a + rank(b_rows) - rank(a_rows + b_rows)
    # Identical share schedules reveal every shared fold functional. This
    # control must distinguish them from observing only the public base links.
    assert rank_a > base_count and common >= base_count
    trace_gap = trace_rank_gap(trace_rows, n, shift)
    extra = common - base_count
    baseline_bytes = len(encode(trace + left))  # same widths as one ordinary quotient
    wire = encode(trace + left + right)
    return {
        'trace_rows': n, 'domain_size': size, 'schedule': schedule, 'shift': shift,
        'trace_degree_cap': len(u) - 1, 'quotient_degree_cap': len(q) - 1,
        'shared_base_evaluations': base_count, 'trace_rank_gap': trace_gap,
        'quotient_intersection_rank': common, 'extra_common_dimensions': extra,
        'identical_challenge_control_extra_dimensions': rank_a - base_count,
        'fixed_field_view_certified': trace_gap == 0 and extra == 0,
        'single_quotient_field_bytes': baseline_bytes, 'split_field_bytes': len(wire),
        'additional_field_bytes': len(wire) - baseline_bytes,
        'field_view_sha256': hashlib.sha256(wire).hexdigest()
    }


def main():
    if not __debug__:
        raise RuntimeError('Run without -O so replay checks are active')
    results = [fixture(n, count, schedule) for n, count in [(64, 2), (128, 4)] for schedule in range(4)]
    certified = sum(row['fixed_field_view_certified'] for row in results)
    print(json.dumps({
        'arithmetic_replay': 'PASS', 'field_privacy_result': 'ALL_CERTIFIED' if certified == len(results) else 'INCONCLUSIVE_ON_SOME_SCHEDULES',
        'schedules': len(results), 'certified_schedules': certified, 'fixtures': results,
        'scope': 'Fixed schedules and field messages only. Byte counts exclude commitments, authentication, query derivation and framing.'
    }, sort_keys=True))


if __name__ == '__main__':
    main()
