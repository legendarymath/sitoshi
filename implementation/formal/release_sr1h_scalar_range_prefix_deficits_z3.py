"""Certify the range of an already bit-constrained private secp256k1 scalar.

Each row is one rank-1 constraint over the secp256k1 base field. A row has
its own unrestricted auxiliary field element w and enforces left * w = right.
For a zero run in the group order, left counts missing one bits above the
run. Right counts set input bits inside the run. A zero left side forces
all those input bits to zero. A positive count has a field inverse.
"""
import json

import z3


ORDER = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)
FIELD = (1 << 256) - (1 << 32) - 977
WIDTH = 256
POSITIONS = tuple(range(WIDTH))
ONES = tuple(i for i in POSITIONS if (ORDER >> i) & 1)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def build_rows():
    # (left bit indices, count missing bits on left, right bit indices).
    # None on the right denotes the field constant 1.
    rows = [(POSITIONS, False, None), (ONES, True, None)]
    start = 0
    while start < WIDTH:
        if (ORDER >> start) & 1:
            start += 1
            continue
        stop = start + 1
        while stop < WIDTH and ((ORDER >> stop) & 1) == 0:
            stop += 1
        higher = tuple(i for i in ONES if i >= stop)
        rows.append((higher, True, tuple(range(start, stop))))
        start = stop
    return rows


def forms(bits, row):
    left_indices, missing, right_indices = row
    left = sum((1 - bits[i]) if missing else bits[i] for i in left_indices)
    right = 1 if right_indices is None else sum(bits[i] for i in right_indices)
    return left, right


def prove(rows):
    # For each row, existence of its auxiliary is equivalent to left != 0
    # or right == 0. All counts are <= 256, strictly below the field prime.
    # Or of the selected bits tests nonzero exactly for these sums.
    x = z3.BitVec('scalar', WIDTH)
    bits = [z3.Extract(i, i, x) == 1 for i in POSITIONS]
    supported = []
    for left, missing, right in rows:
        left_nonzero = z3.Or(*[z3.Not(bits[i]) if missing else bits[i] for i in left])
        right_zero = z3.BoolVal(False) if right is None else z3.Not(z3.Or(*[bits[i] for i in right]))
        supported.append(z3.Or(left_nonzero, right_zero))
    solver = z3.Solver()
    solver.add(z3.And(*supported) != z3.And(x != 0, z3.ULT(x, z3.BitVecVal(ORDER, WIDTH))))
    result = solver.check()
    require(result == z3.unsat, 'scalar support disagreement or inconclusive Z3 result: ' + str(result))
    return str(result)


def test_field_rows(rows):
    inverses = {i: pow(i, FIELD - 2, FIELD) for i in range(1, WIDTH + 1)}
    require(all((i * inv) % FIELD == 1 for i, inv in inverses.items()), 'field inverse check failed')
    values = {0, 1, ORDER - 1, ORDER, ORDER + 1, (1 << WIDTH) - 1}
    for i in POSITIONS:
        differing = ((ORDER >> i) ^ 1) << i
        values.update((differing, differing | ((1 << i) - 1)))
    accepted = rejected = mutated = 0
    for value in sorted(values):
        bits = tuple((value >> i) & 1 for i in POSITIONS)
        equations = [forms(bits, row) for row in rows]
        witnesses = [(right * inverses[left]) % FIELD if left else 0 for left, right in equations]
        valid = all((left * w - right) % FIELD == 0 for (left, right), w in zip(equations, witnesses))
        require(valid == (0 < value < ORDER), 'concrete field mismatch at ' + hex(value))
        if valid:
            accepted += 1
            for (left, right), w in zip(equations, witnesses):
                if left:
                    require((left * (w + 1) - right) % FIELD != 0, 'incorrect auxiliary accepted')
                    mutated += 1
        else:
            require(any(left == 0 and right != 0 for left, right in equations), 'missing inconsistent row')
            rejected += 1
    require(accepted and rejected and mutated, 'empty fixture class')
    return {'distinct_scalars': len(values), 'accepted': accepted, 'rejected': rejected, 'incorrect_auxiliaries_rejected': mutated}


def main():
    rows = build_rows()
    result = prove(rows)
    fixtures = test_field_rows(rows)
    require(len(rows) < 52, 'row count did not improve on Turn 1724')
    print(json.dumps({'status': 'PASS', 'zero_runs': len(rows) - 2, 'extra_r1cs_rows': len(rows), 'auxiliary_field_elements': len(rows), 'preconstrained_bits': WIDTH, 'baseline_extra_rows': 258, 'turn_1724_extra_rows': 52, 'support_disagreement': result, 'z3': z3.get_version_string(), 'fixtures': fixtures, 'scope': 'Prime-field scalar range only. This count excludes bitness, mixed-field conversion, point multiplication and proof serialization.'}, sort_keys=True))


if __name__ == '__main__':
    main()
