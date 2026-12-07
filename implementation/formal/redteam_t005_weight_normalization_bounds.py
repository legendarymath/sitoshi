"""Audit the arithmetic of the five T-005 digest rows supplied after T2748.

Let C and H be positive candidate and honest CPU times. Let W and V be
positive candidate and honest block weights measured under the same cap.
The three hypotheses are reported = (C/H) * (V/W)**k for k in {0, 1, 2}.
The digest does not identify k or establish that the numerator measures CPU.
"""

import json
from fractions import Fraction

from z3 import Int, Solver, unsat


BLOCK_CAP = 4_000_000
CPU_LIMIT = Fraction(6, 5)
# Exact decimal strings from the supplied digest, in shard order.
REPORTS = (
    (123, 4_000_000, '1.25'),
    (125, 4_000_000, '1.25'),
    (127, 4_000_000, '1.25'),
    (128, 2_560_000, '2.44140625'),
    (129, 4_000_000, '1.25'),
)


def audit(shard, candidate_wu, reported_text):
    reported = Fraction(reported_text)
    assert 0 < candidate_wu <= BLOCK_CAP and reported > 0
    occupancy = Fraction(candidate_wu, BLOCK_CAP)
    # For k > 0 the inferred CPU ratio is smallest at the largest control.
    direct = reported
    once_at_cap = reported * occupancy
    twice_at_cap = once_at_cap * occupancy

    # With one adjustment, C/H <= limit iff V >= reported * W / limit.
    threshold = reported * candidate_wu / CPU_LIMIT
    first_passing_wu = -(-threshold.numerator // threshold.denominator)
    assert first_passing_wu > 1
    assert reported * candidate_wu / first_passing_wu <= CPU_LIMIT
    assert reported * candidate_wu / (first_passing_wu - 1) > CPU_LIMIT

    # Independent integer formulation. Eliminate C/H from the density
    # equation before asking whether any admissible control can pass.
    control_wu = Int(f'control_wu_{shard}')
    solver = Solver()
    solver.add(control_wu >= 1, control_wu <= BLOCK_CAP)
    solver.add(CPU_LIMIT.denominator * reported.numerator * candidate_wu
               <= CPU_LIMIT.numerator * reported.denominator * control_wu)
    result = solver.check()
    assert result == unsat, (shard, result)
    assert direct > CPU_LIMIT and once_at_cap > CPU_LIMIT
    assert first_passing_wu > BLOCK_CAP

    # Reconstruct the original reported ratio under both hypotheses.
    assert once_at_cap / occupancy == reported
    assert twice_at_cap / occupancy**2 == reported
    if shard == 128:
        assert once_at_cap == Fraction(25, 16)
        assert twice_at_cap == 1
    else:
        assert occupancy == 1 and twice_at_cap == direct

    return {
        'shard': shard,
        'reported_candidate_wu': candidate_wu,
        'reported_ratio': reported_text,
        'cpu_ratio_if_direct': str(direct),
        'minimum_cpu_ratio_if_adjusted_once': str(once_at_cap),
        'minimum_cpu_ratio_if_adjusted_twice': str(twice_at_cap),
        'first_honest_wu_allowing_1p20_if_adjusted_once': first_passing_wu,
        'legal_control_at_or_below_1p20_if_adjusted_once': str(result),
    }


def main():
    rows = [audit(*report) for report in REPORTS]
    assert [row['shard'] for row in rows] == [123, 125, 127, 128, 129]
    print(json.dumps({
        'status': 'verified_digest_arithmetic',
        'rows': rows,
        'scope': 'Conditional on exact digest values and a common capped weight unit. The reporting formula, block identities and measured CPU times require source evidence.',
    }, sort_keys=True))


if __name__ == '__main__':
    main()
