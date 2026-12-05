"""Classify an offline wallet's fee cap when signed transaction sizes are uncertain.

Inputs are the known prior fee, independently established inclusive vsize bounds
for both transactions, and the maximum replacement fee the user authorized.
The output concerns Core 28's strict integer sat/kvB comparison only. Descendant
fees, incremental relay fees, current mempool policy and broadcast authorization
require separate checks. No signature history or exclusivity of the seed is assumed.

Run from the repository root with Python 3. The fixtures use the signed sizes
reported by the Turn 655 RunPod test. This check does not start another node.
"""
from dataclasses import dataclass
import json


@dataclass(frozen=True)
class SizeRange:
    smallest: int
    largest: int

    def __post_init__(self):
        if type(self.smallest) is not int or type(self.largest) is not int:
            raise TypeError('vsize bounds must be integers')
        if not 0 < self.smallest <= self.largest:
            raise ValueError('expected positive, ordered vsize bounds')


def check_amount(amount):
    if type(amount) is not int or amount < 0:
        raise ValueError('fee amounts must be nonnegative integer satoshis')


def required_rate_fee(prior_fee, prior_size, replacement_size):
    next_rate = (1000 * prior_fee) // prior_size + 1
    return (next_rate * replacement_size + 999) // 1000


def cap_review(prior_fee, prior, replacement, cap):
    check_amount(prior_fee)
    check_amount(cap)
    # A larger prior lowers its rate. A larger replacement costs more at that rate.
    least = required_rate_fee(prior_fee, prior.largest, replacement.smallest)
    most = required_rate_fee(prior_fee, prior.smallest, replacement.largest)
    if cap < least:
        decision = 'CAP_TOO_LOW_FOR_RATE_TEST'
    elif cap >= most:
        decision = 'CAP_COVERS_RATE_TEST'
    else:
        decision = 'SIZE_BOUNDS_INCONCLUSIVE'
    return {'least_required_sat': least, 'sufficient_sat': most, 'decision': decision}


def first_passing_fee(prior_fee, prior_size, replacement_size):
    # Independent oracle uses just the two truncated rates and a binary search.
    prior_rate = 1000 * prior_fee // prior_size
    low, high = 0, 1
    while 1000 * high // replacement_size <= prior_rate:
        high *= 2
    while low < high:
        mid = (low + high) // 2
        if 1000 * mid // replacement_size > prior_rate:
            high = mid
        else:
            low = mid + 1
    return low


def verify_fixture(prior_fee, prior, replacement, published_upper=None):
    thresholds = {
        first_passing_fee(prior_fee, p, r)
        for p in range(prior.smallest, prior.largest + 1)
        for r in range(replacement.smallest, replacement.largest + 1)
    }
    lower, upper = min(thresholds), max(thresholds)
    if published_upper is not None and upper != published_upper:
        raise AssertionError(('Turn 655 upper quote', published_upper, upper))
    # Check every cap where the set of passing size pairs changes, on both sides.
    caps = {0, upper + 1} | thresholds | {fee - 1 for fee in thresholds}
    for cap in sorted(caps):
        review = cap_review(prior_fee, prior, replacement, cap)
        if all(cap < fee for fee in thresholds):
            expected = 'CAP_TOO_LOW_FOR_RATE_TEST'
        elif all(cap >= fee for fee in thresholds):
            expected = 'CAP_COVERS_RATE_TEST'
        else:
            expected = 'SIZE_BOUNDS_INCONCLUSIVE'
        if (review['least_required_sat'], review['sufficient_sat'], review['decision']) != (lower, upper, expected):
            raise AssertionError((cap, expected, review))
    return {'least_required_sat': lower, 'sufficient_sat': upper, 'distinct_caps_checked': len(caps)}


def main():
    fixtures = [
        (252, SizeRange(14544, 14607), SizeRange(14587, 14650), 100734),
        (253, SizeRange(14603, 14667), SizeRange(14646, 14710), 100735),
    ]
    results = []
    for inputs, prior, replacement, quoted in fixtures:
        row = verify_fixture(100000, prior, replacement, quoted)
        results.append({'inputs': inputs, **row})
    # With exact sizes the inconclusive interval disappears. At zero prior fee
    # a positive integer sat/kvB rate can still require several satoshis.
    verify_fixture(0, SizeRange(1001, 1001), SizeRange(2001, 2001), 3)
    verify_fixture(100000, SizeRange(14544, 14544), SizeRange(14650, 14650), 100734)
    print(json.dumps({'result': 'PASS', 'scope': 'strict integer fee-rate comparison', 'turn_655_fixtures': results}))


if __name__ == '__main__':
    main()
