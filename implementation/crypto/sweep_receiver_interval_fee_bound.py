"""Bound two Core 28 replacement-fee checks for an offline sweep signer.

The caller supplies authenticated transaction shapes, the prior fee, an upper
bound on the incremental relay rate, and the receiving policy interval. Every
receiver must use its own bytes-per-sigop setting for BOTH transactions. The
prior weight is a lower bound and the replacement weight is an upper bound.
This profile covers native Taproot key-path inputs with legacy sigop cost from
outputs. Other admission rules, rolling mempool floors, additional conflicts,
fee deltas from local prioritisation and descendants are outside this result.

Let O(b) and N(b) be the prior and replacement policy size bounds. Each has
form max(w, k*b), since the legacy sigop cost is 4*k and w = ceil(weight/4).
For a prior fee F, N(b)*(F/O(b) + 1/1000) gives a sufficient replacement
fee for a strict increase in integer sat/kvB. It also covers a strict increase
in the unrounded rate. To maximize this expression, split N into its two
terms. The constant term times (F/O + 1/1000) is nonincreasing. The linear
term is k*(F*b/O + b/1000), which is nondecreasing. Their maximum therefore
attains its largest value at an endpoint. The incremental relay fee bound is
also nondecreasing. Ceilings preserve these bounds. This argument applies to
the conservative quote even when the minimum integer fee rounds differently.
"""

import json
from dataclasses import dataclass

from z3 import If, Or, Reals, SolverFor, unsat


def ceiling(numerator, denominator):
    return (numerator + denominator - 1) // denominator


@dataclass(frozen=True)
class SizeBound:
    weight_wu: int
    legacy_sigops: int

    def __post_init__(self):
        if self.weight_wu <= 0 or self.legacy_sigops < 0:
            raise ValueError('Invalid weight or legacy sigop count')

    def vbytes(self, setting):
        return max(ceiling(self.weight_wu, 4), setting * self.legacy_sigops)


def endpoint_fee(old, new, prior_fee, increment, setting):
    previous = old.vbytes(setting)
    replacement = new.vbytes(setting)
    strict_rate = ceiling(replacement * (1000 * prior_fee + previous), 1000 * previous)
    increment_fee = ceiling(replacement * increment, 1000)
    return max(strict_rate, prior_fee + increment_fee)


def interval_quote(old, new, prior_fee, increment, low, high):
    if not 0 < low <= high or prior_fee < 0 or increment <= 0:
        raise ValueError('Invalid receiving interval, prior fee or incremental relay rate')
    return max(endpoint_fee(old, new, prior_fee, increment, setting)
               for setting in (low, high))


def prove_size_order():
    a, b, weight_vb, legacy = Reals('a b weight_vb legacy')
    size_a = If(weight_vb >= a * legacy, weight_vb, a * legacy)
    size_b = If(weight_vb >= b * legacy, weight_vb, b * legacy)
    solver = SolverFor('QF_NRA')
    solver.set(timeout=15000)
    solver.add(a > 0, b >= a, weight_vb > 0, legacy >= 0)
    # Either disjunct would invalidate a monotonicity step in the derivation.
    solver.add(Or(size_a > size_b, a * size_b > b * size_a))
    result = solver.check()
    if result != unsat:
        raise RuntimeError(f'Size ordering proof did not close: {result}')
    return str(result)


def compact_width(count):
    if count < 253:
        return 1
    if count <= 65535:
        return 3
    raise ValueError('Fixture count exceeds test serializer range')


def fixture(inputs, pkh, taproot, multisig, sig_bytes):
    # Serialized txouts are 34 B for P2PKH, 43 B for P2TR and 46 B for
    # compressed bare 1-of-1 multisig. Core legacy counting charges the last
    # template 20 sigops. A key-path input has a 41-byte stripped input and
    # a one-item witness, with one byte each for count and signature length.
    outputs = pkh + taproot + multisig
    stripped = (8 + compact_width(inputs) + 41 * inputs + compact_width(outputs)
                + 34 * pkh + 43 * taproot + 46 * multisig)
    witness = 2 + inputs * (2 + sig_bytes)
    return SizeBound(4 * stripped + witness, pkh + 20 * multisig)


def replay_published_sizes():
    settings = (20, 34, 35, 40)
    rows = [
        ((1, 1, 0, 0, 64), 408, (102, 102, 102, 102)),
        ((1, 1, 0, 0, 65), 409, (103, 103, 103, 103)),
        ((1, 100, 0, 0, 64), 13872, (3468, 3468, 3500, 4000)),
        ((1, 100, 0, 0, 65), 13873, (3469, 3469, 3500, 4000)),
        ((1, 0, 100, 0, 64), 17472, (4368, 4368, 4368, 4368)),
        ((1, 0, 100, 0, 65), 17473, (4369, 4369, 4369, 4369)),
    ]
    for args, weight, sizes in rows:
        bound = fixture(*args)
        assert bound.weight_wu == weight
        assert tuple(bound.vbytes(b) for b in settings) == sizes
    return len(rows)


def minimum_modeled_fee(old, new, prior_fee, increment, setting):
    # Independent oracle. Round Core policy weight only after the sigop max,
    # then test the fee itself against the two integer fee predicates.
    previous = ceiling(max(old.weight_wu, 4 * old.legacy_sigops * setting), 4)
    replacement = ceiling(max(new.weight_wu, 4 * new.legacy_sigops * setting), 4)
    old_rate = 1000 * prior_fee // previous
    relay_delta = max(1, increment * replacement // 1000)

    def qualifies(fee):
        return (1000 * fee // replacement > old_rate
                and fee - prior_fee >= relay_delta)

    fee = max(ceiling((old_rate + 1) * replacement, 1000), prior_fee + relay_delta)
    assert qualifies(fee) and not qualifies(fee - 1)
    return fee


def verify():
    ordering = prove_size_order()
    published = replay_published_sizes()
    shapes = [(1, 1, 0, 0), (1, 0, 1, 0), (1, 100, 0, 0), (1, 0, 100, 0),
              (1, 0, 0, 1), (8, 0, 0, 1), (8, 32, 2, 1), (2, 253, 0, 0)]
    intervals = ((10, 40), (34, 35), (20, 20))
    quotes = settings_checked = 0
    largest_premium = -1
    example = None
    for prior_shape in shapes:
        old = fixture(*prior_shape, 64)
        for replacement_shape in shapes:
            new = fixture(*replacement_shape, 65)
            for low, high in intervals:
                for prior_fee in (997, 40000, 321600):
                    for increment in (1, 1000, 1375):
                        quote = interval_quote(old, new, prior_fee, increment, low, high)
                        exact_max = 0
                        enumerated_bound = 0
                        for setting in range(low, high + 1):
                            need = minimum_modeled_fee(old, new, prior_fee, increment, setting)
                            exact_max = max(exact_max, need)
                            bound = endpoint_fee(old, new, prior_fee, increment, setting)
                            enumerated_bound = max(enumerated_bound, bound)
                            assert quote >= need
                            settings_checked += 1
                        assert quote == enumerated_bound
                        premium = quote - exact_max
                        if premium > largest_premium:
                            largest_premium = premium
                            example = dict(prior_shape=prior_shape, replacement_shape=replacement_shape,
                                           interval=[low, high], prior_fee_sat=prior_fee,
                                           incremental_sat_per_kvb=increment, quote_sat=quote,
                                           maximum_minimum_fee_sat=exact_max)
                        quotes += 1
    return dict(result='PASS', size_order_counterexample=ordering,
                turn_681_pinned_rows=published, modeled_interval_quotes=quotes,
                modeled_receiver_checks=settings_checked, max_rounding_premium_sat=largest_premium,
                premium_example=example, shape_fields=['inputs', 'p2pkh', 'p2tr', 'bare_1_of_1'],
                scope='Fee arithmetic over supplied size bounds. Core readbacks are archived Turn 681 pins. Cross-shape cases test arithmetic only.')


if __name__ == '__main__':
    print(json.dumps(verify(), sort_keys=True))
