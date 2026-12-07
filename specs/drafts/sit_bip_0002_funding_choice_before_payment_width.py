"""SIT-BIP-0002 wallet funding decision, using T2662's optional-leaf profile.

One owner funds 64 equal-policy-choice deposits before learning the payment width.
With probability p it spends all deposits together. Otherwise it spends each in
its own transaction. Conditioned on the outcome, every policy pays the same
outputs and uses the same transaction base. Compare total serialized BIP141 WU.
The probability is an input to the decision, not an estimate of wallet behavior.

At funding, each deposit may select fixed Falcon, fixed MAYO-2, or both. Both
keys belong to the same wallet. Each input signs separately. In a batch each
used algorithm discloses its key once and later uses an equal-width reference.
All 64 input indices fit the short reference. Each dual input reveals a sibling
on either branch. Funding outputs have equal serialized width. A verifier debit,
per-transaction fee rounding, per-key approval and unequal feerates are outside
this decision. This draft allocates no leaf version and changes no spend rule.
"""

import hashlib
import json
from fractions import Fraction

import oqs
from z3 import Ints, Solver, unsat


N = 64
CORE_WU = {'fixed_falcon': 58921, 'fixed_mayo': 33496,
           'dual_falcon': 60969, 'dual_mayo': 35544}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def item_bytes(length):
    if length < 253:
        return 1 + length
    if length <= 65535:
        return 3 + length
    raise ValueError('unexpected item width in this profile')


def signed_items(algorithm):
    message = hashlib.sha256(b'Sitoshi funding-choice size check v1').digest()
    with oqs.Signature(algorithm) as signer:
        key = signer.generate_keypair()
        sig = signer.sign(message)
    with oqs.Signature(algorithm) as verifier:
        require(verifier.verify(message, sig, key), algorithm + ' verification failed')
    return {'key_item_B': item_bytes(len(key)), 'sig_item_B': item_bytes(len(sig))}


def prove_mixed_batch_bound():
    # A first disclosure costs A more than the short reference on that branch.
    # For each nonempty group the transaction pays A once. Pure endpoint costs
    # include that one disclosure. A weighted average of the pure endpoints
    # therefore gives an optimistic lower bound for a mixed transaction.
    f, m, af, am = Ints('recurring_f recurring_m first_f first_m')
    solver = Solver()
    solver.add(f >= 0, m >= 0, af >= 0, am >= 0)
    for j in range(1, N):
        mixed = (N - j) * f + j * m + af + am
        pure_f, pure_m = N * f + af, N * m + am
        solver.push()
        solver.add(N * mixed < (N - j) * pure_f + j * pure_m)
        require(solver.check() == unsat, f'mixed-batch bound failed at {j}')
        solver.pop()


def check_funding_choices(single_delta, batch_delta, path):
    # All differences use fixed Falcon as zero. A singleton dual input chooses
    # Falcon. In the batch let j count all inputs choosing MAYO, fixed or dual.
    # The three homogeneous funding policies attain the following endpoint pairs.
    endpoints = {'fixed_falcon': (0, 0),
                 'fixed_mayo': (N * single_delta, batch_delta),
                 'dual': (N * path, N * path + batch_delta)}
    lower = Fraction(N * path, -batch_delta)
    upper = 1 - Fraction(path, single_delta)
    require(0 < lower < upper < 1, 'expected an interior dual-policy region')
    knots = [Fraction(0), lower, upper, Fraction(1)]

    def score(pair, p):
        return (p.denominator - p.numerator) * pair[0] + p.numerator * pair[1]

    expected_winners = [{'fixed_falcon'}, {'fixed_falcon', 'dual'},
                        {'dual', 'fixed_mayo'}, {'fixed_mayo'}]
    floors = []
    for p, expected in zip(knots, expected_winners):
        values = {name: score(pair, p) for name, pair in endpoints.items()}
        best = min(values.values())
        require({k for k, v in values.items() if v == best} == expected,
                'unexpected optimum at ' + str(p))
        floors.append(best)

    portfolios = 0
    batch_choices = 0
    for fixed_m in range(N + 1):
        for dual in range(N - fixed_m + 1):
            portfolios += 1
            singles = fixed_m * single_delta + dual * path
            for dual_using_m in range(dual + 1):
                batch_choices += 1
                j = fixed_m + dual_using_m
                # Keep the denominator N to avoid rounding a fractional WU.
                batch_lower_times_n = j * batch_delta + N * dual * path
                for p, best in zip(knots, floors):
                    weighted = ((p.denominator - p.numerator) * N * singles
                                + p.numerator * batch_lower_times_n)
                    require(weighted >= N * best, 'portfolio beats claimed optimum')
    # Every fixed funding and spending choice has affine expected weight in p.
    # The claimed optimum is affine between adjacent knots. Endpoint checks
    # thus cover the whole probability interval, including arbitrary mixtures
    # of portfolios chosen independently of the future payment width.
    return {'funding_count_allocations': portfolios,
            'funding_and_batch_branch_allocations': batch_choices,
            'endpoint_deltas_WU_vs_fixed_falcon': endpoints,
            'batch_probability_ties': {'falcon_and_dual': str(lower),
                                       'dual_and_mayo': str(upper)},
            'optimal_in_successive_open_intervals': ['fixed_falcon', 'dual', 'fixed_mayo']}


def main():
    falcon = signed_items('Falcon-padded-512')
    mayo = signed_items('MAYO-2')
    key_delta = mayo['key_item_B'] - falcon['key_item_B']
    sig_delta = mayo['sig_item_B'] - falcon['sig_item_B']
    single_delta = key_delta + sig_delta
    batch_delta = key_delta + N * sig_delta
    path = item_bytes(65) - item_bytes(33)
    require(single_delta == 1602, 'T2660 single-disclosure difference changed')
    require(batch_delta == CORE_WU['fixed_mayo'] - CORE_WU['fixed_falcon'],
            'signed item widths disagree with T2662 batch difference')
    for alg in ('falcon', 'mayo'):
        require(CORE_WU['dual_' + alg] - CORE_WU['fixed_' + alg] == N * path,
                'T2662 control-path difference changed')
    prove_mixed_batch_bound()
    decision = check_funding_choices(single_delta, batch_delta, path)
    print(json.dumps({'status': 'funding_decision_verified', 'deposits': N,
                      'signed_item_widths': {'falcon': falcon, 'mayo2': mayo},
                      'archived_T2662_WU': CORE_WU, 'decision': decision,
                      'objective': 'expected total serialized WU across all 64 deposits',
                      'scope': 'one enrolled key per algorithm, singleton-or-full-batch demand'},
                     sort_keys=True))


if __name__ == '__main__':
    main()
