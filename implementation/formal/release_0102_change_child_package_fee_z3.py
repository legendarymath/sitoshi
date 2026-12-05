"""Owner-approved package fees for a single chain of wallet change spends.

The root sweep pays the reviewed recipients and returns one change output.
Each modeled child spends only the preceding change outpoint and returns one
output to the same wallet. An actual signer must authenticate those prevouts,
amounts, scripts, recipient outputs and the owner's package ceiling. This
arithmetic model assumes those checks. It models fees on one confirmed branch.
"""
import json

from z3 import And, Ints, Not, Solver, sat, unsat


def check_case(name, expected, *constraints):
    solver = Solver()
    solver.add(*constraints)
    result = solver.check()
    if result != expected:
        detail = solver.model() if result == sat else solver.reason_unknown()
        raise RuntimeError(f'{name}: expected {expected}, got {result}: {detail}')
    return {'name': name, 'result': str(result)}


def prove_change_rule():
    inputs, recipients, change, returned, ceiling = Ints(
        'root_inputs reviewed_recipients root_change child_return package_ceiling')
    parent_fee = inputs - recipients - change
    child_fee = change - returned
    domain = And(recipients >= 0, returned >= 0, change >= returned,
                 parent_fee >= 0, ceiling >= 0)
    # The signer can check its final return against data from the root review.
    # Independent accounting uses the fees of the two individual transactions.
    return_floor = inputs - recipients - ceiling
    approved_return = returned >= return_floor
    fees_in_budget = parent_fee + child_fee <= ceiling
    cases = [
        check_case('valid package exists', sat, domain, parent_fee > 0,
                   child_fee > 0, approved_return, fees_in_budget),
        check_case('return guard admits excess fees', unsat, domain,
                   approved_return, Not(fees_in_budget)),
        check_case('return guard refuses an in-budget package', unsat, domain,
                   fees_in_budget, Not(approved_return)),
    ]
    # Establish the accounting identity at the root, then extend it by one
    # arbitrary child. The same reviewed amounts and ceiling stay in force.
    current, successor, prior_fees = Ints('current_change successor_change prior_fees')
    step = And(prior_fees >= 0, current >= successor, successor >= 0,
               prior_fees == inputs - recipients - current)
    next_fees = prior_fees + current - successor
    cases.extend([
        check_case('root accounting after the parent', unsat, domain,
                   inputs - recipients != parent_fee + change),
        check_case('reachable positive-fee extension', sat, domain, step,
                   current == change, current > successor, successor >= return_floor),
        check_case('extension breaks accumulated fee identity', unsat, step,
                   next_fees != inputs - recipients - successor),
        check_case('extension disagrees with root ceiling', unsat, step,
                   (successor >= return_floor) != (next_fees <= ceiling)),
    ])
    return cases


def replay_turn_556():
    # Turn 556 Core 28 receipt. The two children are alternatives for vout 1.
    # This replays its accounting and does not launch another mining benchmark.
    parent_fee, change = 2400, 297600
    child_fees = (1600, 3330)
    old_ceiling, reviewed_higher_ceiling = 4000, 5730
    cases = []
    rows = []
    for child_fee in child_fees:
        returned = change - child_fee
        total = parent_fee + child_fee
        rows.append({'child_fee_sat': child_fee, 'wallet_return_sat': returned,
                     'package_fee_sat': total, 'package_vsize': 844 + 111})
        for cap in (old_ceiling, reviewed_higher_ceiling):
            value, limit = Ints('fixture_return fixture_cap')
            expected = unsat if (child_fee, cap) == (3330, 4000) else sat
            cases.append(check_case(f'child {child_fee} under package cap {cap}',
                                    expected, value == returned, limit == cap,
                                    value >= change + parent_fee - limit))
    # Exercise one satoshi on either side of the exact authorization threshold.
    cap, = Ints('threshold_cap')
    for trial_cap, expected in ((5729, unsat), (5730, sat), (5731, sat)):
        cases.append(check_case(f'higher-fee child at cap {trial_cap}', expected,
                                cap == trial_cap, change - 3330 >= change + parent_fee - cap))
    return rows, cases


def main():
    rows, fixture_cases = replay_turn_556()
    cases = prove_change_rule() + fixture_cases
    print(json.dumps({'result': 'PASS', 'proposal': 'SIT-BIP-0102',
                      'scope': 'candidate wallet package authorization',
                      'fixture_source': 'Turn 556 Core 28 mining receipt',
                      'fixture': rows, 'solver_checks': cases}, sort_keys=True))


if __name__ == '__main__':
    main()
