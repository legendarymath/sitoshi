"""Check destination substitution at disclosure under two spend rules.

One authenticated commitment is already confirmed at height zero. It survives
until the first eligible spend. The owner discloses in time for that block.
At disclosure both parties can satisfy the legacy signature check. A miner
can select any eligible spend. The bound rule checks the destination on every
spend of this outpoint, including a spend using the legacy key. This model
assumes that rule as a counterfactual consensus change. It does not model
commit authentication, fees, censorship, reorganization, or wallet behavior.
"""
import json

from z3 import Bool, Implies, Int, Solver, sat, unsat


def check(wait_blocks, bind_every_spend, redirect):
    committed_destination = Int('committed_destination')
    paid_destination = Int('paid_destination')
    disclosure_height = Int('disclosure_height')
    first_spend_height = Int('first_spend_height')
    valid_legacy_signature = Bool('valid_legacy_signature')
    solver = Solver()
    solver.add(disclosure_height == wait_blocks)
    solver.add(first_spend_height == disclosure_height)
    solver.add(valid_legacy_signature)
    solver.add(Implies(bind_every_spend, paid_destination == committed_destination))
    if redirect:
        solver.add(paid_destination != committed_destination)
    else:
        solver.add(paid_destination == committed_destination)
    result = solver.check()
    expected = unsat if bind_every_spend and redirect else sat
    if result != expected:
        raise RuntimeError(f'wait={wait_blocks}, bound={bind_every_spend}, redirect={redirect}: {result}')
    return {
        'wait_blocks': wait_blocks,
        'key_recovery_delay_blocks': 0,
        'bind_every_spend': bind_every_spend,
        'query': 'different_destination' if redirect else 'committed_destination',
        'result': str(result),
    }


def main():
    rows = [check(wait, bound, redirect)
            for wait in (2, 6, 12)
            for bound in (False, True)
            for redirect in (False, True)]
    print(json.dumps(rows, indent=2))


if __name__ == '__main__':
    main()
