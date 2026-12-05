"""Release check for the restored-signer fee allowance used by 0102 and 0103.

The accounting unit is an authenticated outpoint on one compatible UTXO history.
A new deposit contributes zero fee allowance unless already counted in enrollment.
The proof assumes the reviewer enforces input identity and each output's allowance.
It does not establish either signer's implementation of those checks.
"""
import json

from z3 import And, Bool, If, Implies, Ints, Not, Or, Solver, Sum, sat, unsat


def check(name, constraints, goal, expected):
    solver = Solver()
    solver.set(timeout=8000)
    solver.add(*constraints, goal)
    result = solver.check()
    if result != expected:
        detail = solver.model() if result == sat else solver.reason_unknown() if str(result) == 'unknown' else ''
        raise RuntimeError(f'{name}: expected {expected}, got {result} {detail}')
    return str(result)


def cut_induction():
    # live is the sum of the allowances on all currently unspent enrolled or
    # derived outpoints. Consuming distinct inputs removes exactly draw from it.
    cap, paid, live, draw, fee, issued = Ints('cap paid live draw fee issued')
    previous = [cap >= 0, paid >= 0, live >= 0, paid + live <= cap]
    transition = [draw >= 0, draw <= live, fee >= 0, issued >= 0, fee + issued <= draw]
    next_live = live - draw + issued
    next_paid = paid + fee
    # The allocator can discharge any number of output slots from one remainder.
    initial, assigned, remaining, share = Ints('initial assigned remaining share')
    allocator = [assigned >= 0, remaining >= 0, assigned + remaining <= initial,
                 share >= 0, share <= remaining]
    return {
        'root_base_failure': check('enrollment', [cap >= 0, paid == 0, live == cap], paid + live > cap, unsat),
        'output_partition_step_failure': check('one output', allocator, Or(remaining - share < 0, assigned + share > initial, (assigned + share) + (remaining - share) > initial), unsat),
        'compatible_spend_step_failure': check('one spend', previous + transition, Or(next_live < 0, next_paid + next_live > cap), unsat),
        'partial_spend_with_carry_possible': check('nonempty transition', previous + transition, And(fee > 0, issued > 0, draw < live, next_paid + next_live == cap), sat),
    }


def split_fixture():
    cap, parent_fee = 10280, 2000
    left_credit, right_credit = 2899, 5381
    if parent_fee + left_credit + right_credit != cap:
        raise ValueError('Turn 416 allocation does not reconcile')
    parent, replacement, left, right, grandchild, joined = [Bool(name) for name in ('parent', 'replacement', 'left', 'right', 'grandchild', 'joined')]
    lf, rf, gf, jf, alt_fee, left_carry = Ints('left_fee right_fee grandchild_fee join_fee alternative_fee left_carry')
    # parent and replacement spend the same roots. The join spends both sibling
    # outpoints. The grandchild requires the left child's distinct change output.
    graph = [Not(And(parent, replacement)), Implies(left, parent), Implies(right, parent),
             Implies(joined, parent), Implies(grandchild, left),
             Not(And(joined, left)), Not(And(joined, right))]
    budgets = [lf >= 0, rf >= 0, gf >= 0, jf >= 0, alt_fee >= 0, left_carry >= 0,
               lf + left_carry <= left_credit, gf <= left_carry, rf <= right_credit,
               jf <= left_credit + right_credit, alt_fee <= cap]
    total = Sum([If(selected, fee, 0) for selected, fee in (
        (parent, parent_fee), (replacement, alt_fee), (left, lf), (right, rf),
        (grandchild, gf), (joined, jf))])
    rules = graph + budgets
    return {
        'compatible_fee_at_least_10281': check('all compatible histories', rules, total >= cap + 1, unsat),
        'siblings_and_grandchild_reach_cap': check('sibling history', rules, And(left, right, grandchild, lf > 0, gf > 0, total == cap), sat),
        'joined_spend_reaches_cap': check('join history', rules, And(joined, total == cap), sat),
        'replacement_reaches_cap': check('replacement history', rules, And(replacement, total == cap), sat),
    }


if __name__ == '__main__':
    print(json.dumps({'schema': 'sitoshi/release/split-change-conservation/1',
                      'unit': 'satoshi', 'induction': cut_induction(),
                      'turn_416_branch_checks': split_fixture(),
                      'scope': 'Authenticated allowance per outpoint, one compatible history, zero new allowance on rollover. Signer integration and physical restoration remain open.'}, sort_keys=True))
