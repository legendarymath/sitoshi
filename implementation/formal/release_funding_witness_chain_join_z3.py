"""Check whether two authenticated block receipts describe one chain snapshot."""
import json

from z3 import And, Bool, Ints, Not, Or, Solver, Xor, sat, unsat


VERIFY = 'python3 implementation/formal/release_funding_witness_chain_join_z3.py'


def main():
    fork, funding, spend, tip = Ints('last_common_height funding_height spend_height tip_height')
    funding_leg, spend_leg, tip_leg = [Bool(name) for name in ('funding_leg', 'spend_leg', 'tip_leg')]
    domain = And(fork >= 0, funding > 0, spend >= funding, tip >= 0)

    def ancestor(height, leg, later_height, later_leg):
        # Each height through the fork has one block. Each later height has
        # one block per branch. Equality permits a receipt in the tip itself.
        return And(height <= later_height, Or(height <= fork, leg == later_leg))

    funding_at_tip = ancestor(funding, funding_leg, tip, tip_leg)
    spend_at_tip = ancestor(spend, spend_leg, tip, tip_leg)
    funding_at_spend = ancestor(funding, funding_leg, spend, spend_leg)
    both_at_tip = And(funding_at_tip, spend_at_tip)
    joined = And(funding_at_spend, spend_at_tip)
    results = {}

    def check(label, expected, *conditions):
        solver = Solver()
        solver.add(domain, *conditions)
        outcome = solver.check()
        if outcome != expected:
            raise AssertionError(f'{label}: expected {expected}, got {outcome}')
        row = {'solver': str(outcome)}
        if outcome == sat:
            model = solver.model()
            row['example'] = {str(x): str(model.eval(x, model_completion=True)) for x in (fork, funding, spend, tip, funding_leg, spend_leg, tip_leg)}
        results[label] = row

    check('ancestry_join_disagrees_with_checking_both_at_one_tip', unsat, Xor(joined, both_at_tip))
    # The first read is against a tip on the funding branch. A reorg happens
    # before the second read, at the same tip height. The funding transaction
    # may also have confirmed in another block on the spending branch.
    first_read = ancestor(funding, funding_leg, tip, funding_leg)
    check('separate_reads_at_equal_tip_heights_can_accept_incompatible_blocks', sat,
          fork < funding, funding < spend, first_read, spend_at_tip, Not(funding_at_spend))
    check('later_active_spend_alone_establishes_the_named_funding_block', unsat,
          fork < funding, funding_leg != spend_leg, spend_at_tip, funding_at_tip)
    check('funding_on_common_prefix_survives_a_branch_change', sat,
          funding == fork, funding < spend, funding_leg != spend_leg, joined)
    check('same_block_receipts_can_pass', sat, fork < funding, funding == spend, joined)
    check('different_blocks_at_the_same_height_can_pass', unsat,
          fork < funding, funding == spend, funding_leg != spend_leg, joined)
    check('linked_receipts_can_both_be_stale', sat,
          fork < funding, funding < spend, tip >= spend, funding_at_spend, Not(spend_at_tip))
    check('a_tip_below_the_spending_block_can_authenticate_the_pair', unsat, tip < spend, joined)
    print(json.dumps({
        'result': 'PASS', 'checks': results, 'verify_cmd': VERIFY,
        'scope': 'One fork with two branches and a named tip. The funding receipt and exact-witness receipt have already been authenticated to their named blocks. The caller has checked the spent outpoint and relies on a consensus-valid chain for transaction order. This checks block ancestry only. A detached PQ approval requires its own subject and signature verification.'
    }, sort_keys=True))


if __name__ == '__main__':
    main()
