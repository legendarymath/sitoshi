"""Check the S8 fee bound across successive authenticated checkpoints.

The original enrollment establishes one allowance per Bitcoin outpoint.
A receipt issuer and a restored signer must agree on that allowance. An
outpoint may have multiple receipts but can be consumed only once in a
compatible Bitcoin history. Receipt authenticity, canonical allocation to
outputs, and signer integration are premises requiring separate tests.
Run with python3 implementation/formal/release_s8_checkpoint_induction_z3.py.
"""

import json

from z3 import And, BitVecs, Bool, Bools, If, Ints, Not, Or, Solver, sat, unsat


def renewal(authenticated, enrolled_root, receipt_root, txid, receipt_txid,
            vout, receipt_vout, previous, requested):
    return And(authenticated, receipt_root == enrolled_root,
               receipt_txid == txid, receipt_vout == vout,
               requested >= 0, requested <= previous)


def main():
    results = {}

    def check(name, expected, *conditions):
        solver = Solver()
        solver.set(timeout=5000)
        solver.add(*conditions)
        actual = solver.check()
        if actual != expected:
            detail = solver.model() if actual == sat else solver.reason_unknown() if actual != unsat else 'unsat'
            raise RuntimeError(f'{name}: expected {expected}, got {actual}: {detail}')
        results[name] = str(actual)

    root, receipt_root, txid, receipt_txid = BitVecs('root receipt_root txid receipt_txid', 256)
    vout, receipt_vout = BitVecs('vout receipt_vout', 32)
    auth = Bool('authenticated_predecessor')
    original, previous, requested = Ints('original previous requested')
    admitted = renewal(auth, root, receipt_root, txid, receipt_txid, vout,
                       receipt_vout, previous, requested)

    # Establish the per-outpoint bound at enrollment, then preserve it on
    # every renewal. There is no hop count or device identity in this step.
    valid_view = And(previous >= 0, previous <= original)
    check('enrollment_base_violation', unsat, original >= 0,
          previous == original, Not(valid_view))
    check('renewal_induction_violation', unsat, valid_view, admitted,
          Or(requested < 0, requested > original))
    check('exact_carry_refused', unsat, previous >= 0, requested == previous,
          auth, receipt_root == root, receipt_txid == txid, receipt_vout == vout,
          Not(admitted))
    for name, invalid in [('missing_authentication', Not(auth)),
                          ('different_enrollment', root != receipt_root),
                          ('different_transaction', txid != receipt_txid),
                          ('different_output_index', vout != receipt_vout)]:
        check(name + '_admitted', unsat, admitted, invalid)

    # Select at most one of any two restored views when the underlying UTXO
    # is consumed. The choice is per outpoint, so siblings can use different
    # signers. The accumulator extends the bound to arbitrary input counts.
    first, second, prior_claims, prior_bounds = Ints('first second prior_claims prior_bounds')
    use_first, consume = Bools('use_first consume')
    selected = If(consume, If(use_first, first, second), 0)
    selected_bound = If(consume, original, 0)
    check('one_more_distinct_outpoint_breaks_sum_bound', unsat,
          first >= 0, first <= original, second >= 0, second <= original,
          prior_claims >= 0, prior_claims <= prior_bounds,
          prior_claims + selected > prior_bounds + selected_bound)

    # On one compatible history, 'rest' covers unspent outputs untouched by
    # the transaction. 'created' sums the canonical allowances assigned to
    # its outputs. Every independently restored view must use those same
    # assignments. Recording a checkpoint leaves the UTXO set unchanged.
    budget, paid, rest, consumed, claims, fee, created = Ints(
        'budget paid rest consumed claims fee created')
    before = And(paid >= 0, rest >= 0, consumed >= 0,
                 paid + rest + consumed <= budget)
    spend = And(claims >= 0, claims <= consumed, fee >= 0, created >= 0,
                fee + created <= claims)
    check('initial_wallet_bound_violation', unsat, budget >= 0, paid == 0,
          rest == 0, consumed == budget, Not(before))
    check('compatible_spend_breaks_wallet_bound', unsat, before, spend,
          paid + fee + rest + created > budget)
    check('renewed_siblings_can_spend_full_remainder', sat,
          budget == 10280, paid == 2000, rest == 0, consumed == 2899 + 5381,
          claims == consumed, before, spend, paid + fee == budget)
    check('pruned_parent_exact_carry_is_usable', sat, admitted,
          previous == 8280, requested == 8280)
    check('pruned_parent_plus_one_admitted', unsat, admitted,
          previous == 8280, requested == 8281)

    print(json.dumps({'schema': 'sitoshi/release/s8-checkpoint-induction/1',
                      'unit': 'satoshi', 'checks': results,
                      'scope': 'Conditional induction over authenticated renewals and compatible spends. Assumes a single trusted enrollment lineage, consistent per-output allowances, and Bitcoin outpoint exclusivity. Receipt issuance, data availability and production signer behavior are outside the model.'}, sort_keys=True))


if __name__ == '__main__':
    main()
