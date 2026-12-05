"""Check the confirmation-depth argument for retiring the only wallet copy.

A confirmation counts its own block. Disconnecting D blocks from the tip
leaves the common ancestor at tip - D. A replacement branch may omit the
old transaction. This model assigns no probability to a reorganization.
"""
import json

from z3 import And, Bool, If, Ints, Not, Solver, sat, unsat


def verify(rows, name, constraints, expected):
    solver = Solver()
    solver.add(*constraints)
    actual = solver.check()
    if actual != expected:
        detail = str(solver.model()) if actual == sat else str(actual)
        raise RuntimeError(f'{name}: expected {expected}, obtained {detail}')
    rows[name] = str(actual)


def main():
    height, confirmations, removed, limit = Ints('height confirmations removed limit')
    tip = height + confirmations - 1
    legal_cut = And(removed >= 0, removed <= tip)
    receipt_disconnected = tip - removed < height
    domain = [height >= 1, confirmations >= 1]
    rows = {}
    verify(rows, 'disconnect_boundary_disagrees_with_confirmation_count',
           domain + [legal_cut, receipt_disconnected != (removed >= confirmations)], unsat)

    # Substitute D = k symbolically. This checks every positive k and height,
    # rather than asking for one example at a solver-selected depth.
    cut_at_threshold = tip - confirmations
    verify(rows, 'some_positive_depth_survives_its_own_legal_cut',
           domain + [Not(And(confirmations <= tip, cut_at_threshold == height - 1))], unsat)
    verify(rows, 'single_cut_capped_below_depth_removes_receipt',
           domain + [legal_cut, limit >= 0, removed <= limit,
                     confirmations > limit, receipt_disconnected], unsat)
    verify(rows, 'cut_equal_to_depth_can_remove_receipt',
           domain + [legal_cut, removed == confirmations, receipt_disconnected], sat)

    # Two histories can have identical chain and database observations while
    # carrying different off-chain bytes. Each token denotes an entire record.
    # Recovery here means returning the original bytes from retained data.
    for artifact in ('hybrid_detached_approval', 'sit_bip_0102_unmined_signed_child'):
        first, second = Ints(f'{artifact}_first {artifact}_second')
        keep = Bool(f'{artifact}_independent_copy')
        left = If(keep, first, -1)
        right = If(keep, second, -1)
        histories = domain + [legal_cut, removed == confirmations, receipt_disconnected,
                              first >= 0, second >= 0, first != second]
        verify(rows, f'{artifact}_last_copy_deleted_histories_indistinguishable',
               histories + [Not(keep), left == right], sat)
        verify(rows, f'{artifact}_exact_copy_retained_histories_indistinguishable',
               histories + [keep, left == right], unsat)

    print(json.dumps({
        'result': 'PASS', 'checks': rows,
        'scope': 'One cut from the observed tip. The alternative branch omits the old confirming transaction. The record has no other reconstruction source. A bound on one rollback is an input assumption, not an observed Bitcoin finality or storage threshold.',
        'verify_cmd': 'python3 implementation/formal/release_confirmation_depth_retention_z3.py',
    }, sort_keys=True))


if __name__ == '__main__':
    main()
