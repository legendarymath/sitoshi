"""Check sweep fee reservations across confirmation and disconnect within one signer budget."""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

from z3 import And, Bool, If, Int, IntSort, Ints, IsMember, IsSubset, Not, SetSort, Solver, Const, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
ARCHIVE = ROOT / 'implementation/formal/release_block_weight_archive_replay.py'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def proof():
    results = {}

    def check(label, expected, *conditions):
        solver = Solver()
        solver.set(timeout=20000)
        solver.add(*conditions)
        actual = solver.check()
        require(actual == expected, f'{label}: expected {expected}, got {actual}')
        results[label] = str(actual)

    # Each signed approval belongs to one reservation. A successor inherits the
    # histories of the reservations it retires. Every input set is nonempty.
    sets = SetSort(IntSort())
    earlier, retiring, successor = [Const(name, sets) for name in ('earlier', 'retiring', 'successor')]
    point = Int('earlier_input')
    check('successor_conflicts_with_every_inherited_approval', unsat,
          IsMember(point, earlier), IsSubset(earlier, retiring),
          IsSubset(retiring, successor), Not(IsMember(point, successor)))

    # Fold over any number of retired reservations. 'selected' counts fees of
    # a jointly confirmable subset, including fees already paid on that branch.
    selected, booked, next_selected, next_booked = Ints('selected booked next_selected next_booked')
    check('empty_history', unsat, selected == 0, booked == 0, selected > booked)
    check('combine_reservation_bounds', unsat,
          0 <= selected, selected <= booked, 0 <= next_selected,
          next_selected <= next_booked, selected + next_selected > booked + next_booked)

    former, inherited, retained, other_fees, fee, budget = Ints('former inherited retained other_fees fee budget')
    use_new = Bool('branch_includes_successor')
    admissible = And(0 <= inherited, inherited <= former, former <= fee,
                     0 <= other_fees, other_fees <= retained, retained + fee <= budget)
    # If the successor confirms, no inherited approval can confirm with it.
    # Otherwise the jointly confirmable inherited fees fit the old reservations.
    branch_fees = other_fees + If(use_new, fee, inherited)
    check('replacement_preserves_budget_for_either_branch', unsat, admissible, branch_fees > budget)
    check('all_predecessor_fees_can_reach_cap', sat, admissible, Not(use_new),
          former > 0, retained > 0, branch_fees == budget)
    check('successor_and_retained_fees_can_reach_cap', sat, admissible, use_new,
          fee > 0, retained > 0, branch_fees == budget)
    check('signed_reservations_never_shrink_on_replacement', unsat, admissible,
          retained + fee < retained + former)
    return results


class Reservations:
    """Pure host accounting fixture. Each label identifies one distinct approval."""

    def __init__(self, budget):
        self.budget = budget
        self.history = {}
        self.roots = set()

    def booked(self):
        return sum(self.history[key][1] for key in self.roots)

    def reserve(self, label, inputs, fee, retire=()):
        inputs = frozenset(inputs)
        retire = frozenset(retire)
        require(inputs and label not in self.history and fee >= 0, 'invalid request')
        require(retire <= self.roots, 'unknown reservation')
        require(all(self.history[key][0] <= inputs for key in retire), 'incomplete coverage')
        retired_fee = sum(self.history[key][1] for key in retire)
        require(retired_fee <= fee, 'insufficient replacement fee')
        require(self.booked() - retired_fee + fee <= self.budget, 'budget exceeded')
        self.history[label] = (inputs, fee)
        self.roots = (self.roots - retire) | {label}

    def branch_view(self, confirmed):
        # Enumerate every branch-compatible subset of the issued history for
        # this small fixture. A tip observation never edits signing history.
        confirmed = frozenset(confirmed)
        totals = []
        for size in range(len(self.history) + 1):
            for labels in itertools.combinations(self.history, size):
                if not confirmed.issubset(labels):
                    continue
                entries = [self.history[key] for key in labels]
                if any(left[0] & right[0] for left, right in itertools.combinations(entries, 2)):
                    continue
                totals.append(sum(entry[1] for entry in entries))
        require(totals, 'incompatible confirmations')
        require(max(totals) <= self.booked() <= self.budget, 'branch exceeds reservations')
        return {'confirmed': sorted(confirmed), 'maximum_total_fee_sat': max(totals),
                'available_to_sign_sat': self.budget - self.booked()}


def expect_refusal(ledger, reason, *request):
    before = (dict(ledger.history), set(ledger.roots))
    try:
        ledger.reserve(*request)
    except ValueError as exc:
        require(str(exc) == reason, f'unexpected refusal: {exc}')
        require(before == (ledger.history, ledger.roots), 'refusal changed reservations')
        return
    raise ValueError(f'expected refusal: {reason}')


def branch_fixture():
    # Reuse the measured fee amounts. The merge, tip sequence and extra budget
    # below are synthetic proof controls, not transactions observed on regtest.
    ledger = Reservations(10280)
    ledger.reserve('A', [1, 2], 2000)
    ledger.reserve('B', [3, 4], 8280)
    expect_refusal(ledger, 'incomplete coverage', 'partial', [1, 3, 4], 10280, ['A', 'B'])
    expect_refusal(ledger, 'insufficient replacement fee', 'lower', [1, 2, 3, 4], 10279, ['A', 'B'])
    ledger.reserve('AB', [1, 2, 3, 4], 10280, ['A', 'B'])
    tips = [(), ('A',), ('A', 'B'), ('A',), (), ('AB',), ('AB',), ()]
    views = []
    for tip in tips:
        view = ledger.branch_view(tip)
        require(view['maximum_total_fee_sat'] == 10280 and view['available_to_sign_sat'] == 0,
                'full-budget boundary changed')
        expect_refusal(ledger, 'budget exceeded', 'extra', [5], 1)
        views.append(view)

    # Positive control: genuine headroom can be signed on a branch. That new
    # approval remains chargeable even after its branch is disconnected.
    spare = Reservations(100)
    spare.reserve('old', [1], 40)
    spare.reserve('replacement', [1, 2], 60, ['old'])
    require(spare.branch_view(['old'])['available_to_sign_sat'] == 40, 'wrong headroom')
    spare.reserve('issued_on_first_branch', [3], 40)
    after_disconnect = spare.branch_view([])
    alternate = spare.branch_view(['replacement', 'issued_on_first_branch'])
    require(after_disconnect['available_to_sign_sat'] == 0 and alternate['maximum_total_fee_sat'] == 100,
            'approval issued on disconnected branch was lost')
    expect_refusal(spare, 'budget exceeded', 'one_more', [4], 1)
    return {'full_budget_views': views, 'after_disconnect': after_disconnect, 'alternate_branch': alternate}


SECTION = '''// BEGIN release-editor sweep-confirmation-budget
= Sweep signer fees across confirmations

Turn 384 mined two disjoint deposit sets with fees of 2,000 and 8,280 sat. Together they exhausted the host signer's 10,280-sat budget. Turn 385 proved the fee ceiling for replacements spending one fixed deposit set. The case below extends the accounting argument to approvals with overlapping inputs and a changing chain tip.

For review under SIT-BIP-0102 and SIT-BIP-0103, keep a reservation for each issued approval under the owner's budget. A replacement may take over selected reservations when it spends every input in each selected reservation and its fee covers the sum of their reserved fees. Charge all other reservations in full. Commit the updated reservation before releasing the signature. The signer must derive the fee and signing digest from the reviewed transaction and authenticated prevouts.

Under this conservative rule a confirmation returns zero sat to the available signing budget. A disconnect also returns zero sat. A wallet may update its display of confirmed fees independently. It must retain reservations for approvals issued while a disconnected branch was active. If an older approval confirms, a separately signed approval on disjoint inputs may still confirm alongside it.

The formal check bounds the total fee of any set of issued approvals that can confirm together within one budget. It assumes nonempty input sets, exact input and fee binding, and signing history that survives restarts and chain changes. Turn 384 exercised host process recovery with disjoint cohorts. Physical storage rollback, budget renewal and device enforcement remain open. Both sweep proposals remain under review.
// END release-editor sweep-confirmation-budget
'''


def check_draft(update):
    original = DRAFT.read_bytes()
    section = SECTION.encode('utf-8')
    marker = b'// BEGIN release-editor sweep-confirmation-budget'
    if marker in original:
        require(original.count(marker) == 1 and section in original, 'existing review section differs')
        candidate = original
    else:
        candidate = original.rstrip(b'\r\n') + b'\n\n' + section
    with tempfile.NamedTemporaryFile(prefix='.sweep-budget-', suffix='.typ', dir=DRAFT.parent, delete=False) as tmp:
        tmp.write(candidate)
        source = Path(tmp.name)
    try:
        with tempfile.TemporaryDirectory() as build:
            pdf = Path(build) / 'review.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)], cwd=ROOT, check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'private build did not produce a PDF')
        require(DRAFT.read_bytes() == original, 'working draft changed during verification')
        if update and candidate != original:
            os.chmod(source, stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(source, DRAFT)
    finally:
        source.unlink(missing_ok=True)
    return hashlib.sha256(candidate).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    results = proof()
    views = branch_fixture()
    # The archive driver compares fresh block-weight data with the repository
    # baseline and runs its external and Sitoshi-original formal controls.
    subprocess.run([sys.executable, str(ARCHIVE)], cwd=ROOT, check=True)
    draft_hash = check_draft(args.update_draft)
    print(json.dumps({'schema': 'sitoshi/release/sweep-confirmation-budget/1', 'z3': results,
                      'synthetic_branch_fixture': views, 'archive_replay': 'passed',
                      'verified_draft_sha256': draft_hash, 'public_release_requested': False}, sort_keys=True))


if __name__ == '__main__':
    main()
