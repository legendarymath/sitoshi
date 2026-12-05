"""Check fee-decision equivalence for mixed checkpoint and history recovery.

The induction is over a finite acyclic spend history. An input names the same
Bitcoin outpoint on both paths. A checkpoint is usable only after the caller
has established the S8 lineage and the S9 issuer's exact residual. Both paths
use the same S10 output allocation. The solver does not establish those facts
about a signer, authenticate a Bitcoin transaction, or prove the split formula.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from z3 import And, Bool, BoolSort, Function, If, Implies, Int, IntSort, Ints, Or, Solver, sat, unsat


ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation' / 'formal'
DRAFT = ROOT / 'specs' / 'drafts' / 'SIT-BIP-0001.typ'
LABEL = 'v04-mixed-checkpoint-history'
SECTION = '''

== Restoring a sweep from partial checkpoints <v04-mixed-checkpoint-history>

A signer restoring SIT-BIP-0102 or SIT-BIP-0103 may have a checkpoint for one change branch and the transaction history for another. In Turn 431, branches of 4 and 40 transactions rejoined. A checkpoint on the long branch alone required 3,091 bytes and six parent records. Checkpointing both branches required 5,130 bytes and two parent records. All four recovery choices refused a join fee of 6,081 sat. These packet sizes apply to the Turn 431 encoding.

The amount certified by a checkpoint matters. In Turn 432, individually authenticated output allowances allowed compatible children of one 32-output parent to claim 264,960 sat against 8,280 sat remaining. Under proposed rule S10, each reviewer takes the authenticated parent total and computes the allowance for the exact output index from the same stripped parent. The tested outputs together received 8,280 sat at fanouts of 2, 8 and 32. At fanout 32 the total-only receipt occupied 2,428 bytes. Turn 431 did not measure recovery packets with that replacement encoding.

The release Z3 check establishes a conditional result for finite transaction histories. Start with the same enrollment. At each input, an authenticated checkpoint must identify the exact spending lineage and parent and report the residual obtained by replaying its history. A reviewer that uses the same output-allocation rule then obtains the same input allowance by either route. Summing those allowances and subtracting the transaction fee preserves the decision at the next join. A separate conservation step assumes compatible spends, consumption of each live outpoint once and allocation of at most the residual to change. Under those conditions, accumulated fees plus live allowances stay within the enrolled cap.

The issuer must still establish the residual it signs. The proof does not check firmware, Bitcoin chain membership or the output-allocation implementation. S8, S9 and S10 still require an integrated signer replay and Red-Team review. The T-002 predicate also remains unresolved.
'''


def proof():
    checks = {}

    def check(name, expected, *conditions):
        solver = Solver()
        solver.set(timeout=10000)
        solver.add(*conditions)
        result = solver.check()
        if result != expected:
            detail = solver.model() if result == sat else solver.reason_unknown() if result != unsat else 'unsatisfiable'
            raise RuntimeError(f'{name}: expected {expected}, got {result} ({detail})')
        checks[name] = str(result)

    # Integer identifiers stand for exact byte identities. The same pure
    # function is used by both paths. No ordering of identifiers is assumed.
    key, parent, output = Ints('enrollment stripped_parent vout')
    ck_key, ck_parent, ck_total = Ints('checkpoint_key checkpoint_parent checkpoint_total')
    canonical = Function('output_allowance', IntSort(), IntSort(), IntSort(), IntSort(), IntSort())
    authenticated = Function('authenticated', IntSort(), IntSort(), IntSort(), BoolSort())
    history_total, replay_total = Ints('history_total replay_total')
    use_checkpoint = Bool('use_checkpoint')
    # The issuance contract is quantified by induction at each chosen node:
    # the authenticated residual for this enrollment and parent equals replay.
    usable = And(ck_key == key, ck_parent == parent, authenticated(ck_key, ck_parent, ck_total))
    issuer_contract = Implies(And(authenticated(ck_key, ck_parent, ck_total), ck_key == key, ck_parent == parent), ck_total == history_total)
    history_share = canonical(key, parent, output, history_total)
    restored_share = If(use_checkpoint, canonical(ck_key, ck_parent, output, ck_total), canonical(key, parent, output, replay_total))
    route = [Implies(use_checkpoint, usable), Implies(use_checkpoint == False, replay_total == history_total), issuer_contract]
    check('output_differs_after_either_route', unsat, *route, restored_share != history_share)
    for route_name, selected in [('history', False), ('checkpoint', True)]:
        check(route_name + '_can_supply_positive_allowance', sat, *route, use_checkpoint == selected, history_total == 8280, history_share == 2899, restored_share == 2899)

    cap, enrolled = Ints('cap enrolled_allowance')
    check('root_base_differs', unsat, cap >= 0, enrolled == cap, enrolled != cap)
    # Fold the same transaction's distinct inputs in serialization order. The
    # output lemma supplies equality of the next pair of input allowances.
    hist_sum, mixed_sum, hist_in, mixed_in, fee = Ints('hist_sum mixed_sum hist_in mixed_in fee')
    check('empty_input_fold_differs', unsat, hist_sum == 0, mixed_sum == 0, hist_sum != mixed_sum)
    check('input_fold_step_differs', unsat, hist_sum == mixed_sum, hist_in == mixed_in, hist_sum + hist_in != mixed_sum + mixed_in)
    def allowed(amount):
        return And(fee >= 0, fee <= amount)
    check('join_decision_or_accepted_residual_differs', unsat, hist_sum == mixed_sum, Or(allowed(hist_sum) != allowed(mixed_sum), And(allowed(hist_sum), hist_sum - fee != mixed_sum - fee)))
    # A scalar view of the live UTXO frontier. Unspent siblings survive a
    # transition. Only the balances of consumed inputs may fund the fee and
    # new change. Mutually exclusive replacements take separate transitions.
    paid, consumed, siblings, change = Ints('paid consumed siblings change')
    step = [cap >= 0, paid >= 0, consumed >= 0, siblings >= 0, paid + consumed + siblings <= cap, fee >= 0, fee <= consumed, change >= 0, change <= consumed - fee]
    check('frontier_exceeds_enrollment_after_step', unsat, *step, paid + fee + siblings + change > cap)
    check('entire_remaining_allowance_spendable', sat, *step, cap == 10280, paid == 2000, consumed == 8280, fee == consumed, paid + fee == cap)
    check('one_sat_over_remaining_refused', unsat, *step, cap == 10280, paid == 2000, fee == 8281)
    return checks


def digest(data):
    return hashlib.sha256(data).hexdigest()


def replay(filename):
    script = FORMAL / filename
    result = subprocess.run([sys.executable, '-B', str(script)], cwd=ROOT, stdout=subprocess.PIPE, check=True, timeout=90)
    return {'file': filename, 'source_sha256': digest(script.read_bytes()), 'stdout_sha256': digest(result.stdout)}


def archive():
    original = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in original else '\n'
    section = SECTION.replace('\n', newline).encode('utf-8')
    marker = ('<' + LABEL + '>').encode('ascii')
    if marker in original and (original.count(marker) != 1 or original.count(section) != 1):
        raise ValueError('The marked section has been edited. Preserve it for reconciliation.')
    candidate = original if marker in original else original + section
    # Keep the candidate beside the draft so relative imports resolve as in
    # the archival source. Compile and query the entire document before edit.
    with tempfile.TemporaryDirectory() as work:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
            source = Path(tmp.name)
        try:
            source.write_bytes(candidate)
            pdf = Path(work) / 'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)], cwd=ROOT, check=True, timeout=60)
            queried = subprocess.check_output(['typst', 'query', '--root', str(ROOT), str(source), marker.decode('ascii')], cwd=ROOT, timeout=60)
            headings = json.loads(queried)
            if len(headings) != 1 or headings[0].get('func') != 'heading':
                raise ValueError('Private document must contain the new heading exactly once')
            rendered = pdf.read_bytes()
            if not rendered.startswith(b'%PDF-'):
                raise ValueError('Private compile produced no PDF header')
            if DRAFT.read_bytes() != original:
                raise RuntimeError('Draft changed during verification. Retry against the new source.')
            if candidate != original:
                shutil.copymode(DRAFT, source)
                os.replace(source, DRAFT)
            return {'updated': candidate != original, 'draft_sha256': digest(candidate), 'private_pdf_sha256': digest(rendered), 'private_pdf_bytes': len(rendered), 'public_release_requested': False}
        finally:
            source.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true', help='replay repository benchmarks and verify the private draft')
    args = parser.parse_args()
    record = {'schema': 'sitoshi/release/mixed-checkpoint-history/1', 'checks': proof(), 'historical_measurement_turns': [431, 432]}
    if args.archive:
        record['replays'] = [replay(name) for name in ('release_stark_proof_size_frontier_z3.py', 'release_s8_checkpoint_induction_z3.py', 'release_block_weight_archive_replay.py')]
        record['archive'] = archive()
    print(json.dumps(record, sort_keys=True))


if __name__ == '__main__':
    main()
