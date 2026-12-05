"""Check the change range assumed by the 0102 recipient-approval proof.

Run without arguments for the formal and benchmark checks. --update-draft also
builds a private Typst candidate and installs the verified source in the draft.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

from z3 import And, Bool, If, Int, Ints, Not, Or, Solver, sat, unsat


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
LABEL = '<release-change-recovery-range>'


def check(name, conditions, expected, results):
    solver = Solver()
    solver.add(*conditions)
    actual = solver.check()
    if actual != expected:
        detail = str(solver.model()) if actual == sat else str(actual)
        raise ValueError(f'{name}: expected {expected}, got {detail}')
    results[name] = str(actual)


def prove_range():
    # Same seed, network, descriptor and branch. An inclusive limit of -1
    # denotes an empty range. Membership is exact script recognition in this
    # model. Child index alone is insufficient to establish wallet ownership.
    signing_last, restored_last, index, amount = Ints('signing_last restored_last index amount')
    matches_descriptor = Bool('matches_descriptor')
    domain = [signing_last >= -1, restored_last >= -1, index >= 0, amount >= 0]
    omitted = And(matches_descriptor, index <= signing_last)
    recovered = And(matches_descriptor, index <= restored_last)
    results = {}
    check('contained_range_recognizes_every_omitted_output',
          domain + [signing_last <= restored_last, omitted, Not(recovered)], unsat, results)
    # Construct the first missing child for every strictly wider signing range.
    check('wider_range_always_has_a_first_missing_child',
          domain + [signing_last > restored_last, index == restored_last + 1,
                    matches_descriptor, Not(And(omitted, Not(recovered)))], unsat, results)
    check('last_child_is_included', domain + [index == restored_last, index == signing_last,
          matches_descriptor, omitted, recovered, amount > 0], sat, results)
    check('different_descriptor_is_displayed_even_at_an_in_range_index',
          domain + [Not(matches_descriptor), index <= signing_last, omitted], unsat, results)

    # Fold by recipient, allowing repeated scripts and either output order.
    # reviewed and needed refer to the same serialized prefix. The needed
    # total includes every output the restored profile does not recognize.
    reviewed, needed = Ints('reviewed needed')
    same_recipient = Bool('same_recipient')
    displayed_add = If(And(same_recipient, Not(omitted)), amount, 0)
    needed_add = If(And(same_recipient, Not(recovered)), amount, 0)
    check('empty_recipient_totals', [reviewed == 0, needed == 0, reviewed < needed], unsat, results)
    check('per_recipient_fold_preserves_coverage', domain + [signing_last <= restored_last,
          reviewed >= needed, reviewed + displayed_add < needed + needed_add], unsat, results)
    check('range_expansion_changes_classification_without_changing_transaction',
          domain + [signing_last == 2, restored_last == 1, index == 2, matches_descriptor,
                    same_recipient, amount > 0, displayed_add == 0, needed_add == amount], sat, results)

    # Prior Core receipt, Turn 515. These are archived display totals. This
    # subtraction is an accounting check, not a second Core measurement.
    narrow_view = 4_999_998_000
    wide_view = 70_000
    difference = narrow_view - wide_view
    unchanged_rows = {'change_first': 70_000, 'change_last': 70_000,
                      'two_recipients': 4_999_998_000}
    if difference != 4_999_928_000:
        raise ValueError('Turn 515 display difference changed')
    return results, {'indices_0_to_1_sat': narrow_view, 'indices_0_to_2_sat': wide_view,
                     'reclassified_sat': difference, 'same_under_both_ranges_sat': unchanged_rows}


def run(args):
    result = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if result.returncode:
        raise RuntimeError(f'{args[0]} exited {result.returncode}\n{result.stdout[-2000:]}\n{result.stderr[-3000:]}')
    return result.stdout


SECTION = '''= Seed recovery and change review <release-change-recovery-range>

SIT-BIP-0102. Turn 515 used Bitcoin Core 28 to compare two restored descriptor ranges on the same mined outputs. With internal indices 0 through 1, the wallet displayed 4,999,998,000 sat on the boundary transaction. With indices 0 through 2, it displayed 70,000 sat. The 4,999,928,000-sat difference went to internal index 2. Both ranges displayed 70,000 sat in the change-first and change-last controls and 4,999,998,000 sat in the two-recipient control. These are amounts presented for review. The transaction bytes and payments were identical across the two views.

For a fixed seed, network, descriptor and branch, suppose both profiles recognize contiguous child indices starting at zero. The signer can omit every output it recognizes as change and guarantee recognition after seed restore exactly when its last recognized index is at most the restore profile’s last index. If signing extends farther, the very next child beyond the restore limit witnesses the gap. Under containment, summing outputs for each recipient preserves review coverage even when the same script appears more than once. The formal check models exact script recognition. Turn 516 separately proved the confirmed-payment bound assuming a trusted classifier and preservation of every external output on a fee bump.

The executable R5.2 result from Turn 512 covers payment counts across 600 restore schedules. Independent signer verification of seed-derived change and the destination and amount of every external output remains open. Turn 515 supplies a Bitcoin Core classification control for that test.

SIT-BIP-0103. In Turn 508, Bitcoin Core 28 mined the witness released by the frozen R8 signer at 4,150 WU with a 10,280-sat fee. The proposal validator checked the ML-DSA spending rule. With the current, earlier and empty stores, Device8 refused fresh enrollment of confirmed change before producing another signature. The proposal remains under review pending Red-Team disposition.
'''


def update_draft():
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    normalized = source.replace('\r\n', '\n')
    if LABEL in normalized and (normalized.count(LABEL) != 1 or SECTION not in normalized):
        raise ValueError('Existing labeled section differs from this receipt. Preserve it for reconciliation.')
    if LABEL in normalized:
        candidate = original
    else:
        newline = '\r\n' if b'\r\n' in original else '\n'
        candidate = original + (newline * 2 + SECTION.replace('\n', newline)).encode('utf-8')
    # Keep the candidate beside the source so relative imports resolve exactly
    # as they do for the real draft. The private PDF lives outside releases/.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.change-range-', suffix='.typ', delete=False) as f:
        temp_source = Path(f.name)
    try:
        temp_source.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as directory:
            pdf = Path(directory) / 'private-preview.pdf'
            options = ['--root', str(ROOT), '--input', 'version=v0.4']
            run(['typst', 'compile', *options, str(temp_source), str(pdf)])
            headings = json.loads(run(['typst', 'query', *options, str(temp_source), LABEL]))
            if len(headings) != 1 or headings[0].get('func') != 'heading':
                raise ValueError('Private build did not include the archival section exactly once')
            pdf_bytes = pdf.read_bytes()
            if not pdf_bytes.startswith(b'%PDF-') or not pdf_bytes.rstrip().endswith(b'%%EOF'):
                raise ValueError('Incomplete private PDF')
            private_hash = hashlib.sha256(pdf_bytes).hexdigest()
        if DRAFT.read_bytes() != original:
            raise RuntimeError('The archival draft changed during verification. Retry against the new source.')
        if candidate != original:
            temp_source.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(temp_source, DRAFT)
        return {'draft': 'updated' if candidate != original else 'already current',
                'source_sha256': hashlib.sha256(candidate).hexdigest(), 'private_pdf_sha256': private_hash}
    finally:
        temp_source.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    proofs, fixture = prove_range()
    # Use the repository's existing clean-generation comparator and its external
    # and original proof replays. It checks data independently of timestamps.
    replay = run([sys.executable, str(ROOT / 'implementation/formal/release_block_weight_archive_replay.py')])
    evidence = {'schema': 'sitoshi/release-change-recovery-range/1', 'z3': proofs,
                'prior_core_receipt_turn_515': fixture, 'archive_replay_output': replay.strip(),
                'vote': 'WORKING', 'public_release_requested': False}
    if args.update_draft:
        evidence['private_build'] = update_draft()
    print(json.dumps(evidence, sort_keys=True))


if __name__ == '__main__':
    main()
