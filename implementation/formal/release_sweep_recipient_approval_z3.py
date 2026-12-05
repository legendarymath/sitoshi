"""Check the proposed wallet approval rule and optionally update the private Typst draft."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
LABEL = 'sweep-recipient-approval-bound'
SECTION = '''
== How much did the owner approve for each recipient? <sweep-recipient-approval-bound>

SIT-BIP-0102 R5.2 derives its payment label from the signer's sealed approval log. Turn 512 checked 17 pinned outcomes and validated 39 signed releases. Across 600 sampled restore and rollback schedules, the device recorded zero violations of the tested payment-count rule. The release question also concerns the value of every output on the owner's screen. Turn 509 established that checking the first payment alone leaves the change destination unaccounted for.

The proposed wallet rule counts every output to a script the signer cannot independently recognize as its own. A NEW approval displays each such destination and amount, including repeated destinations. A BUMP preserves the exact nonempty input set, every output script in order and every external amount. Only recognized change may decrease. A RESEND refers to an authenticated prior release. After log loss, a request without an authenticated predecessor needs a fresh NEW approval.

Under these assumptions, each recipient's total in any set of spends that confirm together is at most the total authorized for that recipient on NEW screens. Each replacement inherits the original recipient amounts. Two spends descended from the same approval share an input, so at most one can contribute to the confirmed total. This argument assumes authentic approval history, correct change recognition and an accurate device display. Fee authorization is a separate signer check. Independent review of these conditions in the executable 0102 signer remains open.

Turn 511 measured 1,489 serialized bytes and 3,376 weight units for each of two offline Taproot alternatives. The descriptor rescan found neither before broadcast. After confirmation it recovered the exact mined bytes of the original. A wallet restoring its approval history therefore needs evidence of offline releases beyond what this chain scan supplied.

For SIT-BIP-0103, Turn 508 completed the integrated Device8 regtest. Core 28 mined the exact released witness at 4,150 weight units and a fee of 10,280 satoshis. The proposal validator checked ML-DSA. Core checked inclusion. Device8 issued zero new change-enrollment signatures with the current store, an earlier store or an empty store. Independent Red-Team disposition of that receipt remains pending at this checkpoint.
'''


def digest(data):
    return hashlib.sha256(data).hexdigest()


def prove(name, constraints, expected, receipt):
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(*constraints)
    actual = solver.check()
    if actual != expected:
        raise RuntimeError(f'{name}: expected {expected}, got {actual}')
    receipt[name] = str(actual)


def recipient_proof():
    receipt = {}
    integer = z3.IntSort()
    own = z3.Array('seed_recognizes_script', integer, z3.BoolSort())
    recipient, script, replacement_script = z3.Ints('recipient script replacement_script')
    before, after = z3.Ints('before_amount after_amount')
    prefix, new_prefix = z3.Ints('old_prefix_sum new_prefix_sum')
    reviewed = [before >= 0, after >= 0, replacement_script == script,
                z3.If(own[script], after <= before, after == before)]

    def paid_to(destination, value):
        return z3.If(z3.And(destination == recipient, z3.Not(own[destination])), value, 0)

    # Both folds start at zero. This step applies to every output position,
    # including a second or later output that pays the same script.
    prove('recipient_sum_fold_step', reviewed + [prefix == new_prefix,
          prefix + paid_to(script, before) != new_prefix + paid_to(replacement_script, after)],
          z3.unsat, receipt)
    prove('external_payment_and_smaller_owned_change_are_feasible',
          reviewed + [own[script], after < before, z3.Not(own[recipient]), recipient != script],
          z3.sat, receipt)
    prove('repeated_recipient_counts_both_outputs',
          [script == recipient, z3.Not(own[script]), before > 0, after > 0,
           paid_to(script, before) + paid_to(script, after) != before + after],
          z3.unsat, receipt)

    inputs = z3.SetSort(integer)
    original, previous, current, sibling = z3.Consts('original previous current sibling', inputs)
    approved, previous_paid, current_paid = z3.Ints('approved previous_paid current_paid')
    # NEW establishes the base by recording exactly what was displayed. An
    # authenticated predecessor supplies the induction hypothesis after restore.
    prove('replacement_inherits_root_inputs_and_recipient_amount',
          [previous == original, previous_paid == approved,
           current == previous, current_paid == previous_paid,
           z3.Or(current != original, current_paid != approved)], z3.unsat, receipt)
    outpoint = z3.Int('one_root_input')
    disjoint = z3.SetIntersect(current, sibling) == z3.EmptySet(integer)
    prove('one_approval_cannot_supply_two_confirmed_spends',
          [z3.IsMember(outpoint, original), current == original,
           sibling == original, disjoint], z3.unsat, receipt)
    prove('two_distinct_approvals_can_both_confirm',
          [current == z3.SetAdd(z3.EmptySet(integer), 0),
           sibling == z3.SetAdd(z3.EmptySet(integer), 1), disjoint], z3.sat, receipt)

    # For any finite confirmation set, remove the distinct backing approval
    # when visiting its spend. Unused NEW approvals have nonnegative amounts.
    confirmed, unused, total = z3.Ints('confirmed unused total_new_approved')
    prove('recipient_budget_induction_base', [total >= 0, confirmed == 0, unused == total,
          z3.Or(unused < 0, confirmed + unused != total)], z3.unsat, receipt)
    prove('recipient_budget_induction_step', [confirmed + unused == total,
          approved >= 0, unused >= approved, current_paid == approved,
          z3.Or(unused - approved < 0,
                confirmed + current_paid + (unused - approved) != total,
                confirmed + current_paid > total)], z3.unsat, receipt)
    return receipt


def taproot_size_control():
    # Reconstruct the field widths independently of the regtest's serializer.
    # This corroborates its size measurement. Transaction identity requires raw bytes.
    count = 13
    input_bytes = 32 + 4 + 1 + 4
    output_bytes = 8 + 1 + 34
    stripped = 4 + 1 + count * input_bytes + 1 + 2 * output_bytes + 4
    witness = 2 + count * (1 + 1 + 64)
    raw = stripped + witness
    weight = 4 * stripped + witness
    if (raw, weight) != (1489, 3376):
        raise ValueError('Independent Taproot size control differs from the Turn 511 Core receipt')
    return {'stripped_bytes': stripped, 'witness_including_marker_and_flag': witness,
            'serialized_bytes': raw, 'weight_wu': weight, 'source_turn': 511}


def run(args):
    return subprocess.run(args, cwd=ROOT, text=True, capture_output=True,
                          check=True, timeout=120).stdout


def stage_draft():
    initial = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in initial else '\n'
    addition = SECTION.replace('\n', newline).encode('utf-8')
    marker = ('<' + LABEL + '>').encode('ascii')
    if marker in initial and (addition not in initial or initial.count(marker) != 1):
        raise RuntimeError('The receipt section already exists with different text; preserve the editor revision')
    candidate = initial if marker in initial else initial + newline.encode('ascii') + addition
    with tempfile.TemporaryDirectory() as outdir:
        pdf = Path(outdir) / 'private-check.pdf'
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='release-recipient-',
                                         suffix='.typ', delete=False) as handle:
            source = Path(handle.name)
            handle.write(candidate)
        try:
            run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)])
            headings = json.loads(run(['typst', 'query', '--root', str(ROOT), str(source),
                                       '<' + LABEL + '>']))
            if len(headings) != 1 or headings[0].get('func') != 'heading':
                raise RuntimeError('Expected one recipient-approval heading in the compiled document')
            private_hash = digest(pdf.read_bytes())
            if DRAFT.read_bytes() != initial:
                raise RuntimeError('The archival draft changed during verification')
            if initial != candidate:
                source.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
                os.replace(source, DRAFT)
            return {'private_pdf_sha256': private_hash, 'draft_sha256': digest(candidate),
                    'draft_updated': initial != candidate}
        finally:
            source.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    external = ROOT / 'implementation/formal/migration_destination_binding_z3.py'
    external_output = run([sys.executable, '-B', str(external)])
    receipt = {'schema': 'sitoshi/release-sweep-recipient-approval/1',
               'external_proof': {'file': external.name, 'source_sha256': digest(external.read_bytes()),
                                  'stdout': external_output.strip()},
               'original_proof': recipient_proof(), 'turn_511_size_control': taproot_size_control(),
               'scope': 'Conditional wallet rule over one chain history and a fixed trusted change classifier. Device UI, log provenance and fee assent are assumptions or separate checks.',
               'vote': 'WORKING'}
    if args.update_draft:
        receipt['archive'] = stage_draft()
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()
