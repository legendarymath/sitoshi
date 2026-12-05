'''Check the fee ceiling inherited by replacements of one approved 0102 sweep.'''
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from z3 import Bool, If, Int, Ints, Solver, sat, unsat


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
REPLAY = ROOT / 'implementation/formal/release_block_weight_archive_replay.py'
RECEIPT = ROOT / 'benchmarks/sweep_repeated_recipient_fee_bump.json'
TURN_520_SHA = 'a657fe73125ce3e5b3e961e41fdef342a8bf391b1015337b2fec4239d710accd'
MARKER = '// release-0102-replacement-change-floor-v1'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check(results, name, expected, *conditions):
    solver = Solver()
    solver.add(*conditions)
    actual = solver.check()
    if actual != expected:
        detail = solver.model() if actual == sat else solver.reason_unknown()
        raise ValueError(f'{name}: expected {expected}, got {actual}, {detail}')
    results[name] = str(actual)


def prove():
    results = {}
    funding, external, initial_change, prior_change, change, cap = Ints(
        'funding external initial_change prior_change change cap')
    # The wallet authenticates the same prevouts for this family and preserves
    # the reviewed external output vector. Each change amount is a sum over
    # all outputs the device can recover under the agreed descriptor range.
    initial_fee = funding - external - initial_change
    prior_fee = funding - external - prior_change
    fee = funding - external - change
    valid = [funding >= 0, external >= 0, initial_change >= 0, change >= 0,
             initial_fee >= 0, initial_fee <= cap, fee >= 0]
    initial_floor = initial_change - (cap - initial_fee)
    prior_floor = prior_change - (cap - prior_fee)
    retained = change >= If(initial_floor > 0, initial_floor, 0)

    check(results, 'change_floor_accepts_every_valid_fee_through_cap', unsat,
          *valid, fee <= cap, retained == False)
    check(results, 'change_floor_rejects_every_fee_over_cap', unsat,
          *valid, fee > cap, retained)
    check(results, 'any_approved_intermediate_has_the_same_floor', unsat,
          *valid, prior_change >= 0, prior_fee >= 0, prior_fee <= cap,
          prior_floor != initial_floor)
    check(results, 'zero_change_can_be_authorized', sat,
          *valid, initial_change > 0, change == 0, fee == cap, retained)

    # Induction over the outputs in wire order. Each occurrence contributes
    # its value, including the second occurrence of an identical script.
    prefix, paid, owned, value = Ints('prefix paid owned value')
    is_change = Bool('is_recoverable_change')
    next_paid = paid + If(is_change, 0, value)
    next_owned = owned + If(is_change, value, 0)
    check(results, 'output_partition_step', unsat,
          prefix == paid + owned, paid >= 0, owned >= 0, value >= 0,
          prefix + value != next_paid + next_owned)

    # Concrete arithmetic controls. Only the three external output amounts
    # and mined fee are taken from Turn 520. Funding and the ceiling below
    # are chosen for this model and are not attributed to the Core wallet.
    fixture = [funding == 40000, external == sum((7000, 11000, 7000)),
               initial_fee == 1000, cap == 5000]
    rows = {}
    for requested_fee in (4999, 5000, 5001):
        decision = requested_fee <= 5000
        conditions = [*valid, *fixture, fee == requested_fee]
        check(results, f'fee_{requested_fee}_reachable', sat, *conditions)
        check(results, f'fee_{requested_fee}_opposite_decision', unsat,
              *conditions, retained != decision)
        rows[requested_fee] = 'allow' if decision else 'refuse'
    return results, rows


def replay_archive():
    # This repository entry point regenerates the benchmark in isolation and
    # invokes its external migration and original Sitoshi formal controls.
    run = subprocess.run([sys.executable, str(REPLAY)], cwd=ROOT, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if run.returncode:
        raise RuntimeError(f'Archived benchmark replay failed:\n{run.stdout[-4000:]}')
    if 'PASS archived block-weight data, two clean generations, external and original proof replays' not in run.stdout:
        raise RuntimeError(f'Archive completion record missing:\n{run.stdout[-2000:]}')
    return run.stdout.strip().splitlines()[-1]


def turn_520_source():
    if not RECEIPT.is_file():
        return 'verified Turn 520 transcript; dataset unavailable for local hash comparison'
    digest = sha(RECEIPT.read_bytes())
    if digest == TURN_520_SHA:
        return f'Turn 520 dataset SHA-256 matched: {digest}'
    return f'verified Turn 520 transcript; current dataset has a different SHA-256: {digest}'


def update_draft():
    original = DRAFT.read_bytes()
    section = '''
// release-0102-replacement-change-floor-v1
== SIT-BIP-0102 wallet review: the fee ceiling on a replacement

Turn 520 reported a mined fee of 5,000 sat. The receiving wallet recorded two 7,000-sat outputs to one address, at positions 0 and 3, and an 11,000-sat output to another address. Both occurrences count when the signer totals external payments.

For one NEW approval, let the owner approve an absolute fee ceiling. A replacement must spend the same authenticated prevouts and preserve the ordered external outputs and their amounts. Sum every output classified as change under the trusted recovery rule. The minimum change the signer must retain equals the initially reviewed change minus the unused fee allowance, with a lower bound of zero. The unused allowance at NEW equals the ceiling minus the initial fee.

The release model proves this change test accepts exactly the valid fees through the ceiling. Recomputing the minimum from any authorized intermediate replacement gives the same minimum when the signer keeps the original ceiling. In the arithmetic control, a 5,000-sat ceiling permits 4,999 and 5,000 sat and refuses 5,001 sat. The control uses the mined fee as an example ceiling. Turn 520 did not measure owner assent to that ceiling.

The proof assumes authenticated input amounts, complete output classification, and a ceiling traceable to the owner's NEW approval. A restored signer that cannot authenticate that approval needs fresh owner review before using the replacement allowance. Turn 518's audit stopped during receipt parsing. Executable signer enforcement and independent Red-Team disposition remain open at this checkpoint.
'''
    encoded = section.encode('utf-8')
    if MARKER.encode() in original:
        if encoded.strip() not in original:
            raise ValueError('Existing fee-ceiling section differs; preserve editorial changes')
        candidate = original
    else:
        candidate = original + b'\n' + encoded
    # Compile beside the real source so relative includes resolve identically.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
        trial = Path(stream.name)
    try:
        trial.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as directory:
            pdf = Path(directory) / 'private-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(trial), str(pdf)],
                           cwd=ROOT, check=True)
            pdf_digest = sha(pdf.read_bytes())
        if DRAFT.read_bytes() != original:
            raise RuntimeError('Draft changed during private compilation; preserve newer source')
        if candidate != original:
            shutil.copymode(DRAFT, trial)
            os.replace(trial, DRAFT)
        return {'draft_sha256': sha(candidate), 'private_pdf_sha256': pdf_digest,
                'draft_changed': candidate != original}
    finally:
        trial.unlink(missing_ok=True)


def main():
    results, rows = prove()
    archive = replay_archive()
    source = turn_520_source()
    build = update_draft()
    print(json.dumps({'schema': 'sitoshi/0102-replacement-change-floor/1',
                      'z3': results, 'fee_controls_sat': rows, 'archive': archive,
                      'turn_520_source': source, 'private_build': build,
                      'scope': 'One replacement family with authenticated prevouts, fixed external outputs, trusted change recognition and an authenticated ceiling. Signer integration remains open.',
                      'vote': 'WORKING'}, sort_keys=True))


if __name__ == '__main__':
    main()
