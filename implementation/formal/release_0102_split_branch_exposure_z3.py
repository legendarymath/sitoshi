"""Check the fee bound for a pinned split receipt and archive Turns 574–575."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from z3 import If, Ints, Not, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
REPLAY = ROOT / 'implementation/formal/release_block_weight_archive_replay.py'

# Transcribed projection of Turn 575's successful RunPod output. The output
# reports the combined child fee. The per-child fees are derived below.
TURN_575 = {
    'base_mined_fees_sat': 4000,
    'branch_allowances_sat': [1666, 1665],
    'child_mined_fees_sat': 3331,
    'owner_cap_sat': 7331,
    'total_mined_fees_sat': 7331,
    'wallet_return_sat': 292669,
}

HEADING = '== Fee approval after a split of sweep change'
SECTION = '''== Fee approval after a split of sweep change

Turn 575 tested a single pinned split receipt with software signers and two standard Taproot branch spends on Bitcoin Core 28. The base transactions paid 4,000 sat. The receipt allocated 1,666 sat to one branch and 1,665 sat to the other. The children together paid 3,331 sat, exhausting both allowances and bringing the mined total to the owner's 7,331-sat cap. The wallet received 292,669 sat back. Each signer checked its branch fee, outpoint, return script, receipt signature and enrollment before signing.

For this fee bound, each child spends only its assigned outpoint and sends its output to the approved wallet script. On one confirmed chain, alternative children of the same outpoint contribute at most the largest fee authorized for that outpoint. Children of distinct split outputs can both confirm, so their bounds add. The proof assumes a single authenticated allocation and covers the immediate children of that split. The Turn 575 trial measured one settlement of both branches.

R5.5 has a separate display issue. In Turn 574 the relay-floor-only count exceeded Core's admissions in one of five mempool histories. In that history the peer held a 3,997-sat version. The signed 4,796-sat version added 799 sat against a required 1,597 sat. Using the fee actually held matched all five histories. Using the highest released fee gave a conservative count in those trials. R5.4 is the adopted v0.4 rule. R5.5 still requires a corrected signer display and independent replay.
'''


def prove_bounds():
    results = {}

    def check(name, conditions, expected):
        solver = Solver()
        solver.add(*conditions)
        actual = solver.check()
        if actual != expected:
            detail = solver.model() if actual == sat else solver.reason_unknown()
            raise RuntimeError(f'{name}: expected {expected}, got {actual}, {detail}')
        results[name] = str(actual)

    # Induction over distinct outpoints. Start with no children. The running
    # fee is from one confirmed choice per previously considered outpoint.
    base, cap, paid, reserved, limit, peak, selected = Ints(
        'base cap paid reserved limit peak selected')
    check('empty split respects the cap', [base >= 0, cap >= base, base + 0 > cap], unsat)
    extension = [base >= 0, paid >= 0, paid <= reserved, limit >= 0,
                 base + reserved + limit <= cap,
                 selected >= 0, selected <= peak, peak <= limit]
    check('two positive branch contributions are feasible', extension + [paid > 0, selected > 0], sat)
    check('adding a distinct branch preserves the reserved bound',
          extension + [paid + selected > reserved + limit], unsat)
    check('adding a distinct branch preserves the owner cap',
          extension + [base + paid + selected > cap], unsat)

    # Competing immediate children consume the same outpoint. At most one
    # settles on a given chain. Zero denotes leaving the outpoint unspent.
    old, offer, chosen = Ints('old offer chosen')
    new_peak = If(old >= offer, old, offer)
    alternatives = [old >= 0, offer >= 0, old <= limit, offer <= limit]
    possible = (chosen == 0) | (chosen == old) | (chosen == offer)
    check('same-outpoint peak bounds every alternative',
          alternatives + [possible, chosen > new_peak], unsat)
    check('same-outpoint peak stays within the pinned allowance',
          alternatives + [new_peak > limit], unsat)
    check('same-outpoint peak is an available fee choice',
          alternatives + [Not((new_peak == old) | (new_peak == offer))], unsat)

    left, right = Ints('left right')
    a, b = TURN_575['branch_allowances_sat']
    total = TURN_575['child_mined_fees_sat']
    measured = [left >= 0, left <= a, right >= 0, right <= b, left + right == total]
    check('Turn 575 aggregate is feasible under both limits', measured, sat)
    check('Turn 575 aggregate permits an unspent branch allowance',
          measured + [(left < a) | (right < b)], unsat)
    if TURN_575['base_mined_fees_sat'] + total != TURN_575['total_mined_fees_sat'] or TURN_575['total_mined_fees_sat'] != TURN_575['owner_cap_sat']:
        raise ValueError('Turn 575 receipt totals disagree')
    return results


def archive():
    original = DRAFT.read_bytes()
    source = original.decode('utf-8').replace('\r\n', '\n')
    present = HEADING in source
    if present and (source.count(HEADING) != 1 or SECTION.rstrip() not in source):
        raise ValueError('Existing archive section differs. Preserve it for editorial review.')
    newline = '\r\n' if b'\r\n' in original else '\n'
    addition = ('\n\n' + SECTION).replace('\n', newline).encode('utf-8')
    candidate = original if present else original + addition
    with tempfile.TemporaryDirectory() as build:
        pdf = Path(build) / 'private.pdf'
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            temp = Path(handle.name)
        try:
            temp.write_bytes(candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp), str(pdf)], cwd=ROOT, check=True)
            if not pdf.read_bytes().startswith(b'%PDF-'):
                raise ValueError('Private build did not produce a PDF')
            if DRAFT.read_bytes() != original:
                raise RuntimeError('Draft changed during the private build. Retry against the latest source.')
            if not present:
                shutil.copymode(DRAFT, temp)
                os.replace(temp, DRAFT)
        finally:
            temp.unlink(missing_ok=True)
    return {'action': 'already present' if present else 'added', 'draft_sha256': hashlib.sha256(candidate).hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    checks = prove_bounds()
    subprocess.run([sys.executable, str(REPLAY)], cwd=ROOT, check=True)
    record = archive() if args.update_draft else None
    print(json.dumps({'result': 'PASS', 'turn_575_transcribed_receipt': TURN_575,
                      'derived_child_fees_sat': TURN_575['branch_allowances_sat'],
                      'scope': 'one pinned split, immediate single-input wallet-return children, one confirmed chain',
                      'solver_checks': checks, 'benchmark_and_external_and_original_proof_replay': REPLAY.name,
                      'draft': record}, sort_keys=True))


if __name__ == '__main__':
    main()
