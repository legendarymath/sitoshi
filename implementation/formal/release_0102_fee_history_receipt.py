"""Check the scope of the Turn 568 and 570 receipts and stage their archival text."""
import argparse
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
LABEL = 'sit-0102-fee-history-t568-t570'
SECTION = '''== What a sweep fee screen can establish <sit-0102-fee-history-t568-t570>

SIT-BIP-0102 R5.4 remains the adopted v0.4 signer rule. The following results concern the candidate R5.5 wallet display.

*Replacing a transaction.* Turn 567 counted the fees on a schedule that met a stated relay floor. Turn 568 held the signed 1,597-vB replacement and the Core 28 policy fixed. At 5 sat/vB minimum relay and 1 sat/vB incremental relay, Core admitted the 9,588-sat replacement over a 7,991-sat prior spend. With a 7,992-sat prior spend, Core reported insufficient fees and retained that spend. Both versions met the 7,985-sat standalone floor. The difference was the extra fee paid over the transaction already in the mempool. A signer can display how many scheduled fees meet a quoted floor. Predicting replacement at a particular peer also requires knowing what the peer would evict and which other admission rules apply.

*Spending wallet change.* Turn 570 started from a trusted parent receipt and checked each link by outpoint and wallet return script. Each hop spent one change output and returned one output to the wallet. A direct child paying 3,330 sat left 294,270 sat in the wallet and brought total fees to 5,730 sat. A grandchild paying the same 3,330 sat left 292,670 sat and brought total fees to 7,330 sat. Its mined path paid 2,400, 1,600 and 3,330 sat. A second two-hop case ended at 294,270 sat and cost 5,730 sat even though its final fee was 1,730 sat. Under this layout, the authenticated final return determines total fees from the parent receipt. The signer still needs the links to establish that the return belongs to the reviewed path. Package approval is a separate owner decision from the R5.4 parent replacement ceiling.
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_solver(name, predicate, expected):
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(predicate)
    result = solver.check()
    if result != expected:
        detail = solver.model() if result == z3.sat else solver.reason_unknown()
        raise RuntimeError(f'{name}: expected {expected}, got {result}: {detail}')
    return {'check': name, 'result': str(result)}


def replacement_receipt():
    # The measured fixture has an integral fee increment. No rounding rule is inferred.
    vsize, candidate = 1597, 9588
    floor, increment = 5 * vsize, vsize
    observations = [(7991, True), (7992, False)]
    for paid, admitted in observations:
        require(paid >= floor and candidate >= floor, 'standalone floor')
        require((candidate - paid >= increment) == admitted, f'Turn 568 prior {paid}')

    low, high, prior, fee = z3.Ints('low high prior fee')
    interval = z3.And(low <= prior, prior <= high)
    domain = z3.And(low >= floor, low <= high, fee >= floor)
    enough = fee - prior >= increment
    possible = z3.Exists(prior, z3.And(interval, enough))
    certain = z3.ForAll(prior, z3.Implies(interval, enough))
    checks = [
        check_solver('some possible prior fees meet the increment iff the lowest does',
                     z3.And(domain, possible != (fee - low >= increment)), z3.unsat),
        check_solver('all possible prior fees meet the increment iff the highest does',
                     z3.And(domain, certain != (fee - high >= increment)), z3.unsat),
        check_solver('Turn 568 interval admits both answers to the incremental-fee check',
                     z3.And(domain, low == 7991, high == 7992, fee == candidate,
                            possible, z3.Not(certain)), z3.sat),
    ]
    return {'scope': 'fee inequalities only, one equal-size conflict, no descendants',
            'standalone_floor_sat': floor, 'increment_sat': increment,
            'highest_prior_passing_increment_sat': candidate - increment, 'checks': checks}


def change_receipt():
    # Transcribed receipt values. The direct path and the two-hop cases are alternatives.
    parent_fee, parent_change = 2400, 297600
    cases = [('direct', (3330,), 294270, 5730),
             ('two hops, equal final fee', (1600, 3330), 292670, 7330),
             ('two hops, equal final return', (1600, 1730), 294270, 5730)]
    for name, hop_fees, returned, total in cases:
        require(parent_change - sum(hop_fees) == returned, f'{name}: wallet return')
        require(parent_fee + sum(hop_fees) == total, f'{name}: sum of fees')
        require(parent_fee + parent_change - returned == total, f'{name}: receipt total')

    earlier_a, earlier_b, last_a, last_b = z3.Ints('earlier_a earlier_b last_a last_b')
    spent_a, spent_b = earlier_a + last_a, earlier_b + last_b
    valid = z3.And(earlier_a >= 0, earlier_b >= 0, last_a >= 0, last_b >= 0,
                   spent_a < parent_change, spent_b < parent_change)
    # The example package limit is distinct from the adopted parent replacement ceiling.
    approved_a = parent_fee + spent_a <= 5730
    approved_b = parent_fee + spent_b <= 5730
    checks = [
        check_solver('same final fee crosses the example package limit on the measured paths',
                     z3.And(valid, earlier_a == 0, earlier_b == 1600,
                            last_a == 3330, last_b == last_a, approved_a,
                            z3.Not(approved_b)), z3.sat),
        check_solver('equal authenticated returns from one root give different total fees',
                     z3.And(valid, parent_change - spent_a == parent_change - spent_b,
                            parent_fee + spent_a != parent_fee + spent_b), z3.unsat),
    ]
    return {'scope': 'trusted parent and authenticated single-input, single-return change path',
            'turn_570_totals_sat': [row[3] for row in cases], 'checks': checks}


def check_draft(install):
    before = DRAFT.read_bytes()
    newline = b'\r\n' if b'\r\n' in before else b'\n'
    section = SECTION.encode('utf-8').replace(b'\n', newline)
    if LABEL.encode() in before:
        require(before.count(LABEL.encode()) == 1 and section in before,
                'existing archival section differs from reviewed text')
        candidate = before
    else:
        candidate = before + newline * 2 + section

    # Keep the staged source beside the real draft so relative imports resolve identically.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as source:
        staged = Path(source.name)
    try:
        staged.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'private-proof.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)], check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'private Typst build produced no PDF')
            query = subprocess.check_output(['typst', 'query', '--root', str(ROOT),
                                             str(staged), f'<{LABEL}>'], text=True)
            headings = json.loads(query)
            require(len(headings) == 1 and headings[0].get('func') == 'heading',
                    'expected one fee-history heading in the typeset document')
        require(DRAFT.read_bytes() == before, 'draft changed during private build')
        if candidate == before:
            return 'already archived'
        if install:
            staged.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(staged, DRAFT)
            return 'archived'
        return 'private build passed'
    finally:
        staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    replacement = replacement_receipt()
    change = change_receipt()
    replay = ROOT / 'implementation/formal/release_block_weight_archive_replay.py'
    subprocess.run([sys.executable, str(replay)], cwd=ROOT, check=True)
    action = check_draft(args.archive)
    print(json.dumps({'result': 'PASS', 'replacement': replacement, 'change': change,
                      'core_evidence': 'existing Turn 568 and 570 receipts',
                      'external_and_original_proof_and_benchmark_replay': replay.name,
                      'draft': action}, sort_keys=True))


if __name__ == '__main__':
    main()
