"""Check the two rank events in the RT-Q3D.12 holdout and the F11 local price rule."""
import argparse
import hashlib
import json
import os
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
F11 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_f11_pooled_max_reconcile.py'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
FRESH = 4
MARKER = '// release-q31-pooled-rank-events-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def replay_f11():
    proc = subprocess.run([sys.executable, str(F11)], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
    lines = [line for line in proc.stdout.splitlines() if line.startswith('PASS: SIT-BIP-0002 R6.5-F11')]
    require(proc.returncode == 0 and len(lines) == 1, proc.stdout[-4000:])
    for field in ('F11_POOLED_MAX_RECONCILED_R65_CLOSED', 'c7357f17e5963429',
                  '0c4bfddcecfd5ab7', '301/303', '65/65'):
        require(field in lines[0], 'F11 receipt changed: ' + lines[0])
    return lines[0]


def solver_check(solver, claim, expected, label):
    solver.push()
    try:
        solver.add(claim)
        observed = solver.check()
        require(observed == expected, f'{label}: expected {expected}, got {observed}')
        return str(observed)
    finally:
        solver.pop()


def rank_proofs(archived):
    # Indices run from the greatest measured value to the least. The first old
    # rank is the previous maximum. All assignments contain exactly four new ranks.
    total = archived + FRESH
    fresh = [z3.Bool(f'fresh_{i}') for i in range(total)]
    old_max_rank = z3.Int('old_max_rank')
    solver = z3.Solver()
    solver.add(z3.Sum([z3.If(f, 1, 0) for f in fresh]) == FRESH)
    solver.add(old_max_rank >= 0, old_max_rank < total)
    for i, flag in enumerate(fresh):
        solver.add(z3.Implies(i < old_max_rank, flag))
        solver.add(z3.Implies(i == old_max_rank, z3.Not(flag)))
    above = z3.Sum([z3.If(z3.And(flag, i < old_max_rank), 1, 0) for i, flag in enumerate(fresh)])
    return {
        'maximum_event_disagrees_with_first_rank': solver_check(
            solver, (above >= 1) != fresh[0], z3.unsat, 'maximum event'),
        'runner_up_event_disagrees_with_first_two_ranks': solver_check(
            solver, (above >= 2) != z3.And(fresh[0], fresh[1]), z3.unsat, 'runner-up event'),
        'one_new_record_with_passing_holdout': solver_check(
            solver, above == 1, z3.sat, 'separating witness')}


def count_ranks(archived, printed_runner_up):
    total = archived + FRESH
    counts = [0] * (FRESH + 1)
    for positions in combinations(range(total), FRESH):
        new_ranks = set(positions)
        best_old = next(i for i in range(total) if i not in new_ranks)
        counts[sum(i < best_old for i in positions)] += 1
    denominator = comb(total, FRESH)
    require(sum(counts) == denominator, 'rank enumeration incomplete')
    maximum = Fraction(sum(counts[1:]), denominator)
    runner_up = Fraction(sum(counts[2:]), denominator)
    require(maximum == Fraction(FRESH, total), 'maximum formula disagrees')
    require(runner_up == Fraction(FRESH * (FRESH - 1), total * (total - 1)), 'runner-up formula disagrees')
    require(format(float(runner_up), '.4f') == printed_runner_up, 'RT-Q3D.12 printed probability disagrees')
    require(runner_up < Fraction(1, 10) < maximum, '10 percent comparison changed')
    return {'archived': archived, 'fresh': FRESH, 'rank_assignments': denominator,
            'counts_by_number_above_old_max': counts, 'new_maximum': str(maximum),
            'new_runner_up_above_old_maximum': str(runner_up), 'rank_proofs': rank_proofs(archived)}


def headroom_proofs(old_max, price):
    # Both models have the same rank pattern. Only one reaches the F10 price.
    values = [z3.Int(f'report_{i}') for i in range(FRESH)]
    solver = z3.Solver()
    solver.add(values[-1] >= 0, values[0] > old_max, values[1] < old_max)
    solver.add(*[a > b for a, b in zip(values, values[1:])])
    return {'old_max_WU': old_max, 'price_WU': price, 'headroom_WU': price - old_max,
            'new_record_price_held': solver_check(solver, values[0] <= price, z3.sat, 'price held'),
            'new_record_price_raised': solver_check(solver, values[0] > price, z3.sat, 'price raised')}


def archive(rows):
    section = (MARKER + '\n== What the QRUOV timing holdout establishes\n\n'
        'RT-Q3D.12 compared the second-highest of four held-out local timing reports with the earlier pooled maximum. Both q31 profiles passed. F11 then kept the F10 prices. For future local updates F11 takes the greater of the current price and every admitted non-void local report in the pool. A single report above the current price triggers a raise.\n\n'
        'For a fixed archive size and four fresh reports, assume all measured values have exchangeable ranks and there are no ties. For q31-AES with nine archived reports, the chance that the fresh maximum exceeds the archived maximum is ' + rows['AES']['new_maximum'] + '. The chance that the fresh runner-up exceeds it is ' + rows['AES']['new_runner_up_above_old_maximum'] + '. For q31-SHAKE with thirteen archived reports, the corresponding probabilities are ' + rows['SHAKE']['new_maximum'] + ' and ' + rows['SHAKE']['new_runner_up_above_old_maximum'] + '. These probabilities average over the archive and the fresh batch together.\n\n'
        'The frozen SHAKE prices of 41,293 WU per reference and 41,363 WU per first spend exceed the observed maxima by 301 and 303 WU. A new record can land on either side of that headroom. The ranks alone give no exact probability of crossing either fixed price after observing this archive. Quiet and stress phases share a host, and their exchangeability remains unverified. Independent cross-CPU evidence remains outstanding.\n')
    original = DRAFT.read_bytes()
    payload = section.encode('utf-8')
    if MARKER.encode() in original:
        require(original.count(MARKER.encode()) == 1 and payload in original, 'existing archival section differs')
        return 'already present'
    candidate = original + b'\n\n' + payload
    with tempfile.NamedTemporaryFile(prefix='q31_rank_', suffix='.typ', dir=DRAFT.parent, delete=False) as source:
        staged = Path(source.name)
    try:
        staged.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as directory:
            preview = Path(directory) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(preview)], cwd=ROOT, check=True, timeout=240)
            with preview.open('rb') as pdf:
                require(pdf.read(5) == b'%PDF-', 'draft preview missing')
        os.chmod(staged, stat.S_IMODE(DRAFT.stat().st_mode))
        require(DRAFT.read_bytes() == original, 'archival draft changed during preview')
        os.replace(staged, DRAFT)
    finally:
        staged.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    digest = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    require(digest == PUBLIC_SHA, 'public v1.3 SHA-256 mismatch')
    receipt = replay_f11()
    rows = {'AES': count_ranks(9, '0.0769'), 'SHAKE': count_ranks(13, '0.0441')}
    gaps = {'reference': headroom_proofs(40992, 41293), 'first_spend': headroom_proofs(41060, 41363)}
    require([gaps[k]['headroom_WU'] for k in ('reference', 'first_spend')] == [301, 303], 'F11 margins disagree')
    draft = archive(rows) if args.update_draft else 'verification only'
    print(json.dumps({'status': 'PASS', 'f11_replay': receipt, 'rank_events': rows, 'SHAKE': gaps,
                      'scope': 'Fixed sample counts, exchangeable untied ranks. No fresh native timing or cross-CPU measurement.',
                      'z3': z3.get_version_string(), 'draft': draft, 'public_v13_sha256': digest}, sort_keys=True))


if __name__ == '__main__':
    main()
