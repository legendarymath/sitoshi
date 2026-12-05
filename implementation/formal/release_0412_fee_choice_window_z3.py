"""Verify how confirmation spacing affects the CR-R4 age gate for a fee ladder."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

from z3 import And, BoolVal, If, Int, Not, Or, Solver, Xor, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
SOURCE = 'implementation/crypto/dormant_ladder_reconfirmed_opening_window.py'
SOURCE_SHA = '00da247fba178671cbd3f7a79551b00e3bc03f21dc6d4d4b3343c60f233eea00'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
LOW, HIGH = 144, 2016
WIDTH = HIGH - LOW + 1
N = 9
MARK = '// release-0412-fee-choice-window-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def records(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from records(child)
    elif isinstance(value, list):
        for child in value:
            yield from records(child)


def replay():
    source = ROOT / SOURCE
    require(hashlib.sha256(source.read_bytes()).hexdigest() == SOURCE_SHA, 'Turn 879 source has changed')
    proc = subprocess.run([sys.executable, str(source)], cwd=ROOT, capture_output=True, text=True, timeout=600)
    require(proc.returncode == 0, (proc.stderr + proc.stdout)[-2500:])
    # Recover the complete report even if the regtest launcher prints startup messages.
    decoder = json.JSONDecoder()
    for i, char in enumerate(proc.stdout):
        if char != '{':
            continue
        try:
            report, _ = decoder.raw_decode(proc.stdout, i)
        except ValueError:
            continue
        if report.get('schema') == 'sitoshi/0412-reconfirmed-opening-window/1':
            break
    else:
        raise ValueError('Missing reconfirmation report')
    require(report['rungs'] == N, 'Unexpected rung count')
    ages = {}
    for row in records(report):
        if not {'candidate_age', 'stale_age', 'eligible_rungs', 'stale_height_would_admit'} <= row.keys():
            continue
        age = row['candidate_age']
        require(row['stale_age'] == age + 2, 'Unexpected displacement')
        require(row['eligible_rungs'] == (N if LOW <= age <= HIGH else 0), 'Active age mismatch')
        require(row['stale_height_would_admit'] == (LOW <= age + 2 <= HIGH), 'Stale age mismatch')
        ages[age] = row['eligible_rungs']
    require({143, 144, 2015, 2016, 2017} <= ages.keys(), 'Missing boundary samples')
    return ages


def obligations():
    # Sort by confirmation height. Fee order does not affect membership in an age window.
    h = [Int(f'h_{i}') for i in range(N)]
    t, length = Int('candidate_height'), Int('requested_blocks')
    ordered = [h[0] >= 0] + [a <= b for a, b in zip(h, h[1:])]
    eligible = [And(x + LOW <= t, t <= x + HIGH) for x in h]
    first, last = h[-1] + LOW, h[0] + HIGH
    spread = h[-1] - h[0]
    all_width = If(last < first, 0, last - first + 1)
    span = And(t >= h[0] + LOW, t <= h[-1] + HIGH)
    diffs = [b - a for a, b in zip(h, h[1:])]
    checks = {}

    def check(name, condition, expected):
        solver = Solver()
        solver.set(timeout=15000)
        solver.add(*ordered, condition)
        actual = solver.check()
        require(actual == expected, f'{name}: expected {expected}, got {actual}')
        checks[name] = str(actual)

    check('all_choices_outside_common_interval_or_missing_inside',
          Xor(And(*eligible), And(t >= first, t <= last)), unsat)
    check('common_width_disagrees_with_spread',
          all_width != If(spread < WIDTH, WIDTH - spread, 0), unsat)
    check('requested_full_menu_duration_disagrees_with_spacing_budget',
          And(length >= 1, Xor(all_width >= length, spread <= WIDTH - length)), unsat)
    check('uncovered_block_despite_all_adjacent_windows_touching_or_overlapping',
          And(span, *[d <= WIDTH for d in diffs], Not(Or(*eligible))), unsat)
    for i, d in enumerate(diffs):
        check(f'first_block_in_gap_{i}_covered_by_any_choice',
              And(d > WIDTH, t == h[i] + HIGH + 1, Or(*eligible)), unsat)
    check('continuous_some_choice_without_a_common_opening',
          And(all_width == 0, *[d <= WIDTH for d in diffs], span, Or(*eligible)), sat)
    check('one_block_shared_by_all_choices', And(all_width == 1, And(*eligible)), sat)
    return checks


def count_windows(offsets):
    # Enumerate candidate blocks independently of the symbolic endpoint formula.
    first = min(offsets) + LOW
    last = max(offsets) + HIGH
    counts = [sum(LOW <= t - h <= HIGH for h in offsets) for t in range(first, last + 1)]
    row = {'confirmation_offsets': offsets, 'all_choices_blocks': counts.count(N),
           'any_choice_blocks': len(counts) - counts.count(0), 'uncovered_blocks_inside_span': counts.count(0)}
    require(row['all_choices_blocks'] == max(0, WIDTH - (max(offsets) - min(offsets))), 'Enumeration disagrees with common window')
    gaps = sum(max(0, b - a - WIDTH) for a, b in zip(sorted(offsets), sorted(offsets)[1:]))
    require(row['uncovered_blocks_inside_span'] == gaps, 'Enumeration disagrees with gap count')
    return row


def archive(section):
    original = DRAFT.read_bytes()
    body = section.encode('utf-8')
    if MARK.encode() in original:
        require(body in original, 'Existing archive section differs from verified text')
        return 'already current'
    # Keep the candidate beside the source so its relative Typst assets resolve.
    fd, name = tempfile.mkstemp(dir=DRAFT.parent, suffix='.typ')
    candidate = Path(name)
    try:
        with os.fdopen(fd, 'wb') as stream:
            stream.write(original + b'\n\n' + body + b'\n')
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True, timeout=180)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Private compile produced no PDF')
        os.chmod(candidate, stat.S_IMODE(DRAFT.stat().st_mode))
        require(DRAFT.read_bytes() == original, 'Draft changed during private compile, retry against current text')
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated after private compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-archive', action='store_true')
    args = parser.parse_args()
    ages = replay()
    checks = obligations()
    fixtures = {'packed': [0] * N, 'one_per_block': list(range(N)),
                'last_rung_at_touching_boundary': [0] * (N - 1) + [WIDTH],
                'last_rung_one_block_beyond_boundary': [0] * (N - 1) + [WIDTH + 1]}
    rows = {name: count_windows(offsets) for name, offsets in fixtures.items()}
    packed, serial = rows['packed'], rows['one_per_block']
    require(rows['last_rung_at_touching_boundary']['uncovered_blocks_inside_span'] == 0, 'Touching windows')
    require(rows['last_rung_one_block_beyond_boundary']['uncovered_blocks_inside_span'] == 1, 'Single-block gap')
    section = (f'{MARK}\n== How long the owner retains every recovery fee choice\n'
               f'Turn 879 replayed nine packed commitments after their publication moved two blocks later. '
               f'All nine passed the age check at ages {LOW} and {HIGH}. None passed one block before or after those limits. '
               f'A single confirmed publication therefore gives the owner {packed["all_choices_blocks"]:,} candidate blocks with all nine fee choices.\n\n'
               f'For nine separately confirmed rungs, count from the last rung reaching age {LOW} through the first rung reaching age {HIGH}, inclusive. '
               f'Each block between the first and last confirmations removes one block from the common window, down to zero. '
               f'In a modeled schedule with one confirmation per block, at least one fee passes for {serial["any_choice_blocks"]:,} blocks and all nine pass for {serial["all_choices_blocks"]:,}. '
               f'These counts assume active-chain confirmation heights and apply only to commitment age. A usable opening must also meet the CR-F spending conditions and pay a sufficient fee. '
               f'SIT-BIP-0412 remains under review.')
    result = {'schema': 'sitoshi/0412-fee-choice-window/1', 'result': 'PASS', 'replay_source_sha256': SOURCE_SHA,
              'replayed_age_to_eligible_rungs': ages, 'z3': checks, 'modeled_schedules': rows,
              'archive': archive(section) if args.update_archive else 'verification only',
              'scope': 'One active chain. The packed boundary samples come from Core regtest. Separate confirmation schedules are integer models. Fee adequacy, exposure eligibility and complete CR-F spend validation remain open.'}
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
