"""Recover the T2633 source evidence and check what the five ratios identify."""
import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

from z3 import BoolVal, Int, Solver, sat, unsat


ROOT = Path(__file__).resolve().parents[2]
AUDITOR = ROOT / 'implementation/redteam/rt_t005_report_value_origins.py'
# Order also defines the bits of each threshold-crossing mask.
REPORTS = ((58, 4000000, '1.25'), (61, 8744, '1.273'),
           (62, 4000000, '1.25'), (65, 4000000, '1.25'),
           (68, 4000000, '1.25'))
SHARD_61_SHA = 'cb6751d15880e093b6535087dce4d364fdbcdcd9aaa7fe606096a789f75e3baa'


def objects(value):
    if isinstance(value, dict):
        yield value
        for item in value.values():
            yield from objects(item)
    elif isinstance(value, list):
        for item in value:
            yield from objects(item)


def source_receipt():
    # Reuse the council's static auditor. Community programs are inputs to it.
    result = subprocess.run([sys.executable, str(AUDITOR)], cwd=ROOT,
                            capture_output=True, text=True, timeout=150, check=True)
    try:
        receipt = json.loads(result.stdout)
    except json.JSONDecodeError:
        receipt = json.loads(result.stdout.rstrip().splitlines()[-1])
    rows = {}
    for item in objects(receipt):
        if not {'shard', 'source_sha256', 'field_sites', 'output_sites'} <= item.keys():
            continue
        shard = int(item['shard'])
        if shard in rows:
            raise ValueError(f'ambiguous source receipt for shard {shard}')
        rows[shard] = item
    if set(rows) != {shard for shard, _, _ in REPORTS}:
        raise ValueError('the source receipt does not cover the five current alarms')
    row = rows[61]
    if row['source_sha256'] != SHARD_61_SHA:
        raise ValueError('shard 61 source differs from the Turn 2628 full digest')
    # Keep all candidate sites, including an unresolved or conditional site.
    # Print this row last so that the public receipt retains it if the log is clipped.
    return {key: row[key] for key in ('shard', 'source_sha256', 'field_sites', 'output_sites')}


def possible_crossings(same_as_release_reference):
    control = Int('common_report_control_ns')
    honest = Int('release_honest_block_ns')
    solver = Solver()
    solver.add(control > 0, honest > 0)
    if same_as_release_reference:
        solver.add(control == honest)
    crossings = []
    elapsed = []
    for shard, _, displayed in REPORTS:
        ratio = Fraction(displayed)
        measured = Int(f'candidate_{shard}_ns')
        solver.add(measured > 0, measured * ratio.denominator == control * ratio.numerator)
        elapsed.append(measured)
        crossings.append(5 * measured > 6 * honest)
    feasible = {}
    for mask in range(1 << len(REPORTS)):
        solver.push()
        for bit, crossing in enumerate(crossings):
            solver.add(crossing == BoolVal(bool(mask & (1 << bit))))
        verdict = solver.check()
        if verdict == sat:
            model = solver.model()
            c, h = model.eval(control).as_long(), model.eval(honest).as_long()
            times = [model.eval(t).as_long() for t in elapsed]
            # Independently check every witness using Python integer arithmetic.
            for bit, ((_, _, displayed), t) in enumerate(zip(REPORTS, times)):
                if Fraction(t, c) != Fraction(displayed) or (5*t > 6*h) != bool(mask & (1 << bit)):
                    raise ValueError('invalid solver witness')
            feasible[mask] = [r[0] for bit, r in enumerate(REPORTS) if mask & (1 << bit)]
        elif verdict != unsat:
            raise RuntimeError(f'undecided mask {mask}: {verdict}')
        solver.pop()
    return feasible


def main():
    common = possible_crossings(False)
    identified = possible_crossings(True)
    # With a common control, the larger reported ratio crosses first. Equal
    # ratios cross together. Equality with the release limit is permitted.
    if set(common) != {0, 2, 31} or set(identified) != {31}:
        raise ValueError('unexpected feasible threshold crossings')
    for _, _, displayed in REPORTS:
        ratio = Fraction(displayed)
        boundary = Fraction(6, 5) / ratio
        if ratio * boundary != Fraction(6, 5):
            raise ValueError('incorrect equality boundary')
    origins = source_receipt()
    print(json.dumps({
        'status': 'source_receipt_and_conditional_model_checked',
        'strict_crossings_if_common_control_unidentified': list(common.values()),
        'strict_crossings_if_control_is_release_honest_block': list(identified.values()),
        'scope': 'Displayed decimals are treated as exact candidate-time/control-time ratios. The common control is a hypothetical assumption. WU supplies no equation between elapsed times. SAT outcomes are possibilities, not hardware measurements. Source sites do not establish branch execution or workload acceptance.',
        'shard_61_source_evidence': origins,
    }, separators=(',', ':')))


if __name__ == '__main__':
    main()
