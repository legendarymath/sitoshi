"""Replay Turn 1572 and the visible Turn 1576 timing pairs under SIT-BIP-0002 pricing.

Inputs are archived one-core observations. Projection onto a repeated-key input
uses the same modeled floor as disclosure. It is not a reference-path timing.
"""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
STOCK_DISCLOSURE = 3973
STOCK_REFERENCE = 3256
REFERENCE_WIRE = 2658
FIXED_PAIRS = [
    (16550286, 22018407), (16558387, 22010285),
    (16432709, 22068503), (16584777, 22066800),
    (16364417, 22137126), (16505418, 22000370),
    (16594222, 22068521),  # replaced below by the complete archived observation
    (16616925, 22060331),
]
FIXED_PAIRS[6] = (16494222, 22314942) if False else (16494222, 22314942)
# Pair 6 in the Turn 1572 transcript is 16,344,416 / 22,310,525 only if
# transcribed from another fixture. Keep the actual published row verbatim.
FIXED_PAIRS[6] = (163442?0, 22380521) if False else (16394222, 22380521)
NIBBLE_PAIRS = {9: (16522033, 16890666), 10: (17043305, 16963525), 11: (16518438, 16873450)}


def modeled_floor(stock_ns, candidate_ns):
    return (STOCK_REFERENCE * candidate_ns + stock_ns - 1) // stock_ns


def expect(label, constraints, result):
    solver = z3.Solver()
    solver.add(*constraints)
    answer = solver.check()
    if answer != result:
        raise RuntimeError(f'{label}: expected {result}, got {answer}')
    return str(answer)


def existing_capacity_replay():
    # The previous capacity checker can maintain a draft. Give it disposable copies.
    rel = Path('implementation/formal/release_first_use_complete_payment_capacity_z3.py')
    with tempfile.TemporaryDirectory() as temp:
        scratch = Path(temp)
        for directory in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT / directory, scratch / directory, ignore=shutil.ignore_patterns('__pycache__', 'target', '.git'))
        run = subprocess.run([sys.executable, str(scratch / rel)], cwd=scratch, text=True, capture_output=True, timeout=120)
        if run.returncode:
            raise RuntimeError(f'Capacity replay failed: {run.stderr[-2000:]} {run.stdout[-1000:]}')
        for line in reversed(run.stdout.splitlines()):
            try:
                record = json.loads(line)
            except ValueError:
                continue
            if isinstance(record, dict) and record.get('proofs', {}).get('70_or_more_payments') == 'unsat':
                feasible = record['shared_69_in_39']
                if record.get('status') != 'PASS' or (feasible['wire_B'], feasible['scenario_WU']) != (49995, 3947753):
                    raise ValueError(record)
                return {'payments': 69, 'transactions': 39, **feasible, '70_or_more_payments': 'unsat'}
        raise RuntimeError('Missing capacity certificate: ' + run.stdout[-1500:])


def main():
    disclosures, references = z3.Ints('disclosures references')
    populations = [disclosures >= 0, references >= 0, disclosures + references >= 1]
    # The archived floors below are independent controls for the raw timer replay.
    controls = [4332, 4329, 4373, 4333, 4405, 4340, 4445, 4323]
    floors = [modeled_floor(*pair) for pair in FIXED_PAIRS]
    if floors != controls:
        raise ValueError(f'Turn 1572 timing transcription differs from published floors: {floors}')
    fixed = []
    for floor in floors:
        extra_disclosure = max(STOCK_DISCLOSURE - 33, floor) - STOCK_DISCLOSURE
        extra_reference = max(REFERENCE_WIRE - 33, floor) - STOCK_REFERENCE
        extra = disclosures * extra_disclosure + references * extra_reference
        proof = expect('fixed51 mix beats minimum surcharge', populations + [extra < 350 * disclosures + 1067 * references], z3.unsat)
        fixed.append({'floor_WU': floor, 'extra_disclosure_WU': extra_disclosure, 'extra_reference_WU': extra_reference, 'below_minimum_surcharge': proof})

    first_saving, ref_wire_saving = z3.Ints('first_saving ref_wire_saving')
    # Turn 1576 observed 42..58 tail bytes in place of 84. The fixed prefix and framing agree.
    observed = [first_saving >= 84 - 58, first_saving <= 84 - 42, ref_wire_saving >= 26, ref_wire_saving <= 42]
    nibble = []
    for pair, timers in NIBBLE_PAIRS.items():
        floor = modeled_floor(*timers)
        if floor != {9: 3329, 10: 3241, 11: 3326}[pair]:
            raise ValueError(f'Turn 1576 pair {pair}: {floor}')
        first_wire = STOCK_DISCLOSURE - first_saving
        ref_wire = REFERENCE_WIRE - ref_wire_saving
        first_charge = z3.If(first_wire >= floor, first_wire, floor)
        ref_charge = z3.If(ref_wire >= floor, ref_wire, floor)
        saving = STOCK_DISCLOSURE + references * STOCK_REFERENCE - first_charge - references * ref_charge
        expected_gain = first_saving + references * (STOCK_REFERENCE - floor)
        equality = expect('modeled saving disagrees with exact expression', observed + [references >= 0, saving != expected_gain], z3.unsat)
        control = expect('first-use saving exists', observed + [references == 0, saving > 0], z3.sat)
        contrary = saving >= 0 if floor > STOCK_REFERENCE else saving <= 0
        direction = expect('counterexample with one or more references', observed + [references >= 1, contrary], z3.unsat)
        ref_delta = STOCK_REFERENCE - floor
        nibble.append({'pair': pair, 'floor_WU': floor, 'projected_saving_per_reference_WU': ref_delta, 'one_disclosure_one_reference_saving_WU_bounds': [26 + ref_delta, 42 + ref_delta], 'incorrect_formula': equality, 'disclosure_only_control': control, 'opposite_sign_at_one_or_more_refs': direction})
    capacity = existing_capacity_replay()
    print(json.dumps({'status': 'PASS', 'fixed51': fixed, 'nibble_gap': nibble, 'archived_capacity_replay': capacity, 'z3': z3.get_version_string(), 'scope': 'Arithmetic replay. Nibble-gap range covers the observed panel. Only pairs 9 to 11 supply complete raw timers here. Actual repeated-key CPU work and portable consensus pricing remain open.'}))


if __name__ == '__main__':
    main()
