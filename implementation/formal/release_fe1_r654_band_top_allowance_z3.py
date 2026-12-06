"""Reconcile the Turn 1954 FE-1 slope and band-top decisions on Core."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation' / 'formal'
DRAFT = ROOT / 'specs' / 'drafts' / 'SIT-BIP-0001.typ'
MARKER = b'// release-editor-fe1-r654-band-top-v1'


def replay(filename, digest, field):
    path = FORMAL / filename
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError(f'Source digest mismatch for {filename}')
    result = subprocess.run([sys.executable, '-B', str(path)], cwd=ROOT,
                            capture_output=True, text=True, timeout=240)
    if result.returncode:
        raise RuntimeError(f'{filename} exited {result.returncode}\n{result.stdout[-2000:]}\n{result.stderr[-2000:]}')
    decoder = json.JSONDecoder()
    for offset, char in enumerate(result.stdout):
        if char != '{':
            continue
        try:
            row, _ = decoder.raw_decode(result.stdout, offset)
        except ValueError:
            continue
        if isinstance(row, dict) and field in row:
            return row
    raise ValueError(f'{filename} produced no receipt containing {field}')


def check_replays():
    mldsa = replay('release_mldsa44_hint_reference_crossover_z3.py',
                   '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
                   'archived_capacity_replay')['archived_capacity_replay']
    expected = {'payments': 69, 'transactions': 39, 'raw_WU': 68553,
                'scenario_WU': 3947753, 'wire_B': 49995, '70_or_more_payments': 'unsat'}
    if any(mldsa.get(key) != value for key, value in expected.items()):
        raise ValueError(f'ML-DSA capacity replay disagrees with Turn 1947: {mldsa}')
    sr1 = replay('release_sr1h_scalar_range_prefix_deficits_z3.py',
                 '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
                 'support_disagreement')
    expected_sr1 = {'status': 'PASS', 'extra_r1cs_rows': 36, 'support_disagreement': 'unsat'}
    if any(sr1.get(key) != value for key, value in expected_sr1.items()):
        raise ValueError(f'SIT-BIP-0501 scalar-range replay disagrees: {sr1}')
    return {'mldsa44': expected, 'sit_bip_0501': expected_sr1}


def check_allowance():
    # Both times were displayed to 0.01 ns. Include both rounding endpoints.
    q = z3.RealVal
    uplift, allowed = z3.Reals('uplift_ns allowed_ns')
    domain = [uplift >= q('123.375'), uplift <= q('123.385'),
              allowed >= q('7.535'), allowed <= q('7.545')]
    band_margin_fu = z3.Q(276429, 1256500000)
    slope_credit_fu_per_wu = q('0.0006918')
    checks = {}

    def require(name, conditions, expected):
        solver = z3.Solver()
        solver.add(*domain, *conditions)
        actual = solver.check()
        if actual != expected:
            raise ValueError(f'{name}: expected {expected}, found {actual}')
        checks[name] = str(actual)

    # Express hypothetical fixed credit on the same time scale as the quoted
    # band margin. Cross multiplication retains exact rational arithmetic.
    def covers(extra_wu):
        return uplift * band_margin_fu <= allowed * (band_margin_fu + extra_wu * slope_credit_fu_per_wu)

    rate = z3.Int('extra_wu_per_byte')
    require('observed_domain_nonempty', [], z3.sat)
    require('shortfall_below_115_83_ns', [uplift - allowed < q('115.83')], z3.unsat)
    require('slope_only_covers_at_685_bytes', [rate >= 0, covers(rate * (685 - 685))], z3.unsat)
    require('four_equivalent_wu_can_cover', [covers(4)], z3.unsat)
    require('five_equivalent_wu_can_fall_short', [z3.Not(covers(5))], z3.unsat)
    require('five_equivalent_wu_positive_control', [covers(5)], z3.sat)
    # The reported six-decimal slope also stays below the gate throughout its rounding interval.
    slope = z3.Real('slope_fu_per_byte')
    require('reported_slope_can_exceed_gate', [slope >= q('0.0009795'), slope <= q('0.0009805'),
                                                slope > z3.Q(10377, 5000000)], z3.unsat)
    return checks


def record():
    section = MARKER + b'''\n== FE-1 decode cost at the 685-byte boundary\n\nTurn 1954 returned REPRICE for SIT-BIP-0304 R6.5.4. On the Core x86 host, the largest measured increase per additional byte across the five tested encodings was 0.000980 Falcon-verification units per byte, below the 0.0020754 gate. At exactly 685 bytes, the bimodal encoding added 123.38 ns against a 7.54 ns allowance. Every surcharge proportional to bytes above 685 contributes zero at that length.\n\nAllowing for rounding to the nearest 0.01 ns, the measured gap was at least 115.83 ns. As a sensitivity calculation, assign each hypothetical WU of fixed allowance the draft's slope credit of 0.0006918 Falcon-verification units and convert to time using the reported band-top margin. Four such units fall short throughout the rounding interval. Five cover the observation throughout it. A change to the actual base charge still needs a mixed-block packing check and a new timing panel. FE-1 remains under review.\n'''
    original = DRAFT.read_bytes()
    if MARKER in original:
        if original.count(MARKER) != 1 or section not in original:
            raise ValueError('Existing FE-1 archive section differs; inspect before replacement')
        return 'already recorded'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as staged:
        candidate = Path(staged.name)
    try:
        candidate.write_bytes(original + b'\n\n' + section)
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                            str(Path(tmp) / 'draft-check.pdf')], cwd=ROOT, check=True, timeout=240)
        shutil.copymode(DRAFT, candidate)
        if DRAFT.read_bytes() != original:
            raise RuntimeError('Archival draft changed during verification; retry against the current copy')
        os.replace(candidate, DRAFT)
        return 'recorded'
    finally:
        candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    replays = check_replays()
    checks = check_allowance()
    archive = record() if args.archive else 'check only'
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'formal_replays': replays,
                      'fe1_checks': checks, 'timing_source': 'Turn 1954 Core panel, rounded display',
                      'minimum_equivalent_fixed_wu_at_stated_conversion': 5,
                      'scope': 'Sensitivity to one observed band-top timing. Consensus base price remains open.',
                      'archive': archive}, sort_keys=True))


if __name__ == '__main__':
    main()
