"""Replay R10.1 and certify the sensitivity of its archived receiver charge."""
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
NATIVE = ROOT / 'specs/drafts/sit_bip_0501_r10_1_r925d_fallback_apply.py'
ARCHIVE_DEBIT = 2_080_000
CAP = Fraction(6, 5) * ARCHIVE_DEBIT / 4_000_000
PRINTED = Fraction('0.62130')
HALF_UNIT = Fraction('0.000005')
PINS = {
    'release_mldsa44_hint_reference_crossover_z3.py': '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
    'release_sr1h_scalar_range_prefix_deficits_z3.py': '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(args, timeout=120):
    proc = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=timeout)
    require(proc.returncode == 0, f'{args[0]} exited {proc.returncode}\n{proc.stdout[-4000:]}')
    return proc.stdout


def replay_formal():
    results = {}
    for name, expected in PINS.items():
        path = FORMAL / name
        digest = sha(path.read_bytes())
        require(digest == expected, f'Archived proof source changed: {name}')
        run([sys.executable, str(path)])
        results[name] = {'sha256': digest, 'exit': 0}
    return results


def replay_native():
    output = run([sys.executable, str(NATIVE)])
    price = re.search(r'\bD_arch\s+(\d+)\s*\|\s*live\s+(\d+)\s*\|\s*D_prime\s+(\d+)\s*\|\s*cap\s+([0-9.]+)', output)
    require(price is not None, 'Fresh R10.1 run supplied no usable archive/live price row\n' + output[-2500:])
    archived, live, selected = map(int, price.group(1, 2, 3))
    require(archived == ARCHIVE_DEBIT and selected == max(archived, live), 'R10.1 fallback selection changed')
    require(re.search(r'KAT gf 0 fix 0\s*\|\s*oracle n=300\s*\|\s*full width equal True', output), 'Native field or accumulator checks missing')
    return {'source_sha256': sha(NATIVE.read_bytes()), 'archive_wu': archived, 'fresh_live_wu': live, 'fresh_selected_wu': selected, 'fresh_printed_cap': price.group(4), 'oracle_columns': 300, 'full_width_accumulators_equal': True}


def rational(value):
    return z3.RealVal(f'{value.numerator}/{value.denominator}')


def check(constraints, expected):
    solver = z3.SolverFor('QF_LRA')
    solver.add(*constraints)
    result = solver.check()
    require(result == expected, f'Expected {expected}, received {result}')
    return str(result)


def certify(label, grow_work, shrink_reference):
    low, high = PRINTED - HALF_UNIT, PRINTED + HALF_UNIT
    # At the adverse corner, r*(10000 + grow_work*b) <= cap*(10000 - shrink_reference*b).
    # The upper endpoint gives a safe whole-basis-point candidate. Z3 checks the full box
    # and tests the next adverse corner even at the most favorable rounded starting ratio.
    limit = 10000 * (CAP - high) / (grow_work * high + shrink_reference * CAP)
    bps = limit.numerator // limit.denominator
    r, work, reference = z3.Reals('ratio work reference')
    interval = [r >= rational(low), r <= rational(high)]
    box = interval + [work >= 10000*r, work <= (10000 + grow_work*bps)*r, reference >= 10000 - shrink_reference*bps, reference <= 10000]
    next_bps = bps + 1
    corner = interval + [work == (10000 + grow_work*next_bps)*r, reference == 10000 - shrink_reference*next_bps]
    within = work <= rational(CAP)*reference
    return {'case': label, 'last_safe_whole_bp': bps, 'first_adverse_corner_over_cap_bp': next_bps, 'safe_box_reachable': check(box, z3.sat), 'over_cap_inside_safe_box': check(box + [z3.Not(within)], z3.unsat), 'next_corner_reachable': check(corner, z3.sat), 'next_corner_within_cap_for_any_rounded_ratio': check(corner + [within], z3.unsat)}


SECTION = '''// BEGIN release_sr1_receiver_charge_timing_margin
= SR-1 receiver charge and timing margin

Turn 1977 applied the R9.25-d fallback. The archived stress ratio was 0.62130. The 2,080,000 WU charge allows 0.624 of the reference workload, against 0.384 at the former 1,280,000 WU charge. R10.1 reported at most one carrier and 255 claims per block under the revised charge. Its three-multiply timing produced an informative estimate of 1,560,000 WU. The fallback uses the qualifying receiver measurement.

The sensitivity proof allows half a unit of rounding in the last printed digit of 0.62130. Holding the reference fixed, a 0.43% increase in total modeled receiver time fits under 0.624 throughout that interval. A 0.44% increase exceeds the cap throughout the interval. The same thresholds apply if only the reference time falls. If receiver time rises and reference time falls by equal percentages, 0.21% in each direction fits and 0.22% in each direction exceeds the cap. These are arithmetic limits on the aggregate ratio. The frequency of such changes across machines remains unmeasured. A fresh R10.1 run can select a higher charge if its live measurement warrants one.

= Falcon complete payment verification

Turn 1978 replayed 256 signed payments over 32 paired one-core rounds. Complete detached verification took a median 32,950.79 ns with the stock reader and 31,632.92 ns with the word reader. The median within-pair saving was 1,285.92 ns per check. The word reader won all 32 pairs. These figures cover the tested Falcon payment verifier. FE-1 operand pricing and target-wallet signing remain separate qualification questions.
// END release_sr1_receiver_charge_timing_margin
'''


def archive():
    before = DRAFT.read_bytes()
    text = before.decode('utf-8')
    normalized = text.replace('\r\n', '\n')
    marker = '// BEGIN release_sr1_receiver_charge_timing_margin'
    require(marker not in normalized or (normalized.count(marker) == 1 and SECTION in normalized), 'Existing release section differs; review before replacing')
    addition = ('\n\n' + SECTION).replace('\n', '\r\n' if '\r\n' in text else '\n')
    after = before if marker in normalized else before + addition.encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as file:
        stage = Path(file.name)
        file.write(after)
    try:
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'draft-check.pdf'
            run(['typst', 'compile', '--root', str(ROOT), str(stage), str(pdf)])
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Typst produced no PDF')
        require(DRAFT.read_bytes() == before, 'Archival draft changed during verification')
        if after != before:
            stage.chmod(DRAFT.stat().st_mode & 0o777)
            stage.replace(DRAFT)
    finally:
        stage.unlink(missing_ok=True)
    return {'changed': after != before, 'typst': 'PASS', 'draft_sha256': sha(after)}


def main():
    proofs = replay_formal()
    native = replay_native()
    rows = [certify('receiver time rises', 1, 0), certify('reference time falls', 0, 1), certify('equal opposing changes', 1, 1)]
    require([row['last_safe_whole_bp'] for row in rows] == [43, 43, 21], 'Archival prose differs from the solver certificate')
    receipt = {'status': 'PASS', 'formal_replays': proofs, 'native_replay': native, 'archived_cap_exact': str(CAP), 'starting_ratio_interval': [str(PRINTED-HALF_UNIT), str(PRINTED+HALF_UNIT)], 'sensitivity': rows, 'z3': z3.get_version_string(), 'falcon_timing_source': 'Turn 1978 archived replay', 'public_release_created': False}
    receipt['archive'] = archive()
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()
