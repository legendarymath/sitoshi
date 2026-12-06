"""Release check for the joint W3.7, R10.5 and R6.7.1 accounting model."""
import argparse
import hashlib
import json
import os
from fractions import Fraction as F
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
BLOCK = 4_000_000
RECEIVER_WU = 2_560_000
CARRIER_MIN = 2_563_861
DENSITY = F(6, 5 * BLOCK)
RECEIVER_WORK = F(96, 125)
FALCON_H = 2306
ML_H = 1024
ALPHA = DENSITY * FALCON_H
TRIGGER = 1468 * ALPHA - 1
# R6.7.1 retains the entire old FE-1 envelope, then reserves 1.5 times the trigger.
FE_WORK = (1602 * ALPHA + F(3, 2) * TRIGGER) / FALCON_H
SEPARATE_CAP = RECEIVER_WORK + (BLOCK - CARRIER_MIN) * DENSITY
SCHEDULE_SHA = '562fa01f1a59d473d9289e3b81391eda137388bf4ef263f41039383e9f8d9f8a'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def rational(value):
    value = F(value)
    return z3.RealVal(f'{value.numerator}/{value.denominator}')


def joint_proof():
    require(RECEIVER_WORK == RECEIVER_WU * DENSITY, 'receiver density')
    require(TRIGGER == F(19453, 1250000), 'stock Falcon trigger')
    require(SEPARATE_CAP == F(11988417, 10000000), 'separate-overhead target')
    require(1635 * DENSITY < FE_WORK <= 1636 * DENSITY, 'FE-1 trigger price')
    checks = {}

    def check(name, expected, *constraints):
        solver = z3.Solver()
        solver.set(timeout=15000)
        solver.add(*constraints)
        result = solver.check()
        require(result == expected, f'{name} returned {result}, expected {expected}')
        checks[name] = str(result)

    # Real counts relax the feasible region and give an upper bound on every integer mix.
    falcon, ml, fe = z3.Reals('stock_falcon ml_dsa fe1')
    counts = [falcon >= 0, ml >= 0, fe >= 0]
    sig_wu = 1468 * falcon + 3256 * ml + 1636 * fe
    sig_work = (rational((1 + TRIGGER) / FALCON_H) * falcon
                + rational(F(1, ML_H)) * ml + rational(FE_WORK) * fe)
    check('signature_work_above_paid_density', z3.unsat, *counts,
          sig_work > rational(DENSITY) * sig_wu)
    check('no_carrier_above_block_cap', z3.unsat, *counts, sig_wu <= BLOCK,
          sig_work > rational(F(6, 5)))
    for name, reserve, cap in [('base', RECEIVER_WU, F(6, 5)),
                               ('separate', CARRIER_MIN, SEPARATE_CAP)]:
        check(name + '_receiver_and_signature_work_over_cap', z3.unsat, *counts,
              sig_wu + reserve <= BLOCK, sig_work + rational(RECEIVER_WORK) > rational(cap))
        check(name + '_all_three_signature_types_fit', z3.sat, falcon == 1, ml == 1,
              fe == 1, sig_wu + reserve <= BLOCK)
    carriers = z3.Int('carriers')
    check('two_receiver_base_charges_fit', z3.unsat, carriers >= 2,
          carriers * RECEIVER_WU <= BLOCK)
    # Test necessity of the overhead assumption in this relaxation. This is a bound
    # on the model, not an assertion that a fractional mix serializes as a block.
    check('base_reservation_alone_does_not_prove_tighter_bound', z3.sat, *counts,
          sig_wu + RECEIVER_WU <= BLOCK, sig_work + rational(RECEIVER_WORK) > rational(SEPARATE_CAP))
    return checks


def replay(relative, required_output):
    path = ROOT / relative
    result = subprocess.run([sys.executable, '-B', str(path)], cwd=ROOT,
                            capture_output=True, text=True, timeout=180)
    output = result.stdout + '\n' + result.stderr
    require(result.returncode == 0 and all(token in output for token in required_output),
            f'{relative} did not reproduce its archived result\n{output[-2500:]}')
    return {'path': relative, 'source_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
            'matched': required_output}


def schedule_receipt():
    path = ROOT / 'benchmarks/pq_mixed_verify_schedule.json'
    if not path.is_file():
        return 'Turn 2047 published the dataset digest. The dataset was absent from this checkout.'
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    require(digest == SCHEDULE_SHA, f'Turn 2047 dataset digest differs: {digest}')
    return 'The stored Turn 2047 dataset matched its published SHA-256 digest.'


def public_pdf_digest():
    directory = ROOT / 'specs/releases'
    name = 'Sitoshi-PQ-BTC-v1.1.pdf'
    actual = hashlib.sha256((directory / name).read_bytes()).hexdigest()
    lines = (directory / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines()
    entries = [line for line in lines if name in line]
    require(len(entries) == 1 and actual in re.findall(r'\b[0-9a-f]{64}\b', entries[0].lower())
            and actual.startswith('095d62f49f1b'), 'public v1.1 manifest mismatch')
    return actual


def archive():
    marker = '// release-sr1-fe1-joint-work-v1'
    section = '''// release-sr1-fe1-joint-work-v1
== Recovery and signature work in a mixed block

Turn 2038 measured the smallest R10.5 recovery carrier at 2,563,861 WU. Its receiver allowance is 0.768 times the honest-block reference. The release model reserves the 2,560,000 WU receiver charge once and charges each additional signature check separately. At the R6.7.1 cost limit, stock Falcon costs 1,468 WU, ML-DSA-44 costs 3,256 WU and the proposed FE-1 charge is 1,636 WU. The model retains the full earlier FE-1 cost allowance and reserves 1.5 times the stock Falcon reopening threshold for additional work.

Z3 bounds the modeled receiver and signature work at 1.2 times the reference under those assumptions. If the other 3,861 WU of carrier overhead are also unavailable to pay for signature checks, the upper bound falls to 1.1988417. Applying this tighter bound to a transaction requires showing that its weight accounting reserves those units separately. Both bounds assume the modeled per-check CPU costs hold when the checks run together.

Turn 2047 measured the effect of check ordering on one core. For 512 stock Falcon and 512 ML-DSA checks, the median alternating-to-grouped CPU ratios were 1.007030 with fresh keys and 1.005922 with eight checks per key. Those paired ratios measure a change of order. An absolute mixed-block timing that includes FE-1 reconstruction and SR-1 verification remains open.
'''
    before = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in before else '\n'
    encoded = section.replace('\n', newline).encode('utf-8')
    if marker.encode() in before:
        require(before.count(marker.encode()) == 1 and encoded in before, 'existing archive section differs')
        return 'already archived'
    candidate = before + (newline * 2).encode() + encoded
    # Compile a sibling source so existing relative imports and assets resolve.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
        stage = Path(out.name)
    try:
        stage.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as scratch:
            result = subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage),
                                     str(Path(scratch) / 'draft.pdf')], cwd=ROOT,
                                    capture_output=True, text=True, timeout=180)
            require(result.returncode == 0, result.stderr[-3200:])
        require(DRAFT.read_bytes() == before, 'archival draft changed during typesetting')
        os.chmod(stage, stat.S_IMODE(DRAFT.stat().st_mode))
        os.replace(stage, DRAFT)
    finally:
        stage.unlink(missing_ok=True)
    return 'archived after draft compile'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    proof = joint_proof()
    replays = [replay('implementation/formal/release_falcon512_backup_ntru_residue_z3.py',
                      ['4043777', '6291968', 'unsat']),
               replay('specs/drafts/sit_bip_0001_w3_7_t005_shard443_sr1_weight_disposition.py',
                      ['PASS: W3.7', '2563861', '1.198737'])]
    report = {'z3': z3.get_version_string(), 'joint_proof': proof, 'replays': replays,
              'base_only_work_cap': '6/5', 'separate_overhead_work_cap': str(SEPARATE_CAP),
              'turn_2047_dataset': schedule_receipt(), 'public_v1_1_sha256': public_pdf_digest()}
    report['draft'] = archive() if args.archive else 'check only'
    print(json.dumps(dict(report, status='PASS'), sort_keys=True))


if __name__ == '__main__':
    main()
