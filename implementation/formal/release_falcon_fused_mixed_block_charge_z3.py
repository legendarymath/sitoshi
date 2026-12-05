"""Check integer Falcon pricing against the published T1065 paired median.

Run directly for verification. Add --update-archive to compile and install
an archival note after verification. The model counts standard-check equivalents.
"""
import argparse
import hashlib
import json
import os
from fractions import Fraction
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
DATA = ROOT / 'benchmarks/falcon_committed_key_fused_verify.json'
DATA_HASH = '7e4a98e390aedf7e230feafa62ac7e173997106f7cfc31be357a308ac436b26b'
FUSED = ROOT / 'implementation/consensus/falcon_committed_key_fused_verify.py'
BASELINES = {
    'implementation/formal/release_pq_frame_overhead_z3.py': '659a3d8f684d486920280bc16adb2e7f510f1d032ba6af140955db4fbd1e9609',
    'implementation/formal/release_ots_key_reference_scope_z3.py': '4a9ba71a4a8146e6f44bab18ebb4574f56d7a5ecc647607b735f1072164bb247',
    'implementation/crypto/bip86_signed_digit_limb_lookup.py': '6f4b678c26626660b68084034efbd8373b986a948a05466824301b13691e3628',
}
CAP = 4_000_000
LIMIT = Fraction(13_836, 5)
REFERENCE = 1_446
FD1 = 1_780
RATIO = Fraction('1.266907162788383')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def execute(*args):
    return subprocess.run(args, cwd=ROOT, text=True, capture_output=True, timeout=180)


def checked_output(proc):
    require(proc.returncode == 0, (proc.stderr + proc.stdout)[-2200:])
    return proc.stdout.strip()


def last_record(output):
    decoder = json.JSONDecoder()
    for line in reversed(output.splitlines()):
        if line.startswith('{'):
            try:
                value, _ = decoder.raw_decode(output[output.rfind('\n' + line) + 1:] if '\n' + line in output else output)
            except ValueError:
                continue
            if isinstance(value, dict) and 'status' in value:
                return value
    raise ValueError('Missing machine-readable verification result')


def replay_baselines():
    for name, expected in BASELINES.items():
        path = ROOT / name
        require(digest(path) == expected, f'Baseline source changed: {name}')
        out = checked_output(execute(sys.executable, str(path)))
        if name.endswith('bip86_signed_digit_limb_lookup.py'):
            record = last_record(out)
            require(record['status'] == 'PASS' and record['checked_mode_window_digit_cases'] == 4896, 'T1059 coverage mismatch')
            require(record['independent_public_keys'] == 34, 'T1059 public-key mismatch')
            require(record['totals_including_digit_booleanity'] == {'ordinary': 868, 'shifted': 817, 'signed': 666}, 'T1059 product count mismatch')


def replay_falcon():
    if not DATA.is_file():
        return {'status': 'fixture_absent', 'pricing_input': 'published T1065 paired median', 'path': str(DATA.relative_to(ROOT))}
    require(digest(DATA) == DATA_HASH, 'Falcon fixture differs from T1065')
    run = execute(sys.executable, str(FUSED), '--replay', str(DATA))
    if run.returncode == 2 and 'unrecognized arguments:' in run.stderr and str(DATA) in run.stderr:
        run = execute(sys.executable, str(FUSED), '--replay')
    record = last_record(checked_output(run))
    require(record.get('replay') is True and record['status'] == 'PASS', 'Expected saved-fixture replay')
    require(digest(DATA) == DATA_HASH and record['dataset_sha256'] == DATA_HASH, 'Replayed fixture hash mismatch')
    require(record['keys'] == 48 and record['keys_with_zero_slots'] == 2, 'Falcon fixture coverage changed')
    require(record['median_recovery_operand_bytes'] == 614, 'Falcon operand size changed')
    require(Fraction(str(record['paired_median_fused_over_standard'])) == RATIO, 'Paired median mismatch')
    return {'status': 'replayed', 'sha256': DATA_HASH, 'keys': record['keys'], 'pricing_input': 'saved paired median'}


def ceil_fraction(value):
    return -(-value.numerator // value.denominator)


def peak_work(charge, allow_references):
    # For a fixed recovery count, each remaining reference increases work by one.
    # This therefore checks every possible recovery count without enumerating
    # all reference counts for each one. All comparisons use exact integers.
    best = (-1, 0, 0)
    for recovered in range(CAP // charge + 1):
        references = (CAP - recovered * charge) // REFERENCE if allow_references else 0
        work_numerator = recovered * RATIO.numerator + references * RATIO.denominator
        best = max(best, (work_numerator, recovered, references))
    work, recovered, references = best
    return Fraction(work, RATIO.denominator), recovered, references


def verify_charge(charge, allow_references):
    peak, recovery_count, ref_count = peak_work(charge, allow_references)
    recovered, references = z3.Ints('recovered references')
    s = z3.Solver()
    s.set(timeout=15000)
    s.add(recovered >= 0, references >= 0, charge * recovered + REFERENCE * references <= CAP)
    if not allow_references:
        s.add(references == 0)
    work = recovered * RATIO.numerator + references * RATIO.denominator
    s.add(work * LIMIT.denominator > LIMIT.numerator * RATIO.denominator)
    if peak > LIMIT:
        # Replay the enumerator's concrete witness. For a safe price, leave
        # both counts free so UNSAT covers the entire stated domain.
        s.add(recovered == recovery_count, references == ref_count)
    answer = s.check()
    require(answer == (z3.sat if peak > LIMIT else z3.unsat), f'Enumeration/Z3 mismatch at {charge}: {answer}')
    return {'charge_wu': charge, 'mixtures': allow_references, 'peak_standard_check_equivalents': str(peak), 'over_limit': peak > LIMIT, 'z3_over_limit': str(answer)}


def audit():
    proportional = ceil_fraction(RATIO * CAP / LIMIT)
    require(proportional == 1832, 'T1065 proportional price changed')
    cases = [verify_charge(charge, mixed) for charge in (FD1 - 1, proportional - 1, proportional) for mixed in (False, True)]
    require([case['over_limit'] for case in cases] == [True, True, False, True, False, False], 'Boundary controls changed')
    # At a lower price every previously feasible count pair still fits, so the
    # adjacent unsafe/safe pair establishes the minimum in this exact model.
    return {'minimum_mixed_charge_wu': proportional, 'excess_over_fd1_wu': proportional - FD1, 'max_proportional_ratio_for_1779_wu': str(Fraction(FD1 - 1, CAP) * LIMIT), 'cases': cases}


def archive_note(price):
    marker = '// release-falcon-fused-mixed-block-charge'
    section = f'''{marker}
== Falcon first disclosure under mixed block pricing
Turn 1065 tested 48 signed payments on one core. Median verification took
39.704 µs with the standard key, 88.329 µs with recovery followed by stock
verification, and 50.239 µs with fused recovery. The median recovery operand
was 614 bytes. The paired median cost of fused recovery was 1.266907 times
the standard check.

At that measured ratio, assign a standard-check cost of one to a 1,446 WU
key reference and allow these two input classes to use up to 4,000,000 WU.
A charge of {price - 1:,} WU keeps a recovery-only block within 2,767.2 standard
checks. Mixing recoveries with references can exceed that budget. Exact
integer enumeration and Z3 give {price:,} WU as the smallest charge covering
every mix in this model, {price - FD1} WU above the 1,780 WU FD-1 first disclosure.

The model reserves no weight for block or transaction overhead. The paired
median describes this host and fixture. Consensus admission would require a
worst-case cost bound and complete-block verification evidence. R6.21 retains
FD-1 as the first-disclosure encoding for Falcon in the proposed 0xc2 leaf.
'''
    old = ARCHIVE.read_bytes()
    source = old.decode('utf-8').replace('\r\n', '\n')
    if marker in source:
        require(source.count(marker) == 1 and section in source, 'Existing archival section differs')
        candidate = old
    else:
        newline = '\r\n' if b'\r\n' in old else '\n'
        candidate = old + (newline * 2 + section.replace('\n', newline)).encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=ARCHIVE.parent, suffix='.typ', delete=False) as tmp:
        temp_path = Path(tmp.name)
    try:
        temp_path.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as directory:
            checked_output(execute('typst', 'compile', '--root', str(ROOT), str(temp_path), str(Path(directory) / 'check.pdf')))
        require(ARCHIVE.read_bytes() == old, 'Archive changed during compilation')
        if candidate != old:
            shutil.copymode(ARCHIVE, temp_path)
            os.replace(temp_path, ARCHIVE)
        return digest(ARCHIVE)
    finally:
        temp_path.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-archive', action='store_true')
    args = parser.parse_args()
    require(digest(PUBLIC) == PUBLIC_HASH, 'Public v0.7 checksum mismatch')
    prices = audit()
    replay_baselines()
    falcon = replay_falcon()
    result = {'status': 'PASS', 'z3_version': z3.get_version_string(), 'public_v07_sha256': PUBLIC_HASH, 'baseline_sources_replayed': BASELINES, 'falcon_fixture': falcon, 'pricing': prices, 'scope': 'Exact count bound at the T1065 paired median. Two abstract input classes, full 4M WU available. Whole-block timing and worst-case execution cost remain open.'}
    if args.update_archive:
        result['compile_checked_archive_sha256'] = archive_note(prices['minimum_mixed_charge_wu'])
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
