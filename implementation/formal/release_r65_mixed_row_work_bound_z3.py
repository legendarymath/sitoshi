"""Verify the adopted R6.5 additive work model and record the result in the working draft."""
import argparse
import hashlib
import json
import math
import os
import re
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
BUDGET = 4_000_000
FLOORS = (3256, 1446, 6721)
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
MARK = '// release-editor: r65-mixed-row-work-v1'
END = '// end release-editor: r65-mixed-row-work-v1'


def reconstructed_capacity(charge):
    # Invert C = ceil(5 B / (6 H)). The upper inequality on H is strict.
    numerator = 5 * BUDGET
    low = (numerator + 6 * charge - 1) // (6 * charge)
    high = (numerator - 1) // (6 * (charge - 1))
    if low != high or (numerator + 6 * low - 1) // (6 * low) != charge:
        raise ValueError(f'Charge {charge} does not identify one integer capacity')
    return low


def expect(solver, expected):
    actual = solver.check()
    if actual != expected:
        raise RuntimeError(f'Expected {expected}, got {actual}: {solver.reason_unknown()}')
    return str(actual)


def exact_maximum(credits):
    # For each legal pair of counts, the largest remaining third count is optimal.
    # Credits are positive integers with a common denominator.
    a, b, c = FLOORS
    best = -1
    witness = None
    slices = 0
    for third in range(BUDGET // c + 1):
        available = BUDGET - third * c
        for first in range(available // a + 1):
            second = (available - first * a) // b
            score = first * credits[0] + second * credits[1] + third * credits[2]
            slices += 1
            if score > best:
                best = score
                witness = (first, second, third)
    return best, witness, slices


def verify_work():
    capacities = tuple(reconstructed_capacity(c) for c in FLOORS)
    denominator = math.lcm(*capacities)
    credits = tuple(denominator // h for h in capacities)
    best, witness, slices = exact_maximum(credits)
    counts = z3.Ints('count_3256 count_1446 count_6721')
    weight = sum(n * c for n, c in zip(counts, FLOORS))
    work = sum(n * v for n, v in zip(counts, credits))
    solver = z3.Solver()
    solver.set(timeout=30000)
    solver.add(*(n >= 0 for n in counts), weight <= BUDGET)
    solver.push()
    solver.add(5 * work > 6 * denominator)
    cap_check = expect(solver, z3.unsat)
    solver.pop()
    solver.push()
    solver.add(*(n == k for n, k in zip(counts, witness)), work == best, work > 0)
    boundary_check = expect(solver, z3.sat)
    solver.pop()
    # Check the dominance step that reduces exhaustive enumeration to two loops.
    first, second, third = counts
    second_limit = (BUDGET - FLOORS[0] * first - FLOORS[2] * third) / FLOORS[1]
    solver.push()
    solver.add(second > second_limit)
    slice_check = expect(solver, z3.unsat)
    solver.pop()
    # Independent exact maximization by count of the second and third rows.
    # This time saturate the first row, using a different slicing of the simplex.
    other_best = -1
    for second_count in range(BUDGET // FLOORS[1] + 1):
        available = BUDGET - second_count * FLOORS[1]
        for third_count in range(available // FLOORS[2] + 1):
            first_count = (available - third_count * FLOORS[2]) // FLOORS[0]
            other_best = max(other_best, first_count * credits[0] + second_count * credits[1] + third_count * credits[2])
    if other_best != best or 5 * best > 6 * denominator:
        raise RuntimeError('Exact enumeration disagrees with the independent checks')
    return {'charge_WU': FLOORS, 'reconstructed_homogeneous_capacities': capacities,
            'max_work_exact': str(Fraction(best, denominator)), 'max_work_ratio': best / denominator,
            'maximizing_counts_in_charge_order': witness,
            'charged_WU_at_maximum': sum(k*c for k, c in zip(witness, FLOORS)),
            'count_pairs_examined_first_enumeration': slices, 'second_enumeration_agrees': True,
            'above_1p2': cap_check, 'reachable_in_charge_model': boundary_check,
            'count_above_slice_limit': slice_check, 'z3': z3.get_version_string()}


def replay(relative):
    path = ROOT / relative
    run = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, text=True, timeout=120)
    if run.returncode or not re.search(r'\bPASS\b', run.stdout):
        raise RuntimeError(f'{relative} replay failed\n{run.stdout[-1200:]}\n{run.stderr[-1200:]}')
    return {'file': relative, 'sha256': hashlib.sha256(path.read_bytes()).hexdigest(), 'status': 'PASS'}


def check_public_archive():
    name = 'Sitoshi-PQ-BTC-v0.8.pdf'
    pdf = (RELEASES / name).read_bytes()
    manifest = (RELEASES / 'SHA256SUMS.txt').read_text()
    hashes = [h.lower() for line in manifest.splitlines() if name in line
              for h in re.findall(r'(?i)\b[0-9a-f]{64}\b', line)]
    digest = hashlib.sha256(pdf).hexdigest()
    if hashes != [digest] or len(pdf) != 923839 or not digest.startswith('a13db4e347ae'):
        raise ValueError('v0.8 PDF disagrees with the release manifest or council inventory')
    return digest


def update_draft(result):
    counts = ', '.join(map(str, result['maximizing_counts_in_charge_order']))
    section = '\n'.join([MARK, '== Mixed verification work under the retained R6.5 charges', '',
        'R6.29.1 retains the 3,256 WU ML-DSA-44 reference charge. In Turn 1590, a repeated-key check took 2.1089 times the stock library verification time with warm keys and 2.1208 times with shuffled keys on one x86 core. Turn 1583 used different Keccak providers for the numerator and denominator. Its ratio of 1.79 cannot price the work saved inside a stock verification.', '',
        'The mixed-row check counts one operation in row i as 1/H of a homogeneous block, where H is the integer capacity used in the R6.5 ceiling formula. The 3,256, 1,446 and 6,721 WU floors determine H uniquely in each row. With 4,000,000 WU available entirely for checks, Z3 excludes normalized additive work above 1.2.', '',
        f'Two exhaustive integer enumerations give a maximum of {result["max_work_exact"]} homogeneous blocks of work (about {result["max_work_ratio"]:.9f}). One maximizing allocation uses {counts} checks in the charge order above and consumes {result["charged_WU_at_maximum"]:,} WU. Transaction framing can further restrict which allocations fit. The model assumes additive row costs. Actual mixed-block CPU time requires measurement.', '',
        'Annex P relay review remains open. Community shard T-005/508 reports a work ratio of 64 at 640,000 WU with zero peer confirmations. The report still needs a definition of its denominator, the rule revision used, and a Core-verified accounting record before the council can attribute it to a consensus row.', END])
    original = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in original else '\n'
    source = original.decode('utf-8').replace('\r\n', '\n')
    if source.count(MARK) != source.count(END) or source.count(MARK) > 1:
        raise ValueError('Ambiguous archival section markers')
    if MARK in source:
        start = source.index(MARK)
        stop = source.index(END, start) + len(END)
        revised = source[:start] + section + source[stop:]
    else:
        revised = source + '\n\n' + section + '\n'
    with tempfile.TemporaryDirectory() as temp:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.release-mixed-', suffix='.typ', delete=False) as stream:
            candidate = Path(stream.name)
        try:
            candidate.write_bytes(revised.replace('\n', newline).encode('utf-8'))
            os.chmod(candidate, DRAFT.stat().st_mode & 0o777)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(temp) / 'review.pdf')], cwd=ROOT, check=True, timeout=180)
            if DRAFT.read_bytes() != original:
                raise RuntimeError('Draft changed during private typesetting; rerun against the current draft')
            if revised != source:
                os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    proofs = [replay('implementation/formal/release_mldsa44_hint_reference_crossover_z3.py'),
              replay('specs/drafts/sit_bip_0002_r6_29_1_withdraw_reference_discount.py')]
    result = verify_work()
    archive = check_public_archive()
    if args.update_draft:
        update_draft(result)
    print(json.dumps({'status': 'PASS', 'mixed_work': result, 'prior_checks': proofs,
                      'published_v08_sha256': archive, 'working_draft_typeset': args.update_draft,
                      'community_508_attribution': 'open', 'public_release': False}))


if __name__ == '__main__':
    main()
