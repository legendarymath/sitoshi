"""Reproduce the R6.3 timing ceiling and archive its integer certificate."""
import argparse
import hashlib
import json
import os
from fractions import Fraction as F
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
ARCHITECT = ROOT / 'specs/drafts/sit_bip_0304_r6_3_five_row_gate_d_limits.py'
RELEASES = ROOT / 'specs/releases'
CAP = 4_000_000 - 1_018
HONEST = 2_306
LIMIT = F(6, 5) * HONEST
FE_COUNT = 2_506
TITLE = '=== SIT-BIP-0304 R6.3 timing certificate'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def replay_five_rows():
    run = subprocess.run([sys.executable, str(ARCHITECT)], cwd=ROOT,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                         timeout=180)
    if run.returncode:
        raise RuntimeError(run.stdout[-6000:])
    # These are the two separately labeled result lines in the Turn 1670 transcript.
    for scenario in ('five_fd0', 'five_fdrec'):
        match = re.search(r'\b' + scenario + r'\s+c\*\s*=\s*(\d+/\d+)', run.stdout)
        require(match is not None, f'Missing R6.3 ceiling for {scenario}')
        require(F(match.group(1)) == F(7062907, 6415360), f'Changed ceiling for {scenario}')
    require(re.search(r'x86 re-judge:\s*PASS\b', run.stdout), 'Missing x86 replay result')


def check_certificate():
    # Work is expressed in stock Falcon checks. The honest homogeneous counts
    # in the R6.5 normalization are Falcon 2306, ML-DSA 1024 and SLH-DSA 496.
    ml_cost = F(HONEST, 1024)
    slh_cost = F(HONEST, 496)
    stock_work = 6 + ml_cost
    ceiling = (LIMIT - stock_work) / FE_COUNT
    used = FE_COUNT * 1591 + 6 * 1446 + 3256
    require(CAP - used == 4, 'Binding mix weight changed')
    require(ceiling == F(7062907, 6415360), 'Certificate disagrees with R6.3')
    micro_units = (ceiling * 1_000_000).__floor__()
    require(micro_units == 1100936, 'Portable cutoff changed')

    # Check the residual knapsack independently of the architect's five-row DP.
    # FD-1 count is zero in this certificate. The full replay covers recorded FD-1.
    falcon, ml, slh = z3.Ints('falcon ml slh')
    solver = z3.Solver()
    solver.add(falcon >= 0, ml >= 0, slh >= 0,
               falcon * 1446 + ml * 3256 + slh * 6721 <= CAP - FE_COUNT * 1591)
    scale = 1024 * 496
    def units(work):
        scaled = work * scale
        require(scaled.denominator == 1, 'Nonintegral work after scaling')
        return scaled.numerator
    work = falcon * scale + ml * units(ml_cost) + slh * units(slh_cost)
    solver.add(work >= units(stock_work))
    require(solver.check() == z3.sat, 'No attainable binding stock mix')
    solver.add(z3.Or(falcon != 6, ml != 1, slh != 0))
    require(solver.check() == z3.unsat, 'Another stock mix ties or exceeds the certificate')
    return {'fe_checks': FE_COUNT, 'stock_falcon_checks': 6, 'ml_dsa_44_checks': 1,
            'slh_dsa_128s_checks': 0, 'fd1_checks': 0, 'check_weight_wu': used,
            'remaining_wu_after_overhead': CAP - used, 'exact_fe_ceiling': str(ceiling),
            'portable_cutoff_millionths': micro_units, 'work_at_exact_ceiling': str(LIMIT)}


def check_public_hashes():
    files = set()
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        digest, name = line.split(maxsplit=1)
        name = Path(name.strip().lstrip('*')).name
        require(name not in files, f'Duplicate checksum for {name}')
        require(re.fullmatch(r'[0-9a-fA-F]{64}', digest), 'Invalid SHA-256 entry')
        actual = hashlib.sha256((RELEASES / name).read_bytes()).hexdigest()
        require(actual == digest.lower(), f'Public checksum mismatch for {name}')
        files.add(name)
    require({f'Sitoshi-PQ-BTC-v0.{v}.pdf' for v in range(1, 9)} <= files,
            'Missing historical release checksum')
    return len(files)


def archive(cert):
    section = f'''{TITLE}

The R6.3 model reserves 1,018 WU and prices each FE-1 check at 1,591 WU. A block with {cert['fe_checks']:,} FE-1 checks, six stock Falcon checks and one ML-DSA-44 check uses {cert['check_weight_wu']:,} WU for checks. Four WU remain after overhead. At the exact FE-1 ceiling of {cert['exact_fe_ceiling']} stock Falcon checks, this mix reaches six fifths of the honest verification budget. At this FE-1 count and with zero FD-1 checks, Z3 found that this is the only mix of stock Falcon, ML-DSA-44 and SLH-DSA-128s checks that reaches the budget.

Turn 1670 replayed all five check types and obtained the same ceiling with FD-1 priced at zero and at its recorded timing ratio. Turn 1671 independently confirmed the portable cutoff of 1.100936, rounded down to six decimal places. The recorded x86 row passes. ARM64 qualification still requires measurements of FE-1 disclosure, insertion, reference verification and slope on the target processor. SIT-BIP-0304 remains under review.
'''
    before = DRAFT.read_bytes()
    source = before.decode('utf-8')
    if TITLE in source:
        require(source.count(TITLE) == 1 and section in source.replace('\r\n', '\n'),
                'Existing certificate differs from verified text')
        return 'already present'
    newline = '\r\n' if b'\r\n' in before else '\n'
    addition = ('\n\n' + section).replace('\n', newline).encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
        candidate = Path(tmp.name)
    try:
        candidate.write_bytes(before + addition)
        with tempfile.TemporaryDirectory() as temp_dir:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                            str(Path(temp_dir) / 'draft.pdf')], cwd=ROOT, check=True)
        candidate.chmod(DRAFT.stat().st_mode & 0o777)
        require(DRAFT.read_bytes() == before, 'Draft changed during verification')
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true', help='update the private archival draft')
    args = parser.parse_args()
    cert = check_certificate()
    replay_five_rows()
    hashes = check_public_hashes()
    result = archive(cert) if args.record else 'check only'
    print(json.dumps({'status': 'PASS', 'certificate': cert, 'five_row_replay': 'PASS',
                      'x86_replay': 'PASS', 'arm64': 'pending measurements',
                      'public_pdf_hashes_checked': hashes, 'draft': result,
                      'draft_sha256': hashlib.sha256(DRAFT.read_bytes()).hexdigest(),
                      'z3_version': z3.get_version_string(), 'public_release': False}))


if __name__ == '__main__':
    main()
