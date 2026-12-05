"""Independent Turn 45 workload reconstruction and timing-scope proof.

The elapsed times are observations from Turn 45 stdout. This check rederives
its workloads without importing the benchmark or resampling its timings.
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
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
LIMIT = 4_000_000
REFERENCE = (1024, 2306)
FLOOR = (3256, 1446)
# Turn 41 reported the difference between inline and charged reference WU.
DISCLOSURE_EXTRA = (817, 458)
SCENARIOS = ('normalized', 'wallet', 'floor_only')
PATTERNS = {'ml_only': (0,), 'falcon_only': (1,), 'alternating_wallets': (0, 1)}
# Each pair is ordered ML-DSA-44, Falcon-padded-512.
TURN45 = {
    'ml_only': ((1024, 0), (1191, 0), (1228, 0)),
    'falcon_only': ((0, 2306), (0, 2660), (0, 2766)),
    'alternating_wallets': ((711, 704), (824, 820), (851, 848)),
}
MIXED_MEDIAN_NS = (41_183_866, 49_512_719)


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def replay(pattern, scenario):
    used = Fraction(0)
    counts = [0, 0]
    index = 0
    while True:
        wallet, slot = divmod(index, 8)
        profile = pattern[wallet % len(pattern)]
        if scenario == 'normalized':
            charge = Fraction(LIMIT, REFERENCE[profile])
        else:
            charge = FLOOR[profile]
            if scenario == 'wallet' and slot == 0:
                charge += DISCLOSURE_EXTRA[profile]
        if used + charge > LIMIT:
            return tuple(counts), str(LIMIT - used), str(charge)
        used += charge
        counts[profile] += 1
        index += 1


def check_workloads():
    results = {}
    for name, pattern in PATTERNS.items():
        results[name] = {}
        for scenario, expected in zip(SCENARIOS, TURN45[name]):
            counts, unused, next_charge = replay(pattern, scenario)
            require(counts == expected, (name, scenario, counts, expected))
            results[name][scenario] = {'counts': counts, 'unused_units': unused,
                                       'next_input_units': next_charge}
    return results


def solve(expected, *conditions):
    solver = z3.Solver()
    solver.set(timeout=5000)
    solver.add(*conditions)
    result = solver.check()
    require(result == expected, (str(expected), str(result), str(conditions)))
    return str(result)


def timing_scope(workloads):
    mixed = workloads['alternating_wallets']
    base = mixed['normalized']['counts']
    candidate = mixed['floor_only']['counts']
    ml, falcon = z3.Reals('ml_cost falcon_cost')
    before = base[0] * ml + base[1] * falcon
    after = candidate[0] * ml + candidate[1] * falcon
    above = 5 * after > 6 * before
    threshold = 16 * falcon > 11 * ml
    positive = (ml > 0, falcon > 0)
    work = sum(Fraction(n, h) for n, h in zip(candidate, REFERENCE))
    observed = Fraction(MIXED_MEDIAN_NS[1], MIXED_MEDIAN_NS[0])
    require(work < Fraction(6, 5) < observed, (work, observed))
    return {
        'candidate_normalized_check_work': str(work),
        'turn45_ratio_of_wall_medians': str(observed),
        'threshold_disagrees_with_cost_comparison': solve(
            z3.unsat, *positive, z3.Xor(above, threshold)),
        'positive_costs_below_threshold': solve(z3.sat, *positive, 5 * after < 6 * before),
        'positive_costs_at_threshold': solve(z3.sat, *positive, 5 * after == 6 * before),
        'positive_costs_above_threshold': solve(z3.sat, *positive, above),
    }


def replay_migration():
    script = ROOT / 'implementation/formal/migration_destination_binding_z3.py'
    run = subprocess.run([sys.executable, str(script)], cwd=ROOT, text=True,
                         capture_output=True, timeout=40)
    require(run.returncode == 0, run.stderr[-2000:] or run.stdout[-2000:])
    require('unsat' in run.stdout.lower(), 'Migration replay produced no UNSAT result')
    return {'script': script.name, 'exit': run.returncode,
            'stdout_sha256': hashlib.sha256(run.stdout.encode()).hexdigest()}


SECTION = '''== What R6.5 bounds in a mixed workload

Turn 45 timed three workloads under three accounting rules. Replaying eight-input wallets against the 4,000,000-unit budget reproduces the alternating workload: the normalized reference admits 711 ML-DSA and 704 Falcon checks, the first-disclosure wallet admits 824 and 820, and the floor-only calculation admits 851 and 848. The floor-only calculation omits first-disclosure overhead. These are ordered workload prefixes. A funded block has additional serialization requirements.

The reference and floor-only workloads took 41.184 and 49.513 ms respectively on the Turn 45 host, a ratio of 1.2022 between their median wall times. R6.5 bounds normalized check work using denominators of 1,024 ML-DSA checks and 2,306 Falcon checks. A millisecond bound would require a separate argument. For this pair, give each ML-DSA check a fixed cost M and each Falcon check a fixed cost F. Then the floor-only workload exceeds six fifths of the reference cost exactly when 16 F exceeds 11 M. This equivalence establishes that the counts permit the observed direction. The timing run does not identify a unique cause or establish a bound on other hosts.

R6.5 incorporates the SIT-BIP-0303 reference floors of 3,256 WU for ML-DSA-44, 1,446 WU for Falcon-padded-512 and 6,721 WU for SLH-DSA-SHA2-128s. Turn 48 exercised canonical disclosure, algorithm binding, exact widths and charging together in the reference validator. For SLH-DSA, Turn 49 derived an 8,025 WU reference-input lower bound and Turn 50 independently reproduced it with Bitcoin Core decoding. This reduces the SLH-only ceiling from 595 to 498 checks for one check per input. Funded validation and Red-Team sign-off remain open.
'''


def update_archive():
    original = DRAFT.read_bytes()
    section = SECTION.strip().encode()
    if section in original.replace(b'\r\n', b'\n'):
        return 'already present'
    heading = section.splitlines()[0]
    require(heading not in original, 'Existing section differs. Review before replacing it.')
    newline = b'\r\n' if b'\r\n' in original else b'\n'
    updated = original.rstrip(b'\r\n') + newline * 2 + section.replace(b'\n', newline) + newline
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as scratch:
        # A sibling source preserves every relative include in the existing draft.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
            staged = Path(tmp.name)
        try:
            staged.write_bytes(updated)
            shutil.copymode(DRAFT, staged)
            pdf = Path(scratch) / 'draft.pdf'
            compiler = shutil.which('typst')
            if compiler:
                subprocess.run([compiler, 'compile', '--root', str(ROOT), str(staged), str(pdf)],
                               cwd=ROOT, check=True, timeout=45)
            else:
                import typst
                pdf.write_bytes(typst.compile(str(staged), root=str(ROOT)))
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Draft render failed')
            require(DRAFT.read_bytes() == original, 'Archival draft changed during rendering')
            os.replace(staged, DRAFT)
        finally:
            staged.unlink(missing_ok=True)
    return 'rendered and appended'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    workloads = check_workloads()
    report = {'turn45_count_replay': workloads, 'mixed_timing': timing_scope(workloads),
              'external_commit_reveal_replay': replay_migration(),
              'z3_version': z3.get_version_string(),
              'timing_source': 'Turn 45 stdout, no new timing sample'}
    if args.update_draft:
        report['archival_edit'] = update_archive()
        report['draft_sha256'] = hashlib.sha256(DRAFT.read_bytes()).hexdigest()
    print(json.dumps(report, indent=2))
    print('PASS workload counts, fixed-cost threshold and migration replay')


if __name__ == '__main__':
    main()
