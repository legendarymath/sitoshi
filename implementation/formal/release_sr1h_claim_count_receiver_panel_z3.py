"""Check full SR-1H receiver timings against a same-host reference block.

Run without arguments for formal checks and deterministic repository replays.
Pass --panel FILE to evaluate measurements from one host and implementation.
JSON fields: host, receiver_revision, reference_block_cpu_ns (list of samples),
receiver_cpu_ns_by_claim_count (255 lists of samples, indexed by claims minus 1).
Each receiver sample must cover the complete envelope and all of its claims.
Use the same pinned core, build and CPU-time basis for the reference and receiver.
Record any additional transaction or block work outside the receiver separately.
--credit 239 assumes independently established, disjoint raw WU for every claim.
The default credits zero. A timing panel describes only the submitted samples.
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
FORMAL = ROOT / 'implementation' / 'formal'
BLOCK = 4_000_000
DEBIT = 1_280_000
LIMIT = Fraction(6, 5)
V09 = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': (
        '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
        'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': (
        '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
        '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33'),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def worst_ratio(times, reference, credit, block=BLOCK, debit=DEBIT):
    # At fixed envelope and claim counts every assignment has the same charge.
    # Keep the greatest sum of receiver times among those assignments.
    previous = {0: 0}
    worst = block * reference  # Ordinary-only block, in ns times WU.
    for envelopes in range(1, block // debit + 1):
        base = envelopes * debit
        current = {}
        for old_count, old_time in previous.items():
            for claims, elapsed in enumerate(times, 1):
                total = old_count + claims
                if base + credit * total > block:
                    break
                current[total] = max(current.get(total, -1), old_time + elapsed)
        for claims, elapsed in current.items():
            ordinary = block - base - credit * claims
            worst = max(worst, block * elapsed + ordinary * reference)
        previous = current
    return Fraction(worst, block * reference)


def solver_check(times, reference, credit, block, debit):
    # Independent finite model: each slot is empty or picks a measured row.
    solver = z3.Solver()
    charges, durations = [], []
    for slot in range(block // debit):
        charge, duration = z3.Ints(f'charge_{slot} duration_{slot}')
        choices = [z3.And(charge == 0, duration == 0)]
        choices.extend(z3.And(charge == debit + credit * n, duration == t)
                       for n, t in enumerate(times, 1))
        solver.add(z3.Or(*choices))
        charges.append(charge)
        durations.append(duration)
    charged = z3.Sum(charges)
    solver.add(charged <= block)
    score = block * z3.Sum(durations) + (block - charged) * reference
    ratio = worst_ratio(times, reference, credit, block, debit)
    lhs = score * ratio.denominator
    rhs = block * reference * ratio.numerator
    solver.push()
    solver.add(lhs == rhs)
    require(solver.check() == z3.sat, 'computed maximum is unattained')
    solver.pop()
    solver.add(lhs > rhs)
    require(solver.check() == z3.unsat, 'Z3 found a larger total')
    return str(ratio)


def formal_checks():
    # All fixtures in this function are arithmetic controls, in arbitrary units.
    fixtures = ([5, 4, 23, 8, 31], [25, 5, 6, 4, 2], [1, 1, 1, 1, 1])
    checks = [solver_check(row, 75, credit, 100, 32)
              for row in fixtures for credit in (0, 1, 3, 8)]
    boundary = worst_ratio([29] * 255, 75, 0)
    require(boundary == LIMIT, 'zero-credit full-width boundary')
    interior = [29] * 255
    interior[126] = 30
    require(worst_ratio(interior, 75, 0) > LIMIT, 'missed interior count')
    # Symbolic production-size check. A reference block costs one time unit.
    # Integer count p is fixed per query so all constraints are linear.
    elapsed, ordinary = z3.Reals('elapsed ordinary')
    for p in range(BLOCK // DEBIT + 1):
        solver = z3.Solver()
        solver.add(elapsed >= 0, 75 * elapsed <= 29 * p,
                   ordinary >= 0, ordinary <= BLOCK - p * DEBIT,
                   5 * (BLOCK * elapsed + ordinary) > 6 * BLOCK)
        require(solver.check() == z3.unsat, f'zero-credit bound failed for {p}')
    return {'finite_z3_optima_checked': len(checks), 'zero_credit_boundary': str(boundary),
            'zero_credit_full_receiver_limit_over_reference': '29/75',
            'interior_count_control_detected': True, 'timing_fixtures': 'synthetic'}


def samples(values):
    require(isinstance(values, list) and values and
            all(type(v) is int and v > 0 for v in values),
            'each timing series needs positive integer CPU nanoseconds')
    return values


def evaluate(path, credit):
    raw = path.read_bytes()
    data = json.loads(raw)
    for field in ('host', 'receiver_revision'):
        require(isinstance(data.get(field), str) and data[field].strip(), field)
    rows = data['receiver_cpu_ns_by_claim_count']
    require(isinstance(rows, list) and len(rows) == 255, 'need rows for counts 1 through 255')
    reference = min(samples(data['reference_block_cpu_ns']))
    times = [max(samples(row)) for row in rows]
    ratio = worst_ratio(times, reference, credit)
    return {'host': data['host'], 'receiver_revision': data['receiver_revision'],
            'panel_sha256': digest(raw), 'claim_counts': len(rows),
            'receiver_samples': sum(map(len, rows)), 'min_reference_cpu_ns': reference,
            'credited_wu_per_claim': credit, 'max_modeled_ratio': str(ratio),
            'within_limit_on_submitted_samples': ratio <= LIMIT}


def replay():
    out = {}
    for name, (source_hash, expected_output) in REPLAYS.items():
        path = FORMAL / name
        require(digest(path.read_bytes()) == source_hash, f'source drift: {name}')
        run = subprocess.run([sys.executable, '-B', str(path)], cwd=ROOT,
                             stdout=subprocess.PIPE, check=True, timeout=120)
        representations = {'raw': run.stdout, 'stripped': run.stdout.strip()}
        match = next((key for key, val in representations.items()
                      if digest(val) == expected_output), None)
        require(match is not None, f'output differs from the Turn 1809 replay: {name}')
        out[name] = {'source_sha256': source_hash, 'stdout_sha256': expected_output,
                     'stdout_representation': match}
    return out


ARCHIVE = '''

// release-sr1h-claim-count-panel-v1
== SR-1H receiver cost across claim counts

Turn 1805 measured a median of 11.20 ms for the Gray column scan. Turn 1809 reproduced its column digest and measured 11.14 ms. Both measurements cover the scan alone. Turn 1807 flagged public derivation work for each claim and failed its own threshold assertion. Its proposed surcharge has no release sign-off.

At the proposed 1,280,000 WU debit, at most three envelopes fit in a 4,000,000 WU block. If ordinary validation time scales with its weight allowance, a complete receiver time of at most 29/75 of the same host's ordinary reference block is sufficient at every claim count. This bound credits only the envelope debit. At equality, three receivers and the remaining 160,000 WU of ordinary work use exactly 1.2 reference blocks of CPU time.

The release checker accepts a separate full-receiver timing series for each count from 1 through 255. The directly mined case extends beyond the proposed 23-claim relay limit. Within one host panel, the checker takes the highest submitted receiver time at each count and the lowest submitted reference time. It then computes the greatest total over all envelope mixtures in the weight model. Crediting 239 WU per claim requires independent evidence that each claim contributes those bytes in weight units on top of the envelope debit. The default credit is zero.

The formal replay checks the accounting. Hardware qualification still requires a complete receiver, a defined honest reference block, and coverage of other transaction and block validation costs. SR1-F50 and the per-claim pricing question remain open.
'''


def record():
    target = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = target.read_bytes()
    addition = ARCHIVE.encode()
    marker = b'// release-sr1h-claim-count-panel-v1'
    if marker in before:
        require(before.count(marker) == 1 and addition in before, 'archive section differs')
        return 'already recorded'
    with tempfile.TemporaryDirectory(dir=target.parent) as scratch:
        with tempfile.NamedTemporaryFile(dir=target.parent, suffix='.typ', delete=False) as f:
            candidate = Path(f.name)
        try:
            candidate.write_bytes(before + addition)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                            str(Path(scratch) / 'draft-check.pdf')], cwd=ROOT, check=True, timeout=180)
            require(target.read_bytes() == before, 'draft changed during compile')
            shutil.copymode(target, candidate)
            os.replace(candidate, target)
        finally:
            candidate.unlink(missing_ok=True)
    return 'recorded after successful draft compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--panel', type=Path)
    parser.add_argument('--credit', type=int, choices=(0, 239), default=0)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
    require(digest(public.read_bytes()) == V09, 'public v0.9 checksum mismatch')
    result = {'formal': formal_checks(), 'repository_replays': replay(),
              'public_v09_sha256': V09, 'z3_version': z3.get_version_string(),
              'hardware_panel': None, 'vote': 'WORKING'}
    if args.panel:
        panel = evaluate(args.panel, args.credit)
        result['hardware_panel'] = panel
        if not panel['within_limit_on_submitted_samples']:
            result['status'] = 'PANEL_EXCEEDS_MODEL_LIMIT'
            print(json.dumps(result, sort_keys=True))
            return 1
    if args.record:
        result['archive'] = record()
    result['status'] = 'PASS'
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
