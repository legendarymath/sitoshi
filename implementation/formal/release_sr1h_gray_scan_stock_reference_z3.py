"""Check the SR-1H receiver allowance using T1805's paired stock-verification unit."""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

import z3


ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
BENCH = Path('implementation/consensus/sr1h_gray_scan_column_benchmark.py')
DATA = Path('benchmarks/sr1h_gray_scan_column_benchmark.json')
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
PUBLIC_HASH = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
CAP, DEBIT, ML_WU, BATCH = 4_000_000, 1_280_000, 3_256, 128
HISTORICAL = Fraction('5.289374012214235')
MARK = '// release-editor: sr1h-gray-stock-reference-v1'
NOTE = '''
== SR-1H verification cost against a stock ML-DSA reference

Turn 1805 measured the column reconstruction step at 15.94 ms for the direct scan and 11.20 ms for the Gray scan. The Gray scan was faster in all 12 pairs. Its median paired cost was 5.289 times the CPU time for a batch of 128 stock ML-DSA-44 verifications on the same core.

For a reference calculation, assign 3,256 WU to each ordinary verification and 1,280,000 WU to each SR-1H envelope. Count only these charges and use stock signature verification as the unit of CPU work. A full reference block then holds 1,228 ordinary checks. Three envelopes leave space for 49 ordinary checks. To stay within 1.2 times reference work, each complete receiver may consume at most 7,123/1,920 batches of 128 verifications, or about 3.710 batches. The Turn 1805 isolated scan exceeded that allowance. This comparison uses the paired timing ratio directly.

SR1-F50 remains open. Transaction overhead, other block-validation work and the interaction between row generation and scanning in a fused receiver require separate measurement. Qualification still calls for a complete receiver and an honest reference block measured on the same consumer host.
'''


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run_script(path, cwd):
    result = subprocess.run([sys.executable, str(path)], cwd=cwd, capture_output=True,
                            env=dict(os.environ, PYTHONDONTWRITEBYTECODE='1'), timeout=180)
    if result.returncode:
        raise RuntimeError(f'{path.name} failed ({result.returncode})\n' +
                           (result.stdout + result.stderr)[-4000:].decode(errors='replace'))
    return result.stdout


def prove_ceiling():
    stock_capacity = CAP // ML_WU
    max_envelopes = CAP // DEBIT
    target = Fraction(6 * stock_capacity, 5)
    rows = []
    for count in range(1, max_envelopes + 1):
        ordinary = (CAP - count * DEBIT) // ML_WU
        rows.append((count, ordinary, (target - ordinary) / (count * BATCH)))
    limit = min(row[2] for row in rows)
    require((stock_capacity, rows[-1], limit) ==
            (1228, (3, 49, Fraction(7123, 1920)), Fraction(7123, 1920)), 'charge fixture drift')
    ordinary = z3.Int('ordinary')
    cost = z3.Real('receiver_cost_in_batches')
    q = z3.Q(limit.numerator, limit.denominator)
    t = z3.Q(target.numerator, target.denominator)
    checks = []
    for count in range(max_envelopes + 1):
        solver = z3.Solver()
        solver.add(ordinary >= 0, ordinary * ML_WU + count * DEBIT <= CAP,
                   cost >= 0, cost <= q, ordinary + count * BATCH * cost > t)
        checks.append(str(solver.check()))
    require(checks == ['unsat'] * (max_envelopes + 1), 'mixed workload exceeds limit')
    count, remaining, _ = next(row for row in rows if row[2] == limit)
    tight = z3.Solver()
    tight.add(cost > q, remaining + count * BATCH * cost <= t)
    require(tight.check() == z3.unsat, 'ceiling is loose')
    require(remaining + count * BATCH * limit == target, 'boundary equality failed')
    return limit, {'ordinary_reference_checks': stock_capacity, 'target_in_ordinary_checks': str(target),
                   'rows': [{'envelopes': k, 'ordinary_checks': m, 'max_batches': str(r)} for k, m, r in rows],
                   'over_limit_at_or_below_ceiling_by_count': checks, 'larger_cost_safe_at_binding_mix': 'unsat'}


def replay_scan():
    # The benchmark writes its own dataset. Give it a private tree so the Benchmarker can run concurrently.
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        shutil.copytree(ROOT / 'implementation', work / 'implementation', ignore=shutil.ignore_patterns('__pycache__'))
        (work / 'benchmarks').mkdir()
        stdout = run_script(work / BENCH, work)
        reports = []
        for line in stdout.splitlines():
            try:
                row = json.loads(line, parse_float=Decimal)
            except ValueError:
                continue
            if isinstance(row, dict) and 'median_gray_stage_over_128_stock_verifies' in row:
                reports.append(row)
        require(len(reports) == 1 and reports[0].get('status') == 'PASS', 'missing unique passing benchmark report')
        row = reports[0]
        require(row['dataset'] == DATA.as_posix() and (work / DATA).is_file(), 'fresh dataset missing')
        ratio = Fraction(row['median_gray_stage_over_128_stock_verifies'])
        require(ratio > 0, 'invalid paired timing ratio')
        return ratio, {'benchmark_source_sha256': sha((work / BENCH).read_bytes()),
                       'dataset_sha256': sha((work / DATA).read_bytes()), 'columns_sha256': row['columns_sha256'],
                       'direct_median_ms': str(row['direct_median_ms']), 'gray_median_ms': str(row['gray_median_ms']),
                       'gray_faster_pairs': row['gray_faster_pairs'], 'median_paired_batches': str(row['median_gray_stage_over_128_stock_verifies'])}


def update_archive():
    original = DRAFT.read_bytes()
    addition = ('\n' + MARK + '\n' + NOTE).encode()
    if MARK.encode() in original:
        require(original.count(MARK.encode()) == 1 and addition in original, 'archive entry differs from verified text')
        return 'already present'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='gray_stock_', suffix='.typ', delete=False) as fp:
        candidate = Path(fp.name)
    try:
        candidate.write_bytes(original + addition)
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp) / 'preview.pdf')],
                           cwd=ROOT, check=True, timeout=150)
        require(DRAFT.read_bytes() == original, 'archive changed during preview')
        shutil.copymode(DRAFT, candidate)
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'appended after preview compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    require(sha(PUBLIC.read_bytes()) == PUBLIC_HASH, 'public v0.9 digest mismatch')
    limit, proof = prove_ceiling()
    replays = {}
    for name in ('release_mldsa44_hint_reference_crossover_z3.py', 'release_sr1h_scalar_range_prefix_deficits_z3.py'):
        path = FORMAL / name
        out = run_script(path, ROOT)
        replays[name] = {'exit': 0, 'source_sha256': sha(path.read_bytes()), 'stdout_sha256': sha(out)}
    ratio, measurement = replay_scan()
    report = {'status': 'PASS', 'vote': 'WORKING', 'v09_sha256': PUBLIC_HASH, 'z3_version': z3.get_version_string(),
              'proof': proof, 'turn_1805_above_model_ceiling': HISTORICAL > limit, 'fresh_replay': measurement,
              'fresh_scan_above_model_ceiling': ratio > limit, 'repository_replays': replays,
              'scope': 'Isolated scan and stock-verification CPU. Charge-only comparison. Integrated receiver and honest block timing remain open.'}
    report['archive'] = update_archive() if args.update_draft else 'check only'
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
