import argparse
import hashlib
import json
import os
import stat
import subprocess
import tempfile
from fractions import Fraction as F
from pathlib import Path

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.1.pdf'
V11_SHA = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'
BLOCK = 4_000_000
ML_CHARGE = 3834
ML_BASE_COUNT = 1024
LIMIT = F(6, 5)
SPREAD = F(105, 100)
M4_RATIOS = (F('1.169245'), F('1.157179'))
# M5's baseline bound divides available WU by the binding Falcon product.
BASELINE_CEILING = F(BLOCK, 1471 * 2306)
MARKER = '// release-m5-baseline-and-loaded-work-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def ceil(value):
    return -(-value.numerator // value.denominator)


def multiplier(k):
    return 1 + SPREAD * (k - 1)


def q(value):
    return z3.RealVal(str(value))


def proofs():
    prices = [ceil(BLOCK * multiplier(k) / (ML_BASE_COUNT * LIMIT)) for k in M4_RATIOS]
    require(prices == [3834, 3793], 'M4 prices failed independent exact replay')
    factor = multiplier(max(M4_RATIOS))
    per_check = factor / ML_BASE_COUNT
    capacity = BLOCK // ML_CHARGE
    first = BASELINE_CEILING // per_check + 1
    peak = capacity * per_check
    spare = BLOCK - first * ML_CHARGE
    n, other = z3.Ints('ml_checks other_wu')
    fits = [n >= 0, other >= 0, n * ML_CHARGE + other <= BLOCK]
    loaded = n * q(per_check)
    base = n * q(F(1, ML_BASE_COUNT))
    checks = {}

    def check(name, expected, *conditions):
        solver = z3.Solver()
        solver.add(*fits, *conditions)
        result = solver.check()
        require(result == expected, f'{name}: expected {expected}, got {result}')
        checks[name] = str(result)

    check('baseline_ml_above_m5_ceiling', z3.unsat, base > q(BASELINE_CEILING))
    check('loaded_crossing_before_first_count', z3.unsat, n < first, loaded > q(BASELINE_CEILING))
    check('loaded_crossing_at_first_count_with_residual_filled', z3.sat,
          n == first, other == spare, loaded > q(BASELINE_CEILING), base <= q(BASELINE_CEILING))
    check('additional_wu_at_first_count', z3.unsat, n == first, other > spare)
    check('integer_peak_reached', z3.sat, n == capacity, loaded == q(peak))
    check('greater_integer_loaded_work', z3.unsat, loaded > q(peak))
    check('loaded_ml_above_one_point_two', z3.unsat, loaded > q(LIMIT))
    return {
        'source_turns': [2100, 2105], 'm4_ml_prices_reproduced_wu': prices,
        'baseline_ceiling_exact': str(BASELINE_CEILING), 'pricing_multiplier_exact': str(factor),
        'first_count_above_baseline_in_loaded_units': first, 'wu_left_at_first_count': spare,
        'integer_ml_capacity_before_overhead': capacity, 'integer_peak_exact': str(peak),
        'integer_peak_rounded': round(float(peak), 9), 'z3': checks,
    }


def archive(result):
    previous = DRAFT.read_bytes()
    section = f'''{MARKER}
== What the M5 work ceiling measures

Turn 2105 gives a baseline work ceiling of 1.179201, rounded from 4,000,000 divided by the Falcon product of 1,471 WU and 2,306 baseline checks. Each ML-DSA-44 check contributes 1/1,024 in those units. The M4 pricing calculation also models verification under sibling-thread load. It takes the measured ML-DSA slowdown relative to Falcon and applies the 1.05 spread to the excess over one. The archived ratios of 1.169245 and 1.157179 reproduce the two charges of 3,834 and 3,793 WU.

Using the larger ratio, {result['first_count_above_baseline_in_loaded_units']:,} ML-DSA checks first exceed the numerical baseline ceiling in load-adjusted units. Their charge leaves {result['wu_left_at_first_count']:,} WU for other block weight. The 3,834 WU floor admits at most {result['integer_ml_capacity_before_overhead']:,} checks before transaction overhead. At that count the load-adjusted work is {result['integer_peak_rounded']:.9f}, below 1.2. Z3 checked the first crossing and the integer maximum with exact rationals.

These bounds cover the ML-DSA contribution under the archived relative slowdown. Actual block verification time depends on the host and the serialized workload. The T-005 report provenance and the independent Red-Team release vote remain separate review items.
'''.encode('utf-8')
    if b'\r\n' in previous:
        section = section.replace(b'\n', b'\r\n')
    marker = MARKER.encode()
    if marker in previous:
        require(previous.count(marker) == 1 and section in previous, 'existing archive entry differs')
        return 'matching entry present'
    newline = b'\r\n' if b'\r\n' in previous else b'\n'
    candidate = previous + newline * 2 + section
    temp_source = None
    try:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
            temp_source = Path(stream.name)
            stream.write(candidate)
        temp_source.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
        with tempfile.TemporaryDirectory() as directory:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp_source),
                            str(Path(directory) / 'private-check.pdf')], cwd=ROOT, check=True)
        require(DRAFT.read_bytes() == previous, 'archive changed during private compile')
        os.replace(temp_source, DRAFT)
        return 'appended after private compile'
    finally:
        if temp_source is not None:
            temp_source.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    result = proofs()
    digest = hashlib.sha256(PDF.read_bytes()).hexdigest()
    require(digest == V11_SHA, 'published v1.1 digest mismatch')
    result['public_v1_1_sha256'] = digest
    result['fresh_native_timings'] = False
    result['serialized_block_measured'] = False
    if args.archive:
        result['draft'] = archive(result)
    print(json.dumps(dict(status='PASS', **result), sort_keys=True))


if __name__ == '__main__':
    main()
