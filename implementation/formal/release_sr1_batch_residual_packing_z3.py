"""Check coefficient packing for one fixed-polynomial SR-1 batch identity test."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import z3
from sympy import isprime

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
P = 18446742974197923841
NONRESIDUE = 19
OWNERS = 1024
ROWS = 446218240
MASK_COEFFICIENTS = 2048
ERROR_DENOMINATOR = 1 << 224
REPLAY_FILES = {
    'implementation/formal/release_slh128s_complete_fors_floor_z3.py': 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186',
    'specs/drafts/sit_bip_0501_r7_bound_masked_transcript.py': '00f763981c644b81bcf847f33379947b8ad0f72f75abbd692b75a869feb92549',
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def unsat(*constraints):
    solver = z3.Solver()
    solver.add(*constraints)
    result = solver.check()
    require(result == z3.unsat, f'expected unsat, got {result}')
    return str(result)


def replay():
    # Older release drivers can preview or annotate their draft. Replay in a disposable tree.
    reports = {}
    with tempfile.TemporaryDirectory(prefix='sr1-packing-replay-') as directory:
        work = Path(directory)
        for name in ('specs', 'implementation', 'benchmarks', 'site/data'):
            src = ROOT / name
            if src.is_dir():
                shutil.copytree(src, work / name, ignore=shutil.ignore_patterns('__pycache__', 'target', '.git'))
        for name, expected in REPLAY_FILES.items():
            require(digest(work / name) == expected, f'archived source digest mismatch for {name}')
            run = subprocess.run([sys.executable, name], cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=900)
            require(run.returncode == 0 and 'PASS' in run.stdout, f'{name} replay failed\n{run.stdout[-3500:]}')
            report = {'exit': run.returncode, 'sha256': expected}
            if 'r7_bound_masked' in name:
                decoder = json.JSONDecoder()
                record = None
                for match in re.finditer(r'\{', run.stdout):
                    try:
                        value, _ = decoder.raw_decode(run.stdout[match.start():])
                    except ValueError:
                        continue
                    if isinstance(value, dict) and value.get('status') == 'PASS' and 'srb_owner_record' in value:
                        record = value['srb_owner_record']
                        break
                require(record is not None and (record['r6_bytes'], record['r7_bytes'], record['saved_at_N_1024']) == (64, 32, 32768), 'R7 owner-record benchmark did not reproduce')
                report['owner_record'] = record
                summaries = [line for line in run.stdout.splitlines() if line.startswith('PASS: R7')]
                require(bool(summaries), 'missing R7 live proof measurement')
                report['current_measurement'] = summaries[-1]
            reports[name] = report
    return reports


def budget():
    require(ROWS % OWNERS == 0, 'row model must divide evenly')
    n = 1 << (ROWS // OWNERS - 1).bit_length()
    # Conditional degree bounds for one column per check. Z_H has degree n.
    # T = T_base + Z_H R with deg(T_base) < n and deg(R) < h.
    trace = n + MASK_COEFFICIENTS - 1
    quotient = 2 * trace - n
    residual = max(2 * trace, trace, n + quotient)
    t, q = z3.Ints('trace_degree claimed_quotient_degree')
    degree_check = unsat(t <= trace, q <= quotient, z3.Or(2*t > residual, t > residual, n+q > residual))
    limit = P**4 // ERROR_DENOMINATOR
    require(limit == 4294966272 and n == 524288, 'prior field or row bound changed')
    profiles = {}
    for name, stride in [('exact', residual + 1), ('power_of_two', 1 << residual.bit_length())]:
        # The last occupied block ends at degree residual, even when its slot has padding.
        def highest(channels):
            return (OWNERS * channels - 1) * stride + residual
        capacity = (1 + (limit - residual) // stride) // OWNERS
        require(highest(capacity) * ERROR_DENOMINATOR <= P**4 < highest(capacity + 1) * ERROR_DENOMINATOR, 'degree boundary mismatch')
        channels = z3.Int('channels_' + name)
        overflow_check = unsat(channels >= capacity + 1, highest(channels) * ERROR_DENOMINATOR <= P**4)
        left, right, i, j = z3.Ints('left right i j')
        collision_check = unsat(left >= 0, right > left, right < OWNERS * capacity, i >= 0, i <= residual, j >= 0, j <= residual, left * stride + i == right * stride + j)
        profiles[name] = {'stride': stride, 'checks_per_owner': capacity, 'last_passing_degree': highest(capacity), 'first_excluded_degree': highest(capacity+1), 'larger_capacity': overflow_check, 'coefficient_overlap': collision_check}
    require((profiles['exact']['checks_per_owner'], profiles['power_of_two']['checks_per_owner']) == (3, 2), 'packing comparison did not reproduce')
    return {'rows_per_owner': ROWS // OWNERS, 'padded_rows_per_owner': n, 'trace_degree': trace, 'claimed_quotient_degree': quotient, 'identity_degree': residual, 'degree_overflow': degree_check, 'quartic_degree_limit': limit, 'profiles': profiles}


ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)


def add(a, b):
    return tuple((x+y) % P for x, y in zip(a, b))


def mul(a, b):
    product = [0] * 7
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            product[i+j] += x*y
    for k in range(6, 3, -1):
        product[k-4] += NONRESIDUE * product[k]
    return tuple(v % P for v in product[:4])


def power(point, exponent):
    value = ONE
    while exponent:
        if exponent & 1:
            value = mul(value, point)
        point = mul(point, point)
        exponent >>= 1
    return value


def evaluate(coefficients, point):
    value = ZERO
    for coefficient in reversed(coefficients):
        value = add(mul(value, point), coefficient)
    return value


def arithmetic_fixture():
    # For p = 1 mod 4, a nonsquare a gives the irreducible binomial X^4-a.
    require(isprime(P) and P % 4 == 1 and pow(NONRESIDUE, (P-1)//2, P) == P-1, 'quartic field certificate failed')
    require(power((0, 1, 0, 0), 4) == (NONRESIDUE, 0, 0, 0), 'field reduction mismatch')
    # Short residuals allow independent dense evaluation across every owner boundary.
    # This fixture checks the evaluation algorithm. The solver handles the full degrees.
    rows = [[((1 + owner + 17*channel + 31*k) % P, 0, 0, 0) for k in range(5)] for owner in range(OWNERS) for channel in range(3)]
    comparisons = 0
    for point in [(2, 1, 0, 0), (7, 0, 3, 1)]:
        values = [evaluate(row, point) for row in rows]
        for stride in (5, 8):
            dense = []
            for index, row in enumerate(rows):
                if index:
                    dense.extend([ZERO] * (stride-len(row)))
                dense.extend(row)
            require(evaluate(dense, point) == evaluate(values, power(point, stride)), 'packed and dense evaluations disagree')
            comparisons += 1
    return {'owners': OWNERS, 'fixture_checks_per_owner': 3, 'fixture_degree': 4, 'dense_comparisons': comparisons}


def archive(result):
    start = '// BEGIN SR1-BATCH-RESIDUAL-PACKING'
    end = '// END SR1-BATCH-RESIDUAL-PACKING'
    section = f'''{start}
== A field challenge for a batch of recovery equations

Turn 1195 measured a spend-bound, masked SR-1 Booleanity fixture at 118,472 bytes and 20.72 ms verification on the Core pod. The second proof occupied 118,856 bytes. The unmasked baseline occupied 100,008 bytes and took 18.24 ms. These measurements cover one Booleanity fixture. A complete BIP-32 recovery proof and an independent Red-Team clearance remain open.

The following calculation applies Turn 1196's quartic field to the Turn 1185 model of 446,218,240 rows for 1,024 owners. It assumes a separately padded domain of {result['padded_rows_per_owner']:,} rows per owner and a fresh mask with 2,048 coefficients per trace column. With those choices the masked trace has degree at most {result['trace_degree']:,}. Given a claimed quotient of degree at most {result['claimed_quotient_degree']:,}, the verifier checks `T² − T − Z_H Q`. Its residual can have degree {result['identity_degree']:,}.

Number the residuals in a fixed statement order. Multiply residual number `j` by `X^(j s)` before summing. A spacing `s` greater than the residual degree gives each residual its own coefficients, so any nonzero residual makes the combined polynomial nonzero. At exact spacing {result['profiles']['exact']['stride']:,}, three checks per owner fit the single-draw degree budget. At power-of-two spacing {result['profiles']['power_of_two']['stride']:,}, two fit. The calculation counts the actual last coefficient in both layouts.

The root bound is conditional on degree enforcement, binding every residual before a uniform quartic draw, and checking its evaluation correctly. It bounds one fixed nonzero polynomial's chance of evaluating to zero by degree divided by field size. The count supplies no end-to-end Fiat–Shamir or quantum soundness estimate, aggregate proof size, or verifier timing. The full recovery relation still needs a count and degree bound for all its checks.
{end}
'''
    # Lock the directory across preview and replacement. A changed source invalidates the preview.
    fd = os.open(DRAFT.parent, os.O_RDONLY)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        original = DRAFT.read_bytes()
        addition = section.encode('utf-8')
        if addition in original:
            return 'already recorded'
        require(start.encode() not in original and end.encode() not in original, 'conflicting archive section')
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            candidate = Path(handle.name)
        try:
            candidate.write_bytes(original + b'\n\n' + addition)
            shutil.copymode(DRAFT, candidate)
            with tempfile.TemporaryDirectory() as temp:
                preview = Path(temp) / 'preview.pdf'
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(preview)], cwd=ROOT, check=True, timeout=240)
                require(preview.stat().st_size > 0, 'empty Typst preview')
            require(DRAFT.read_bytes() == original, 'draft changed during preview')
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
        return 'appended after preview compile'
    finally:
        os.close(fd)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(digest(PDF) == PUBLIC_HASH, 'public v0.7 digest mismatch')
    result = budget()
    fixture = arithmetic_fixture()
    replays = replay()
    require(digest(PDF) == PUBLIC_HASH, 'public v0.7 changed during replay')
    action = archive(result) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'degree_budget': result, 'field_arithmetic': fixture, 'replays': replays, 'archive': action, 'public_v07_sha256': PUBLIC_HASH, 'z3_version': z3.get_version_string(), 'scope': 'Fixed bounded residuals and one uniform challenge. No full HMAC relation, native batch proof, or Fiat-Shamir security estimate.'}, sort_keys=True))


if __name__ == '__main__':
    main()
