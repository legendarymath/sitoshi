"""Joint mask dimension at distinct sites after two radix-four FRI folds.

Write R(X) = sum_j X^j R_j(X^16) for 0 <= j < 16. The folds send
X^(16t+j) to U^t a^(j mod 4) b^(j div 4), where U=X^16. Multiplying R
by X^n-1 multiplies each output row by U^(n/16)-1 when 16 divides n.
We use distinct U and require this factor to be nonzero at every site.

For k sites the first k Vandermonde columns are independent. Every complete
block of 16 coefficients supplies all d field coordinates along one column
when its weights span the extension. If the first d weights are independent,
a final prefix of s weights supplies min(s,d) coordinates on the next
column. These dimensions add up until the image is the whole output space.
Uniform independent base-field coefficients then give uniform joint outputs.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
P = 2013265921
N = 32768
DOMAIN = 262144
ROOT_L = pow(31, (P - 1) // DOMAIN, P)
XI = pow(ROOT_L, DOMAIN // 16, P)
OMEGA = pow(XI, 4, P)
INV4 = pow(4, -1, P)
MODULI = {9: 2, 10: 11}
PUBLIC = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
REPLAYS = {
    'implementation/formal/release_slh128s_complete_fors_floor_z3.py': 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186',
    'implementation/redteam/sit_bip_0501_sr1_f14_johnson_commit_term_audit.py': 'fcf449a1ae080e6e4baab3d137f766cf9cc3f58a04c2e2849c7a40066aaa3077',
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def basis(d, i):
    return tuple(int(j == i) for j in range(d))


def mul(x, y):
    d = len(x)
    out = [0] * d
    for i, u in enumerate(x):
        for j, v in enumerate(y):
            e = i + j
            out[e % d] += u * v * (MODULI[d] if e >= d else 1)
    return tuple(v % P for v in out)


def power(x, exponent):
    result = basis(len(x), 0)
    while exponent:
        if exponent & 1:
            result = mul(result, x)
        x = mul(x, x)
        exponent >>= 1
    return result


def rank(columns):
    pivots = {}
    for column in columns:
        v = list(column)
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in pivots:
                scale = pow(v[i], -1, P)
                pivots[i] = [(x * scale) % P for x in v]
                break
            factor = v[i]
            v = [(x - factor * y) % P for x, y in zip(v, pivots[i])]
    return len(pivots)


def challenges(d):
    a = basis(d, 1)
    b = tuple(int(i in (1, 4)) for i in range(d))
    for x in (a, b):
        assert power(x, P ** d) == x
        for prime in ((3,) if d == 9 else (2, 5)):
            assert power(x, P ** (d // prime)) != x
    weights = [mul(power(a, j % 4), power(b, j // 4)) for j in range(16)]
    assert [rank(weights[:s]) for s in range(17)] == [min(s, d) for s in range(17)]
    return a, b, weights


def interpolate_four(values, base, challenge):
    # Recover the four coefficients from values on base * <OMEGA>, then
    # evaluate their degree-three interpolant at the extension challenge.
    d = len(challenge)
    output = [0] * d
    for i in range(4):
        coefficients = [0] * d
        for j, value in enumerate(values):
            factor = pow(OMEGA, (-i * j) % 4, P)
            for h, coordinate in enumerate(value):
                coefficients[h] += factor * coordinate
        scale = INV4 * pow(base, -i, P) % P
        term = mul(tuple(c * scale % P for c in coefficients), power(challenge, i))
        output = [(u + v) % P for u, v in zip(output, term)]
    return tuple(output)


def folded_monomial(x, exponent, a, b):
    d = len(a)
    intermediate = []
    for s in range(4):
        base = x * pow(XI, s, P) % P
        values = []
        for j in range(4):
            z = base * pow(OMEGA, j, P) % P
            value = (pow(z, N, P) - 1) * pow(z, exponent, P) % P
            values.append((value,) + (0,) * (d - 1))
        intermediate.append(interpolate_four(values, base, a))
    return interpolate_four(intermediate, pow(x, 4, P), b)


def site_fixture(k):
    points = []
    sites = set()
    for exponent in range(1, DOMAIN // 16):
        x = pow(ROOT_L, exponent, P)
        u = pow(x, 16, P)
        if pow(x, N, P) == 1 or u in sites:
            continue
        points.append(x)
        sites.add(u)
        if len(points) == k:
            return points
    raise ValueError('insufficient distinct off-trace sites')


def joint_rank(k, m, d):
    blocks, tail = divmod(m, 16)
    return min(blocks, k) * d + (min(tail, d) if blocks < k else 0)


def direct_check(d, a, b, weights):
    # This oracle uses actual point evaluations and two inverse DFTs. It does
    # not use the residue-block formula to construct its matrix columns.
    points = site_fixture(3)
    columns = []
    checked = 0
    for exponent in range(49):
        column = []
        for x in points:
            actual = folded_monomial(x, exponent, a, b)
            u = pow(x, 16, P)
            scale = (pow(x, N, P) - 1) * pow(u, exponent // 16, P) % P
            assert actual == tuple(scale * v % P for v in weights[exponent % 16])
            column.extend(actual)
        columns.append(column)
        for k in (1, 2, 3):
            assert rank([v[:k*d] for v in columns]) == joint_rank(k, len(columns), d)
            checked += 1
    return checked


def z3_threshold(d):
    k, m, blocks, tail = z3.Ints('k m blocks tail')
    dimension = z3.If(blocks >= k, k*d, blocks*d + z3.If(tail < d, tail, d))
    threshold = 16*(k-1) + d
    solver = z3.Solver()
    solver.add(k >= 1, blocks >= 0, tail >= 0, tail < 16, m == 16*blocks + tail)
    solver.add(z3.Xor(dimension == k*d, m >= threshold))
    result = solver.check()
    assert result == z3.unsat, result
    return str(result)


def run_replays():
    results = {}
    for name, expected in REPLAYS.items():
        path = ROOT / name
        assert digest(path.read_bytes()) == expected, name
        proc = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, text=True, timeout=120)
        if proc.returncode:
            raise RuntimeError(name + '\n' + (proc.stdout + proc.stderr)[-2400:])
        if 'johnson_commit' in name:
            assert 'min proven degree 9' in proc.stdout and '2^-211.3' in proc.stdout
        results[name] = {'exit': proc.returncode, 'source_sha256': expected}
    return results


def update_archive(results):
    path = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = path.read_bytes()
    heading = '== SR-1 mask dimension across distinct second-fold openings'
    section = (heading + '\n\n'
        'Consider a uniform BabyBear mask polynomial multiplied by X raised to the trace length minus one, meaning the factor (X^n − 1). '
        'After two radix-four folds, group the mask coefficients by exponent modulo 16. At distinct folded sites each complete coefficient block contributes one Vandermonde column per extension coordinate until the site space is full. Every site in this check lies off the trace subgroup.\n\n'
        'For extension degrees 9 and 10 the test uses a root t of the Turn 1246 binomial and the challenge pair (t, t⁴ + t). The first d residue weights are independent over BabyBear in degree d. For k distinct sites the first mask length giving uniform joint outputs is 16(k − 1) + d. '
        f'At 64 sites the checked thresholds are {results[9]["at_64"]["minimum_coefficients"]:,} and {results[10]["at_64"]["minimum_coefficients"]:,} independent base-field coefficients. Removing one coefficient drops the image dimension by one in each field. Direct interpolation checks the rank formula at one, two and three sites. Z3 checks the threshold arithmetic for all positive site counts, subject to the distinct-site premise.\n\n'
        'This result covers the marginal distribution of second-fold outputs for the stated challenges. Applying it to a serialized transcript requires counting its distinct sites and conditioning on earlier openings, commitments and terminal data. The complete recovery proof and SR1-F14 remain under review.\n')
    encoded = section.encode('utf-8')
    if heading.encode() in original:
        if encoded not in original:
            raise ValueError('existing archive entry differs from measured entry')
        candidate = original
    else:
        candidate = original + b'\n\n' + encoded
    with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as src:
        preview = Path(src.name)
    try:
        preview.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(preview), str(pdf)], cwd=ROOT, check=True, timeout=90)
            assert pdf.read_bytes().startswith(b'%PDF-')
        if path.read_bytes() != original:
            raise RuntimeError('archive changed during preview')
        if original == candidate:
            return 'existing entry previewed'
        shutil.copymode(path, preview)
        os.replace(preview, path)
        return 'appended after Typst preview'
    finally:
        preview.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('verification requires Python assertions')
    assert N % 16 == 0 and pow(ROOT_L, DOMAIN // 2, P) == P - 1
    assert pow(XI, 8, P) == P - 1 and pow(OMEGA, 2, P) == P - 1
    pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    assert digest(pdf.read_bytes()) == PUBLIC
    assert len(site_fixture(64)) == 64
    results = {}
    for d in MODULI:
        a, b, weights = challenges(d)
        m = 16 * 63 + d
        ranks = [joint_rank(64, length, d) for length in (m-1, m)]
        assert ranks == [64*d-1, 64*d]
        results[d] = {'direct_interpolation_prefix_checks': direct_check(d, a, b, weights), 'threshold_counterexample_z3': z3_threshold(d), 'at_64': {'minimum_coefficients': m, 'predecessor_rank': ranks[0], 'full_rank': ranks[1]}}
    replays = run_replays()
    archive = update_archive(results) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'degrees': results, 'repository_replays': replays, 'archive': archive, 'public_v07_sha256': PUBLIC, 'z3': z3.get_version_string(), 'scope': 'Joint distribution at distinct off-trace second-fold sites with independent uniform mask coefficients and the specified challenge pairs.'}, sort_keys=True))


if __name__ == '__main__':
    main()
