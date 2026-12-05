"""Exact fixed-challenge ranks for openings of a folded base-field trace.

Run with --archive to preview and append the measured result to the Typst draft.
The inputs are public test fixtures. No private recovery witness is required.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import random
import re
import stat
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
P = 2013265921
D = 10
N = 1 << 19
TRACE = 32768
MASK = 8192
QUERIES = 121
ONE = (1,) + (0,) * (D - 1)
ZERO = (0,) * D
EXTERNAL = 'implementation/formal/release_slh128s_complete_fors_floor_z3.py'
ORIGINAL = 'specs/drafts/sit_bip_0501_r7_8_certified_blowup16_profile.py'
EXTERNAL_SHA = 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186'
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def multiply(left, right):
    out = [0] * (2 * D - 1)
    for i, a in enumerate(left):
        if a:
            for j, b in enumerate(right):
                out[i + j] += a * b
    for k in range(D, len(out)):
        out[k - D] += 11 * out[k]
    return tuple(x % P for x in out[:D])


def powers4(beta):
    square = multiply(beta, beta)
    return (ONE, beta, square, multiply(square, beta))


def independent_rows(rows):
    pivots = {}
    for row in rows:
        v = list(row)
        for i in range(D):
            if not v[i]:
                continue
            if i not in pivots:
                inv = pow(v[i], -1, P)
                pivots[i] = tuple(x * inv % P for x in v)
                break
            scalar = v[i]
            v = [(a - scalar * b) % P for a, b in zip(v, pivots[i])]
    return list(pivots.values())


def challenges(fixture):
    result = []
    for layer in range(6):
        label = ('Sitoshi/release/path-rank/%d/%d' % (fixture, layer)).encode()
        beta = tuple(int.from_bytes(hashlib.sha256(label + bytes([i])).digest(), 'big') % P for i in range(D))
        full_degree = any(beta[i] for i in (1, 3, 7, 9)) or (beta[5] and any(beta[i] for i in (2, 4, 6, 8)))
        assert full_degree
        result.append(beta)
    return result


def subtree_widths(betas):
    # A subtree with 4^j base values has a unique local interpolant of degree
    # below 4^j. Its monomial k folds to the product of beta_i^digit_i(k).
    # Keep a basis of those products over the base field at each step.
    basis = [ONE]
    widths = [1]
    for beta in betas:
        basis = independent_rows(multiply(row, power) for row in basis for power in powers4(beta))
        widths.append(len(basis))
    return widths


def fold_values(values, xs, beta):
    # Independent evaluation-form implementation. Invert each four-point DFT
    # and remove the coset representative raised to the coefficient index.
    size = len(xs) // 4
    root = xs[size] * pow(xs[0], -1, P) % P
    assert pow(root, 2, P) == P - 1
    beta_powers = powers4(beta)
    folded = []
    for i in range(size):
        acc = [0] * D
        for k in range(4):
            weights = [pow(root, (-j * k) % 4, P) for j in range(4)]
            scale = pow(4 * pow(xs[i], k, P) % P, -1, P)
            coeff = tuple(scale * sum(weights[j] * values[i + j * size][c] for j in range(4)) % P for c in range(D))
            term = multiply(coeff, beta_powers[k])
            acc = [(a + b) % P for a, b in zip(acc, term)]
        folded.append(tuple(acc))
    return folded, [pow(x, 4, P) for x in xs[:size]]


def evaluation_control(betas, depth):
    size = 4 ** depth
    root = pow(31, (P - 1) // size, P)
    xs = [7 * pow(root, i, P) % P for i in range(size)]
    columns = []
    for exponent in range(size):
        points = xs
        values = [(pow(x, exponent, P),) + ZERO[1:] for x in points]
        expected = ONE
        digits = exponent
        for beta in betas[:depth]:
            values, points = fold_values(values, points, beta)
            expected = multiply(expected, powers4(beta)[digits % 4])
            digits //= 4
        assert values == [expected]
        columns.append(values[0])
    return len(independent_rows(columns))


def observation(queries, widths):
    # At layer j each opened quartet contains four nodes. Every previously
    # opened quartet already determines exactly one of these node values.
    # Each newly counted node is supported on a disjoint subtree of raw sites.
    previous = 0
    ranks = []
    raw = 0
    for layer, width in enumerate(widths):
        modulus = N // 4 ** (layer + 1)
        groups = len({q % modulus for q in queries})
        new = 4 * groups - previous
        assert new >= 0
        ranks.append(new * width)
        raw += new * 4 ** layer
        previous = groups
    assert raw == previous * 4 ** len(widths)
    # Evaluation at these distinct sites is surjective for degree < TRACE.
    # This check prevents an unrestricted-site count from being credited to
    # a trace with too few independent polynomial coefficients.
    assert raw <= TRACE
    return {'rank': sum(ranks), 'increments': ranks, 'distinct_raw_sites': raw}


def explicit_union_control(betas):
    # Compute the actual observation matrix on a 64-point domain. Two paths
    # meet in layer 1 and all three meet in layer 2. Rank its matrix columns
    # independently of the disjoint-subtree count.
    size = 64
    qs = [0, 4, 1]
    root = pow(31, (P - 1) // size, P)
    points = [7 * pow(root, i, P) % P for i in range(size)]
    pivots = {}
    for site in range(size):
        xs = points
        values = [ONE if i == site else ZERO for i in range(size)]
        col = []
        for layer in range(3):
            quarter = len(xs) // 4
            physical = sorted({q % quarter + j * quarter for q in qs for j in range(4)})
            for i in physical:
                col.extend(values[i])
            if layer < 2:
                values, xs = fold_values(values, xs, betas[layer])
        for i in range(len(col)):
            if not col[i]:
                continue
            if i not in pivots:
                inv = pow(col[i], -1, P)
                pivots[i] = [v * inv % P for v in col]
                break
            factor = col[i]
            col = [(a - factor * b) % P for a, b in zip(col, pivots[i])]
    # Scale query exponents to embed the 64-point topology in the main domain.
    scaled = [q * (N // size) for q in qs]
    predicted = observation(scaled, subtree_widths(betas[:2]))['rank']
    assert len(pivots) == predicted
    return predicted


def budget(rank, cap):
    solver = z3.Solver()
    used = z3.Int('used')
    solver.add(used >= rank, used <= cap)
    answer = solver.check()
    assert answer == (z3.sat if rank <= cap else z3.unsat)
    return str(answer)


def replay(rel):
    path = ROOT / rel
    result = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, text=True, timeout=85)
    if result.returncode:
        raise RuntimeError(rel + '\n' + (result.stdout + result.stderr)[-2500:])
    if rel == ORIGINAL:
        for pattern in (r'q\s*=\s*121', r'49,?152', r'224\.718'):
            assert re.search(pattern, result.stdout), (rel, pattern)
    return {'file': rel, 'source_sha256': digest(path), 'exit': result.returncode}


def archive(report):
    path = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = path.read_bytes()
    title = '= SR-1 seven-layer trace-opening rank'
    panel = report['fixtures'][0]
    note = ('\n\n' + title + '\n\nFor the first fixed degree-10 challenge fixture, one seven-layer radix-4 path exposed rank ' + str(panel['single_seven']['rank']) + ' over BabyBear. The first four layers of 121 paths in distinct 256-point groups exposed joint rank ' + str(panel['distinct_four']['rank']) + ' on ' + str(panel['distinct_four']['distinct_raw_sites']) + ' base evaluation sites. A repeated query had four-layer rank ' + str(panel['repeated_four']['rank']) + '. The R7.8 mask has 8,192 base-field coefficients. These ranks apply to direct openings of a folded trace at fixed challenges. Applying them to the proof wire requires identifying which trace or composition values its verifier receives. Seed authentication and complete-transcript privacy remain open.\n').encode()
    if title.encode() in original:
        assert note in original, 'existing archive entry differs'
        return 'already present'
    with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as out:
        candidate = Path(out.name)
    try:
        candidate.write_bytes(original + note)
        with tempfile.TemporaryDirectory() as temp:
            pdf = Path(temp) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True, timeout=60)
            assert pdf.read_bytes().startswith(b'%PDF-')
        assert path.read_bytes() == original, 'draft changed during preview'
        os.chmod(candidate, stat.S_IMODE(path.stat().st_mode))
        os.replace(candidate, path)
        return 'appended after preview'
    finally:
        candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    assert digest(public) == PUBLIC_SHA
    assert digest(ROOT / EXTERNAL) == EXTERNAL_SHA
    replays = [replay(rel) for rel in (EXTERNAL, ORIGINAL)]
    assert subtree_widths([ONE] * 6) == [1] * 7
    fixtures = []
    for seed in range(4):
        betas = challenges(seed)
        widths = subtree_widths(betas)
        if seed == 0:
            control = explicit_union_control(betas)
            for depth in (1, 2, 3):
                assert evaluation_control(betas, depth) == widths[depth]
        rng = random.Random(20261205 + seed)
        sampled = [rng.randrange(N) for _ in range(QUERIES)]
        single = observation([0], widths)
        distinct = observation(range(QUERIES), widths[:4])
        repeated = observation([0] * QUERIES, widths[:4])
        shared = observation(sampled, widths[:4])
        assert distinct['rank'] == QUERIES * repeated['rank']
        assert repeated['rank'] <= shared['rank'] <= distinct['rank']
        fixtures.append({'fixture': seed, 'subtree_widths': widths, 'single_seven': single, 'distinct_four': distinct, 'sampled_four': shared, 'repeated_four': repeated, 'z3_single_within_per_group_budget': budget(single['rank'], MASK // QUERIES), 'z3_distinct_joint_within_mask': budget(distinct['rank'], MASK), 'z3_sampled_joint_within_mask': budget(shared['rank'], MASK)})
    report = {'status': 'PASS', 'fixtures': fixtures, 'explicit_shared_matrix_rank': control, 'replays': replays, 'source_sha256': digest(Path(__file__)), 'public_v07_sha256': PUBLIC_SHA, 'z3_version': z3.get_version_string(), 'scope': 'Exact linear image ranks for a directly folded base-field trace, arbitrary degree-bounded input and fixed public challenges. The joint panels stop at four layers. Actual composition-oracle wiring, Fiat-Shamir conditioning, seed linkage and complete-transcript privacy require separate verification.'}
    if args.archive:
        report['archive'] = archive(report)
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
