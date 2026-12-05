"""Check the SR-1 base-trace mask image on three adjacent radix-four layers.

Each disjoint 64-point group opens a raw quartet, its four first-fold
siblings, and its four second-fold siblings. The first-fold siblings
encode all 16 underlying base values because 1,a,a^2,a^3 are independent.
After conditioning on those 16 values in each group, the remaining mask is
A(X)R(X), where A is a product of factors X^16-y. On the three other
16-point cosets per group, A and the trace vanisher are nonzero constants.
For R = sum X^r R_r(X^16), the second-fold weights are a^(r%4)b^(r//4).
The first d weights form a basis. At each power of X^16 the available
weights form a prefix, so the last incomplete block adds its prefix rank.
This is an exact image calculation for the specified linear observations.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
P = 2013265921
N = 1 << 18
TRACE = 1 << 15
OMEGA = pow(31, (P - 1) // N, P)
W64 = pow(OMEGA, N // 64, P)
I4 = pow(W64, 16, P)
INV4 = pow(4, -1, P)
PDF_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
REPLAYS = {
    'implementation/formal/release_slh128s_complete_fors_floor_z3.py': 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186',
    'implementation/redteam/sit_bip_0501_sr1_f14_johnson_commit_term_audit.py': 'fcf449a1ae080e6e4baab3d137f766cf9cc3f58a04c2e2849c7a40066aaa3077',
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rank(rows):
    pivots = {}
    for row in rows:
        v = [x % P for x in row]
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in pivots:
                inv = pow(v[j], -1, P)
                pivots[j] = [x * inv % P for x in v]
                break
            factor = v[j]
            v = [(x - factor * y) % P for x, y in zip(v, pivots[j])]
    return len(pivots)


class Field:
    def __init__(self, degree, constant):
        self.d = degree
        self.c = constant
        self.one = [1] + [0] * (degree - 1)
        self.a = [0, 1] + [0] * (degree - 2)
        self.b = self.a.copy()
        self.b[4] = 1
        self.ap = self.powers(self.a, 4)
        self.bp = self.powers(self.b, 4)
        self.weights = [self.mul(self.ap[r % 4], self.bp[r // 4]) for r in range(16)]
        require(rank(self.powers(self.b, degree)) == degree, 'second challenge degree')
        require(rank(self.weights[:degree]) == degree, 'fold weight prefix')

    def mul(self, u, v):
        out = [0] * self.d
        for i, x in enumerate(u):
            for j, y in enumerate(v):
                k = i + j
                out[k % self.d] += x * y * (self.c if k >= self.d else 1)
        return [x % P for x in out]

    def powers(self, u, count):
        out = [self.one]
        while len(out) < count:
            out.append(self.mul(out[-1], u))
        return out

    def scale(self, u, k):
        return [x * k % P for x in u]

    def fold(self, values, base, challenge_powers):
        # Invert the four evaluations at base*i^j, then evaluate at the challenge.
        out = [0] * self.d
        for r in range(4):
            coef = [0] * self.d
            for j, v in enumerate(values):
                factor = pow(I4, (-r * j) % 4, P)
                coef = [(x + factor * y) % P for x, y in zip(coef, v)]
            coef = self.scale(coef, INV4 * pow(base, -r, P))
            term = self.mul(coef, challenge_powers[r])
            out = [(x + y) % P for x, y in zip(out, term)]
        return out


def geometry(count):
    require(0 < count <= N // 64, 'path count')
    bases = [31 * pow(OMEGA, j, P) % P for j in range(count)]
    sites = [pow(t * pow(W64, b, P), 16, P) for t in bases for b in range(4)]
    require(len(set(sites)) == 4 * count, 'overlapping second-fold sites')
    require(all(pow(y, TRACE // 16, P) != 1 for y in sites), 'trace vanisher zero')
    return bases, sites


def direct_view(field, t, coeffs):
    raw = []
    first = []
    second = []
    for b in range(4):
        quartets = []
        for h in range(4):
            base = t * pow(W64, b + 4 * h, P) % P
            vals = []
            for j in range(4):
                x = base * pow(I4, j, P) % P
                value = 0
                for c in reversed(coeffs):
                    value = (value * x + c) % P
                value = value * (pow(x, TRACE, P) - 1) % P
                vals.append(field.scale(field.one, value))
                if b == h == 0:
                    raw.append(value)
            quartets.append(field.fold(vals, base, field.ap))
        if b == 0:
            first = sum(quartets, [])
        second.extend(field.fold(quartets, pow(t * pow(W64, b, P), 4, P), field.bp))
    return raw + first + second


def monomial_view(field, t, e):
    def image(base, stride, weight):
        vanisher = pow(base, TRACE, P) - 1
        return field.scale(weight, vanisher * pow(base, e - e % stride, P))
    raw = [image(t * pow(I4, j, P) % P, 1, field.one)[0] for j in range(4)]
    first = [image(t * pow(W64, 4 * h, P) % P, 4, field.ap[e % 4]) for h in range(4)]
    second = [image(t * pow(W64, b, P) % P, 16, field.weights[e % 16]) for b in range(4)]
    return raw + sum(first, []) + sum(second, [])


def exact_profile(field, paths):
    bases, sites = geometry(paths)
    expanded = sites[::4]
    remaining = [y for j, y in enumerate(sites) if j % 4]
    # Check the residual diagonal factors and the pivots of the ordinary
    # Vandermonde interpolation on the actual sites using Newton products.
    for i, y in enumerate(remaining):
        factor = 1
        for z in expanded + remaining[:i]:
            factor = factor * (y - z) % P
        require(factor != 0, 'singular residual interpolation')
    s = len(remaining)
    d = field.d
    minimum = 16 * paths + 16 * (s - 1) + d
    target = 16 * paths + d * s

    def predicted(m):
        if m <= 16 * paths:
            return m
        blocks, tail = divmod(m - 16 * paths, 16)
        # Each full polynomial degree contributes an independent d-dimensional
        # Vandermonde column until the s distinct sites have been interpolated.
        return 16 * paths + min(s * d, blocks * d + min(tail, d))

    require(predicted(minimum) == target and predicted(minimum - 1) == target - 1, 'boundary')
    if paths <= 2:
        columns = [sum((monomial_view(field, t, e) for t in bases), []) for e in range(minimum + 1)]
        for m in sorted({1, 16 * paths - 1, 16 * paths, 16 * paths + 1, minimum - 1, minimum, minimum + 1}):
            require(rank(columns[:m]) == predicted(m), f'dense rank d={d} q={paths} m={m}')
        rng = random.Random(1000 * d + paths)
        coeffs = [rng.randrange(P) for _ in columns]
        direct = sum((direct_view(field, t, coeffs) for t in bases), [])
        linear = [sum(a * v for a, v in zip(coeffs, row)) % P for row in zip(*columns)]
        require(direct == linear, 'direct three-layer interpolation')
    return {'paths': paths, 'independent_base_coordinates': target, 'minimum_coefficients': minimum, 'predecessor_rank': predicted(minimum - 1)}


def certify_threshold(d):
    paths, blocks, tail = z3.Ints('paths blocks tail')
    solver = z3.Solver()
    solver.add(paths >= 1, blocks >= 0, tail >= 0, tail < 16)
    available = blocks * d + z3.If(tail < d, tail, d)
    total_coefficients = 16 * paths + 16 * blocks + tail
    solver.add(z3.Xor(available >= 3 * paths * d, total_coefficients >= 64 * paths - 16 + d))
    require(solver.check() == z3.unsat, 'symbolic threshold')
    return 'unsat'


def replay():
    results = {}
    for name, expected in REPLAYS.items():
        path = ROOT / name
        require(digest(path) == expected, f'replay source changed: {name}')
        proc = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, text=True, timeout=900)
        require(proc.returncode == 0, f'{name} failed: ' + (proc.stdout + proc.stderr)[-1600:])
        results[name] = {'source_sha256': expected, 'exit': proc.returncode}
    return results


def archive(profiles):
    marker = '// release-sr1-three-layer-mask-budget-v1'
    lines = [marker, '== SR-1 mask randomness across adjacent folds', '', 'A recovery verifier can open a base quartet and four siblings at each of the next two layers. When the first challenge has degree at least four, each first-fold value retains all four underlying base coordinates. The four first-fold siblings therefore account for 16 base values per path.', '']
    for d in (9, 10):
        row = next(r for r in profiles[str(d)] if r['paths'] == 64)
        lines.append(f"At extension degree {d}, the 64 disjoint paths expose {row['independent_base_coordinates']:,} independent base-field coordinates. A single polynomial mask needs {row['minimum_coefficients']:,} independent uniform coefficients to cover that image. Removing its last coefficient gives rank {row['predecessor_rank']:,}.")
        lines.append('')
    lines.append('These thresholds apply to arbitrary base-field traces, a nonzero trace vanisher on every opened coset, and challenges $a$ and $a^4+a$ in the two tested binomial fields. They describe three layers with disjoint outer groups. Overlapping paths, later openings, the quotient relation and the Fiat–Shamir transcript require separate analysis. The SR1-F14 soundness veto remains open.')
    addition = ('\n\n' + '\n'.join(lines) + '\n').encode('utf-8')
    original = DRAFT.read_bytes()
    if marker.encode() in original:
        require(addition in original, 'archive marker exists with different evidence')
        return 'matching section already present'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        candidate = Path(f.name)
    try:
        candidate.write_bytes(original + addition)
        with tempfile.TemporaryDirectory() as temp:
            preview = Path(temp) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(preview)], cwd=ROOT, check=True, timeout=240)
            require(preview.read_bytes().startswith(b'%PDF-'), 'invalid preview')
        shutil.copymode(DRAFT, candidate)
        require(DRAFT.read_bytes() == original, 'archival draft changed during preview')
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'appended after Typst preview'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(pow(W64, 32, P) == P - 1, 'domain subgroup order')
    pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    require(digest(pdf) == PDF_HASH, 'public v0.7 digest')
    profiles = {}
    z3_results = {}
    for d, c, q in [(9, 2, 166), (10, 11, 146)]:
        field = Field(d, c)
        profiles[str(d)] = [exact_profile(field, paths) for paths in (1, 2, 64, q)]
        z3_results[str(d)] = certify_threshold(d)
    replays = replay()
    result = {'status': 'PASS', 'degrees': profiles, 'symbolic_threshold_counterexample': z3_results, 'z3': z3.get_version_string(), 'public_v07_sha256': PDF_HASH, 'repository_replays': replays, 'scope': 'Linear observations of the masked base trace on three adjacent layers with disjoint 64-point groups and fixed challenges. The larger path counts are model evaluations, not serialized proof measurements.'}
    if args.archive:
        result['archive'] = archive(profiles)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
