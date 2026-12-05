"""Check the image of two radix-4 folds on one independent base-field mask block.

Run from any directory. Pass --archive to preview and update the archival Typst
source after the replay checks. All field elements use ascending power order.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

P = 2013265921
ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
SLH = 'implementation/formal/release_slh128s_complete_fors_floor_z3.py'
F14 = 'implementation/redteam/sit_bip_0501_sr1_f14_johnson_commit_term_audit.py'
MARK = '// release-sr1-two-fold-mask-image-v1'


def require(test, message):
    if not test:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


class Field:
    def __init__(self, degree, constant):
        self.d = degree
        self.c = constant
        self.zero = self.base(0)
        self.one = self.base(1)
        self.x = (0, 1) + (0,) * (degree - 2)

    def base(self, n):
        return (n % P,) + (0,) * (self.d - 1)

    def add(self, a, b):
        return tuple((v + w) % P for v, w in zip(a, b))

    def scale(self, a, n):
        return tuple(v * n % P for v in a)

    def mul(self, a, b):
        out = [0] * (2 * self.d - 1)
        for i, v in enumerate(a):
            for j, w in enumerate(b):
                out[i + j] += v * w
        for k in range(len(out) - 1, self.d - 1, -1):
            out[k - self.d] += self.c * out[k]
        return tuple(v % P for v in out[:self.d])

    def power(self, a, n):
        result = self.one
        while n:
            if n & 1:
                result = self.mul(result, a)
            a = self.mul(a, a)
            n //= 2
        return result

    def full_degree(self, a):
        maximal_subfield_degrees = {9: (3,), 10: (2, 5)}[self.d]
        return (self.power(a, P ** self.d) == a and
                all(self.power(a, P ** e) != a for e in maximal_subfield_degrees))


def interpolate(field, nodes, values, point):
    total = field.zero
    for i, (node, value) in enumerate(zip(nodes, values)):
        numerator = field.one
        denominator = 1
        for j, other in enumerate(nodes):
            if i != j:
                numerator = field.mul(numerator, field.add(point, field.base(-other)))
                denominator = denominator * (node - other) % P
        term = field.scale(field.mul(value, numerator), pow(denominator, P - 2, P))
        total = field.add(total, term)
    return total


def direct_columns(field, alpha, beta):
    for candidate in range(2, 256):
        root = pow(candidate, (P - 1) // 16, P)
        if pow(root, 8, P) == P - 1:
            break
    else:
        raise ValueError('order-16 root missing')
    domain = [pow(root, j, P) for j in range(16)]
    require(len(set(domain)) == 16, 'repeated interpolation point')
    columns = []
    for k in range(16):
        intermediate = []
        for j in range(4):
            orbit = domain[j::4]
            values = [field.base(pow(t, k, P)) for t in orbit]
            intermediate.append(interpolate(field, orbit, values, alpha))
        nodes = [pow(t, 4, P) for t in domain[:4]]
        columns.append(interpolate(field, nodes, intermediate, beta))
    return columns


def rank_mod_p(columns):
    rows = [list(row) for row in zip(*columns)]
    rank = 0
    for j in range(len(columns)):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inv = pow(rows[rank][j], P - 2, P)
        rows[rank] = [x * inv % P for x in rows[rank]]
        for i in range(rank + 1, len(rows)):
            factor = rows[i][j]
            rows[i] = [(x - factor * y) % P for x, y in zip(rows[i], rows[rank])]
        rank += 1
        if rank == len(rows):
            break
    return rank


def certify_columns(columns, degree, full):
    h = z3.IntVector('functional', degree)
    solver = z3.Solver()
    solver.set(timeout=5000)
    for v in h:
        solver.add(v >= 0, v < P)
    def dot(col):
        return sum(int(a) * v for a, v in zip(col, h) if a)
    if full:
        # Induct on the unit triangular minor. Every annihilator must vanish.
        for k, col in enumerate(columns[:degree]):
            solver.push()
            solver.add(dot(col) % P == 0, h[k] != 0)
            require(solver.check() == z3.unsat, f'nonzero annihilator coordinate {k}')
            solver.pop()
            solver.add(h[k] == 0)
        return 'unsat at each pivot'
    solver.add(h[-1] == 1)
    for col in columns:
        solver.add(dot(col) % P == 0)
    require(solver.check() == z3.sat, 'missing nonzero annihilator')
    return 'sat with last coordinate one'


def check_field(degree, constant):
    field = Field(degree, constant)
    alpha = field.x
    require(field.full_degree(alpha) and not field.full_degree(field.one), 'degree control')
    pairs = {'affine': field.add(alpha, field.one),
             'triangular': field.add(field.power(alpha, 4), alpha)}
    reports = {}
    for name, beta in pairs.items():
        require(beta != alpha and field.full_degree(beta), 'second challenge degree')
        columns = direct_columns(field, alpha, beta)
        formula = [field.mul(field.power(alpha, k % 4), field.power(beta, k // 4))
                   for k in range(16)]
        require(columns == formula, 'coefficient fold disagrees with interpolation')
        rank = rank_mod_p(columns)
        full = name == 'triangular'
        require(rank == (degree if full else 7), 'unexpected image rank')
        if full:
            # This minor works in the power basis of ANY degree-d alpha. Its
            # highest exponent is k < d, so no modulus reduction is involved.
            for k, col in enumerate(columns[:degree]):
                i, j = k % 4, k // 4
                raw = [0] * degree
                for t in range(j + 1):
                    raw[i + j + 3 * t] = math.comb(j, t)
                require(tuple(raw) == col and col[k] == 1 and not any(col[k+1:]),
                        'minor differs from binomial expansion')
        reports[name] = {'rank': rank, 'codimension': degree - rank,
                         'basis_interpolations': len(columns),
                         'annihilator': certify_columns(columns, degree, full)}
    # Holding a full-degree alpha fixed, the first d columns form a square
    # minor polynomial in the d base coordinates of beta. Column k has degree
    # at most floor(k/4). The triangular specialization proves nonvanishing.
    # Schwartz-Zippel bounds its zero count over the full coordinate cube.
    # Restricting the denominator to full-degree beta gives a conditional bound.
    minor_degree = sum(k // 4 for k in range(degree))
    excluded = P**3 if degree == 9 else P**5 + P**2 - P
    return {'modulus': f'x^{degree} - {constant}', 'pairs': reports,
            'minor_total_degree_upper': minor_degree,
            'conditional_rank_failure_upper_numerator': minor_degree * P**(degree-1),
            'conditional_rank_failure_upper_denominator': P**degree - excluded}


def replay(rel, expected_hash=None):
    path = ROOT / rel
    source = path.read_bytes()
    if expected_hash:
        require(sha(source) == expected_hash, f'source changed: {rel}')
    argv = [sys.executable, str(path)]
    if rel == SLH:
        for option in ('--selftest', '--self-test'):
            if option.encode() in source:
                argv.append(option)
                break
    run = subprocess.run(argv, cwd=ROOT, capture_output=True, timeout=160)
    output = run.stdout.decode('utf-8', errors='replace')
    require(run.returncode == 0, f'{rel}: {(run.stdout + run.stderr)[-1600:]!r}')
    if rel == F14:
        require('PASS: octic Johnson floor' in output and '2^-211.3' in output and
                'min proven degree 9' in output, 'F14 calibration missing')
    else:
        require('pass' in output.lower() or 'unsat' in output.lower(), 'SLH replay result missing')
    return {'source_sha256': sha(source), 'argv_suffix': argv[2:], 'exit': run.returncode}


def update_archive(results):
    a, b = (results[d]['pairs'] for d in (9, 10))
    section = (MARK + '\n== SR-1 mask coverage across two folds\n\n'
        'Turn 1246 supersedes the octic error allowance used in the earlier query budgets. '
        'Its Johnson-regime calculation at a domain of 262,144 points gives about 211.3 bits '
        'with unit constant, below the 224-bit target. The Red-Team veto remains open.\n\n'
        'A separate calculation tests how a uniform block of 16 independent BabyBear mask '
        'coefficients covers one extension-field output after two radix-4 folds. For column k, '
        'the multiplier is `alpha^(k mod 4) * beta^floor(k/4)`. Direct interpolation at all '
        '16 basis vectors reproduced these columns in both candidate fields. With alpha equal '
        'to the field generator, the distinct full-degree challenge `beta = alpha + 1` gave '
        f'image ranks {a["affine"]["rank"]} and {b["affine"]["rank"]} in degrees 9 and 10. '
        f'The full-degree control `beta = alpha^4 + alpha` gave ranks {a["triangular"]["rank"]} '
        f'and {b["triangular"]["rank"]}. A uniform mask covers exactly its linear image. '
        'Checking each challenge degree separately therefore leaves a joint rank condition.\n\n'
        'For fixed full-degree alpha, the first d columns have a determinant of total degree '
        f'at most {results[9]["minor_total_degree_upper"]} or {results[10]["minor_total_degree_upper"]} '
        'in the base coordinates of beta. The triangular control makes that determinant nonzero '
        'in the power basis of alpha. For beta sampled uniformly from the full-degree elements, '
        'a polynomial zero-count bound on local rank failure is `degree(det) * p^(d-1) / S`, '
        'where S counts the full-degree elements. This calculation covers one isolated output. '
        'The shared mask, authenticated openings and terminal values still require a joint '
        'privacy analysis for a complete recovery proof.\n')
    before = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in before else '\n'
    addition = section.replace('\n', newline).encode()
    if MARK.encode() in before:
        require(before.count(MARK.encode()) == 1 and addition in before, 'archival section drift')
        return 'already recorded'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
        preview = Path(tmp.name)
    try:
        preview.write_bytes(before + (newline * 2).encode() + addition)
        shutil.copymode(DRAFT, preview)
        with tempfile.TemporaryDirectory() as directory:
            pdf = Path(directory) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(preview), str(pdf)],
                           cwd=ROOT, check=True, timeout=90)
            require(pdf.is_file() and pdf.read_bytes().startswith(b'%PDF-'), 'preview missing')
        require(DRAFT.read_bytes() == before, 'draft changed during preview')
        os.replace(preview, DRAFT)
    finally:
        if preview.exists():
            preview.unlink()
    return 'appended after successful Typst preview'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(sha(PUBLIC.read_bytes()) == PUBLIC_SHA, 'public v0.7 SHA-256 mismatch')
    results = {d: check_field(d, c) for d, c in ((9, 2), (10, 11))}
    replays = {SLH: replay(SLH, 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186'),
               F14: replay(F14)}
    archive = update_archive(results) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'fields': results, 'repository_replays': replays,
                      'public_v07_sha256': PUBLIC_SHA, 'archive': archive,
                      'z3': z3.get_version_string(),
                      'scope': 'One independent 16-coefficient mask block and one folded output.'},
                     sort_keys=True))


if __name__ == '__main__':
    main()
