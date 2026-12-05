"""Verify the fixed-site algebra of the R7.9 extension-field FRI mask.

For fixed off-trace sites S let W be their monic vanishing polynomial and
Z = X^n - 1. For any two valid Boolean trace polynomials T0,T1, translate
R by (T0-T1)/Z modulo W. Then B=T+ZR and Q=B(B-1)/Z agree at S between
worlds. For the normalized composition F=M+aB+bQ, translate M by the
opposite change in aB+bQ. This preserves the entire polynomial F. The
translation is reversible, including when the second shift depends on R.
Consequently it preserves the distribution of independent uniform masks
in the stated coefficient spaces. The public fixture coins below test the
identities. They are not a production source of private randomness.

The lower bound uses a change at trace row X=1. Its Lagrange basis is
Z/(n(X-1)). Hence any cancelling shift A satisfies n(X-1)A+1 = cW if
its degree is below |S|. Evaluation at 1 gives cW(1)=1. Since W is monic,
A must have degree exactly |S|-1. This argument holds for every such S.

Scope: fixed query sites, fixed batching coefficients, numerical openings
and the composition polynomial. Commitments to B and M, authentication
paths, adaptive Fiat-Shamir queries and the private seed relation require
separate analysis. Normalization assumes an invertible mask multiplier.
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

from flint import nmod_poly
import z3

ROOT = Path(__file__).resolve().parents[2]
P = 2013265921
N = 32768
DOMAIN = 524288
D = 49152
QCOUNT = 121
EXT = 10
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
EXTERNAL = 'implementation/formal/release_slh128s_complete_fors_floor_z3.py'
ORIGINAL = 'specs/drafts/sit_bip_0501_r7_9_extension_mask_oracle.py'
BENCH = 'implementation/consensus/sr1_four_layer_query_union_rank.py'
ARCHIVE = ROOT / 'specs/drafts/SIT-BIP-0001.typ'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def poly(coeffs):
    return nmod_poly(coeffs, P)


X = poly([0, 1])
ONE = poly([1])
ZERO = poly([])
Z = X**N - ONE


def exact(num, den):
    quo, rem = divmod(num, den)
    require(rem == ZERO, 'nonzero polynomial division remainder')
    return quo


def inverse_mod(value, modulus):
    old, cur = modulus, value % modulus
    left, right = ZERO, ONE
    while cur != ZERO:
        q, rem = divmod(old, cur)
        old, cur = cur, rem
        left, right = right, left - q * right
    require(old.degree() == 0, 'query and trace domains intersect')
    ans = (left * pow(int(old[0]), -1, P)) % modulus
    require((value * ans) % modulus == ONE, 'inverse certificate failed')
    return ans


def query_sites(groups):
    omega = pow(31, (P - 1) // DOMAIN, P)
    require(pow(omega, DOMAIN, P) == 1 and pow(omega, DOMAIN // 2, P) != 1, 'domain generator')
    sites = set()
    w = ONE
    for group in sorted(set(groups)):
        x = 31 * pow(omega, group, P) % P
        w *= X**4 - poly([pow(x, 4, P)])
        for j in range(4):
            site = x * pow(omega, j * (DOMAIN // 4), P) % P
            require(pow(site, N, P) != 1, 'on-trace opening')
            sites.add(site)
    require(len(sites) == 4 * len(set(groups)) == w.degree(), 'coset overlap')
    require(all(int(w(s)) == 0 for s in sites), 'incorrect vanishing polynomial')
    return w


def degree_certificate(k, w_at_one, leading):
    # Coefficient comparison and evaluation at 1 of n(X-1)A+1 = cW.
    a, c = z3.Ints('a c')
    solver = z3.Solver()
    solver.add(a >= 0, a < P, c >= 0, c < P,
               (N * a) % P == c, (w_at_one * c) % P == 1)
    solver.push()
    solver.add(a == leading, c == pow(w_at_one, -1, P))
    require(solver.check() == z3.sat, 'interpolant leading term')
    solver.pop()
    solver.add(a == 0)
    require(solver.check() == z3.unsat, 'short trace mask allowed')
    degree = z3.Int('masked_trace_degree')
    bound = z3.Solver()
    bound.add(degree >= 0, degree <= N + k - 1,
              z3.Or(degree >= D, 2 * degree - N >= D))
    require(bound.check() == z3.unsat, 'composition exceeds extension mask space')


def panel(groups, seed):
    w = query_sites(groups)
    k = w.degree()
    rng = random.Random(seed)
    # Alternating bits on the trace subgroup. The second wallet flips row 1
    # (the subgroup point X=1, indexed by exponent zero) from zero to one.
    t0 = (ONE - X**(N // 2)) * pow(2, -1, P)
    t1 = t0 + exact(Z, (X - ONE) * N)
    require(int(t0(1)) == 0 and int(t1(1)) == 1, 'one-row change')
    for t in (t0, t1):
        require((t * (t - ONE)) % Z == ZERO, 'invalid Boolean trace')
    shift = ((t0 - t1) * inverse_mod(Z, w)) % w
    w1 = int(w(1))
    require(shift * (X - ONE) * N + ONE == w * pow(w1, -1, P), 'one-row identity')
    require(shift.degree() == k - 1, 'incorrect interpolation boundary')
    degree_certificate(k, w1, int(shift[k - 1]))
    r0 = poly([rng.randrange(P) for _ in range(k)])
    r1 = r0 + shift
    b0, b1 = t0 + Z * r0, t1 + Z * r1
    q0, q1 = [exact(b * (b - ONE), Z) for b in (b0, b1)]
    require((b0 - b1) % w == ZERO and (q0 - q1) % w == ZERO, 'opened values differ')
    require((b1 + Z - b0) % w != ZERO, 'changed trace mask passed')
    require(r1 - shift == r0, 'trace translation inverse')
    for coord in range(EXT):
        # B and Q are base-field polynomials. These are the coordinates of
        # two fixed public extension-field batching coefficients a and b.
        a, b = rng.randrange(1, P), rng.randrange(1, P)
        m0 = poly([rng.randrange(P) for _ in range(D)])
        m1 = m0 + (b0 - b1) * a + (q0 - q1) * b
        require(m1.degree() < D and (m1 - m0) % w == ZERO, 'mask opening or degree')
        f0 = m0 + b0 * a + q0 * b
        f1 = m1 + b1 * a + q1 * b
        require(f0 == f1, 'full composition differs')
        require(m1 + (b1 - b0) * a + (q1 - q0) * b == m0, 'extension translation inverse')
        if coord == EXT - 1:
            # A change divisible by W preserves all opened mask values.
            # The stronger comparison must still detect it off those sites.
            require((m1 + w - m0) % w == ZERO and f1 + w != f0, 'off-site control')
    return {'query_groups': len(groups), 'distinct_groups': len(set(groups)),
            'distinct_points': k, 'minimum_coefficients_for_one_row_change': k,
            'one_fewer': 'unsat', 'out_of_degree_space': 'unsat',
            'full_composition_coordinates_equal': EXT, 'coefficient_slots_per_coordinate': D}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replays():
    out = {}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for directory in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT / directory, work / directory,
                            ignore=shutil.ignore_patterns('__pycache__', 'target', '.git'))
        for name in (EXTERNAL, ORIGINAL, BENCH):
            source = digest(work / name)
            if name == EXTERNAL:
                require(source == 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186', 'external replay source changed')
            run = subprocess.run([sys.executable, '-B', name], cwd=work, text=True,
                                 capture_output=True, timeout=90)
            require(run.returncode == 0, name + '\n' + (run.stdout + run.stderr)[-2000:])
            record = {'source_sha256': source, 'exit': run.returncode}
            if name == ORIGINAL:
                require('PASS: E-valued M extra leak 0' in run.stdout and 'q=121 recertified' in run.stdout,
                        'R7.9 rank or profile replay mismatch')
            if name == BENCH:
                reports = [json.loads(line) for line in run.stdout.splitlines() if line.strip().startswith('{')]
                rows = next(r['rows'] for r in reports if r.get('status') == 'PASS' and 'rows' in r)
                require(rows == [[2601, 29696, [484, 1936, 5566, 8996], 804],
                                 [2602, 30976, [484, 1936, 5566, 9196], 1004]], 'Turn 1268 rows changed')
                record['four_layer_ranks'] = [row[2][-1] for row in rows]
            out[name] = record
    return out


def archive(panels):
    a, b = panels
    heading = '= SR-1 fixed-opening privacy at the R7.9 parameters'
    note = (heading + '\n\n'
            f'With 121 distinct query groups, the verifier opens {a["distinct_points"]} points. '
            f'With 121 repetitions of the same group it opens {b["distinct_points"]}. '
            'For any fixed set of these points, interpolation translates one trace mask into another while preserving '
            'every opened trace and Boolean quotient value. A change to a single Boolean row requires as many '
            'trace-mask coefficients as there are distinct points. The extension-field mask absorbs the remaining '
            'change in the composition polynomial. The RunPod check compared all ten polynomial coordinates at '
            'the 49,152-coefficient bound. Identical composition polynomials give identical folds and terminal '
            'coefficients at fixed challenges. Turn 1268’s directly folded trace replay yielded four-layer ranks '
            'of 8,996 and 9,196. That experiment uses a different oracle. Commitments to the individual masked '
            'oracles, adaptive query selection and private seed binding still require verification.\n')
    before = ARCHIVE.read_bytes()
    if heading.encode() in before:
        require(note.encode() in before, 'existing archival entry differs')
        return 'already recorded'
    with tempfile.TemporaryDirectory(dir=ARCHIVE.parent) as tmp:
        candidate = Path(tmp) / 'candidate.typ'
        candidate.write_bytes(before + b'\n\n' + note.encode())
        # Preserve the source directory for any relative Typst imports.
        with tempfile.NamedTemporaryFile(dir=ARCHIVE.parent, suffix='.typ', delete=False) as source:
            adjacent = Path(source.name)
        try:
            shutil.copy2(candidate, adjacent)
            shutil.copymode(ARCHIVE, adjacent)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(adjacent), str(Path(tmp) / 'preview.pdf')],
                           cwd=ROOT, check=True, timeout=60)
            require(ARCHIVE.read_bytes() == before, 'archival source changed during preview')
            os.replace(adjacent, ARCHIVE)
        finally:
            adjacent.unlink(missing_ok=True)
    return 'recorded after preview'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    require(digest(public) == PUBLIC_HASH, 'v0.7 PDF digest mismatch')
    groups = random.Random(1270).sample(range(DOMAIN // 4), QCOUNT)
    panels = [panel(groups, 79121), panel([groups[0]] * QCOUNT, 79001)]
    require([p['distinct_points'] for p in panels] == [484, 4], 'profile mismatch')
    reproduced = replays()
    entry = archive(panels) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'panels': panels, 'replays': reproduced,
                      'archive': entry, 'public_v07_sha256': PUBLIC_HASH,
                      'source_sha256': digest(Path(__file__)), 'z3': z3.get_version_string(),
                      'scope': 'Fixed-site numerical openings and full normalized composition polynomial.'}, sort_keys=True))


if __name__ == '__main__':
    main()
