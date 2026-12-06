"""Check two DEEP reads of an independent extension-valued radix-four FRI mask.

Let B(Y) vanish on the fourth powers of the previously opened quartets.
For a coefficient fold with challenge a, the perturbation
    P(X) = B(X^4) (X-a) (u+vX)
vanishes on every opened quartet and its first fold is the zero polynomial.
Two distinct new sites outside those quartets and different from a determine
u,v uniquely. The test concerns fixed sites, fixed coins and an independent
mask with unrestricted extension coefficients up to the stated degree.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import sympy
import z3

ROOT = Path(__file__).resolve().parents[2]
P = 2013265921
E = 10
N = 524288
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
EXTERNAL = 'implementation/formal/release_slh128s_complete_fors_floor_z3.py'
ORIGINAL = 'specs/drafts/sit_bip_0501_r7_11_extension_weighted_ood_gate.py'
MARKER = '// release-sr1-deep-fri-mask-kernel-v1'


def require(condition, description):
    if not condition:
        raise ValueError(description)


def basis(i):
    return tuple(int(j == i) for j in range(E))


ZERO = (0,) * E
ONE = basis(0)
Z = basis(1)


def add(a, b):
    return tuple((x + y) % P for x, y in zip(a, b))


def scale(a, n):
    return tuple(x * n % P for x in a)


def sub(a, b):
    return add(a, scale(b, -1))


def mul(a, b):
    out = [0] * (2 * E - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i+j] += x * y
    for j in range(E, len(out)):
        out[j-E] += 31 * out[j]
    return tuple(v % P for v in out[:E])


def power(a, n):
    out = ONE
    while n:
        if n & 1:
            out = mul(out, a)
        a = mul(a, a)
        n >>= 1
    return out


def inverse(a):
    require(a != ZERO, 'singular interpolation denominator')
    result = power(a, P**E - 2)
    require(mul(a, result) == ONE, 'field inversion')
    return result


def evaluate(coeffs, x):
    value = ZERO
    for c in reversed(coeffs):
        value = add(mul(value, x), c)
    return value


def evaluate_base(coeffs, x):
    value = ZERO
    for c in reversed(coeffs):
        value = add(scale(value, x), c)
    return value


def polynomial_checks():
    # Zero integer normal forms certify polynomial identities in every field.
    a, s, t, u, v = z3.Ints('a s t u v')
    identities = {
        'coefficient_fold': -a*u + a*(u-a*v) + a*a*v,
        'two_read_determinant': (s-a)*t*(t-a) - (t-a)*s*(s-a) - (s-a)*(t-a)*(t-s),
    }
    for name, expression in identities.items():
        require(z3.simplify(expression, som=True).as_long() == 0, name)
    # After division by the monic B(X^4), a degree-one residual whose
    # fold vanishes is c(X-a). Its two normalized outputs must coincide.
    first, second, c = z3.Ints('first second c')
    solver = z3.Solver()
    solver.add(first == c, second == c, first == 0, second == 1)
    require(solver.check() == z3.unsat, 'one-lower degree negative control')
    return list(identities)


def vanisher(roots):
    coeffs = [1]
    for r in roots:
        nxt = [0] * (len(coeffs)+1)
        for j, c in enumerate(coeffs):
            nxt[j] -= r*c
            nxt[j+1] += c
        coeffs = [c % P for c in nxt]
    return coeffs


def folded(coeffs, a):
    return [evaluate(coeffs[j:j+4], a) for j in range(0, len(coeffs), 4)]


def panel(q, omega):
    row_step = pow(omega, N//32768, P)
    require(pow(row_step, 32768, P) == 1 and pow(row_step, 16384, P) != 1, 'trace row generator')
    sites = (Z, scale(Z, row_step))
    a = add(Z, scale(ONE, 3))
    reps = [pow(omega, 53*i + 7, P) for i in range(q)]
    roots = [pow(x, 4, P) for x in reps]
    require(len(set(roots)) == q, 'overlapping query quartets')
    coeffs = vanisher(roots)
    embedded = [scale(ONE, c) for c in coeffs]
    factors = [mul(evaluate(embedded, power(x, 4)), sub(x, a)) for x in sites]
    reciprocals = [inverse(f) for f in factors]
    inv_gap = inverse(sub(sites[1], sites[0]))
    iota = pow(omega, N//4, P)
    opened = {r*pow(iota, j, P) % P for r in reps for j in range(4)}
    require(len(opened) == 4*q, 'quartet cardinality')
    max_degree = 0
    for coordinate in range(2*E):
        targets = [ZERO, ZERO]
        targets[coordinate//E] = basis(coordinate % E)
        left, right = [mul(x, y) for x, y in zip(targets, reciprocals)]
        v = mul(sub(right, left), inv_gap)
        u = sub(left, mul(v, sites[0]))
        residual = [scale(mul(a, u), -1), sub(u, mul(a, v)), v]
        poly = [ZERO] * (4*q+3)
        for block, c in enumerate(coeffs):
            for j, b in enumerate(residual):
                poly[4*block+j] = scale(b, c)
        require(poly[-1] != ZERO, 'degree endpoint')
        max_degree = len(poly)-1
        require(all(x == ZERO for x in folded(poly, a)), 'first fold changed')
        require([evaluate(poly, s) for s in sites] == targets, 'DEEP coordinate cross-talk')
        if coordinate == 0:
            require(all(evaluate_base(poly, x) == ZERO for x in opened), 'direct opening changed')
    return {'quartets': q, 'fixed_base_sites': len(opened), 'ood_base_coordinates_tested': 2*E, 'sharp_degree': max_degree, 'coefficients_including_constant': max_degree+1}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replays():
    results = {}
    for rel in (EXTERNAL, ORIGINAL):
        path = ROOT / rel
        digest = sha(path)
        if rel == EXTERNAL:
            require(digest == 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186', 'external replay source changed')
        run = subprocess.run([sys.executable, str(path)], cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if run.returncode:
            raise RuntimeError(rel + '\n' + run.stdout[-4000:])
        if rel == ORIGINAL:
            for key in ('k0_min_is_968', 'k1_min_is_988', 'k2_min_is_1008'):
                require(('"' + key + '": "unsat"') in run.stdout, 'R7.11 replay missing ' + key)
        results[rel] = {'source_sha256': digest, 'exit_code': run.returncode}
    return results


def record(rows):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    section = ('\n\n' + MARKER + '\n== Two DEEP openings of the independent FRI mask\n\n'
        'R7.11 charges 988 base-field dimensions per trace column for one degree-10 DEEP point at two offsets. '
        'For the separate FRI mask, the following calculation fixes the query sites and the coefficient-fold challenge. '
        'It assumes the mask has independent extension-field coefficients through the specified degree.\n\n'
        'Let `B(Y)` be the monic polynomial with roots at the fourth powers of the opened quartets. '
        'Adding `B(X^4)(X-a)(u+v X)` preserves all four values in each opened quartet. Its first fold at `a` is identically zero, so every later fold at fixed challenges is preserved. '
        'At two distinct new sites outside the quartets and different from `a`, interpolation assigns both extension values freely. '
        'One degree lower, division by `B(X^4)` leaves at most a linear residual. Vanishing of its fold forces that residual to be a scalar multiple of `X-a`, giving only one free extension value.\n\n'
        f'The fixed-site checks required degree {rows[1]["sharp_degree"]} for {rows[1]["quartets"]} quartets and degree {rows[2]["sharp_degree"]} for {rows[2]["quartets"]}. '
        'Each panel varied all 20 base-field coordinates separately. These are degrees of perturbations that preserve the whole first fold. '
        'A privacy result for the recovery protocol still requires the joint trace, quotient and mask equations and the commitment-derived transcript.\n').encode('utf-8')
    if MARKER.encode() in original:
        require(original.count(MARKER.encode()) == 1 and section.strip() in original, 'archive marker differs from verified section')
        return 'already recorded'
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as f:
        preview = Path(f.name)
        f.write(original + section)
    try:
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(preview), str(pdf)], cwd=ROOT, check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Typst preview')
        require(draft.read_bytes() == original, 'draft changed during preview')
        os.chmod(preview, draft.stat().st_mode)
        os.replace(preview, draft)
    finally:
        preview.unlink(missing_ok=True)
    return 'recorded after preview'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    release = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    require(sha(release) == PUBLIC_HASH, 'public v0.7 hash')
    field_x = sympy.symbols('field_x')
    require(sympy.Poly(field_x**E - 31, field_x, modulus=P).is_irreducible, 'test field modulus')
    omega = pow(31, (P-1)//N, P)
    require(pow(omega, N, P) == 1 and pow(omega, N//2, P) != 1, 'FRI domain order')
    identities = polynomial_checks()
    rows = [panel(q, omega) for q in (0, 121, 242)]
    require([r['sharp_degree'] for r in rows] == [2, 486, 970], 'degree regression')
    sources = replays()
    archive = record(rows) if args.record else 'verification only'
    print(json.dumps({'status': 'PASS', 'panels': rows, 'z3_polynomial_identities': identities, 'lower_degree_control': 'unsat', 'replays': sources, 'public_v07_sha256': PUBLIC_HASH, 'archive': archive, 'scope': 'Independent extension mask, full first fold fixed, two eligible DEEP sites and fixed coins.'}, sort_keys=True))


if __name__ == '__main__':
    main()
