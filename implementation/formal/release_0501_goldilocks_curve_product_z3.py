"""Check a secp256k1 base-field multiplication over the Goldilocks proof field.

Run from the repository with Python 3 and z3-solver. --archive also replays
repository checks and compile-checks the archival Typst draft before updating it.
The counted circuit assumes independently constrained limbs and signed carries.
"""
import argparse
import hashlib
import json
import random
import subprocess
import sys
import tempfile
from pathlib import Path

import z3


ROOT = Path(__file__).resolve().parents[2]
CURVE = (1 << 256) - (1 << 32) - 977
FIELD = (1 << 64) - (1 << 32) + 1
RADIX = 1 << 29
WIDTH = 9
SLOTS = 2 * WIDTH - 1
CARRY_LIMIT = 10 * RADIX
POINTS = tuple(range(SLOTS))
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'


def require(condition, label):
    if not condition:
        raise ValueError(label)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def limbs(value):
    return tuple((value >> (29 * i)) % RADIX for i in range(WIDTH))


MODULUS_LIMBS = limbs(CURVE)


def canonical(words):
    return (len(words) == WIDTH and all(type(w) is int and 0 <= w < RADIX for w in words)
            and sum(w << (29 * i) for i, w in enumerate(words)) < CURVE)


def evaluate(coefficients, point):
    result = 0
    for coefficient in reversed(coefficients):
        result = (result * point + coefficient) % FIELD
    return result


def convolution(left, right):
    out = [0] * SLOTS
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            out[i + j] += x * y
    return out


def witness(x, y):
    quotient, remainder = divmod(x * y, CURVE)
    a, b, q, r = map(limbs, (x, y, quotient, remainder))
    ab = convolution(a, b)
    qp = convolution(q, MODULUS_LIMBS)
    carries = [0]
    for k in POINTS:
        total = ab[k] - qp[k] + carries[-1] - (r[k] if k < WIDTH else 0)
        carry, residue = divmod(total, RADIX)
        require(residue == 0, 'nonintegral witness carry')
        carries.append(carry)
    require(carries[-1] == 0, 'terminal witness carry')
    return a, b, q, r, tuple(carries)


def verify(a, b, q, r, carries):
    if not all(canonical(words) for words in (a, b, q, r)):
        return False
    if len(carries) != SLOTS + 1 or carries[0] != 0 or carries[-1] != 0:
        return False
    if any(type(c) is not int or abs(c) > CARRY_LIMIT for c in carries):
        return False
    correction = [RADIX * carries[k + 1] - carries[k] for k in POINTS]
    for t in POINTS:
        # t and P(t) are circuit constants. Only A(t) * B(t) multiplies witnesses.
        left = evaluate(a, t) * evaluate(b, t)
        right = evaluate(q, t) * evaluate(MODULUS_LIMBS, t) + evaluate(r, t) + evaluate(correction, t)
        if (left - right) % FIELD:
            return False
    return True


def prove_carry_bounds():
    ab, qp, digit, cin, cout = z3.Ints('ab qp digit cin cout')
    maximum = WIDTH * (RADIX - 1) ** 2
    domain = [0 <= ab, ab <= maximum, 0 <= qp, qp <= maximum,
              0 <= digit, digit < RADIX, -CARRY_LIMIT <= cin, cin <= CARRY_LIMIT]
    partial = ab - qp - digit + cin
    residual = partial - RADIX * cout
    results = {}

    def check(name, expected, *conditions):
        solver = z3.Solver()
        solver.set(timeout=5000)
        solver.add(*domain, *conditions)
        actual = solver.check()
        require(actual == expected, f'{name}: {actual}, expected {expected}')
        results[name] = str(actual)

    check('bounded_coefficient_reaches_field_modulus', z3.unsat,
          -CARRY_LIMIT <= cout, cout <= CARRY_LIMIT,
          z3.Or(residual >= FIELD, residual <= -FIELD))
    check('exact_next_carry_escapes_declared_range', z3.unsat,
          partial == RADIX * cout, z3.Or(cout < -CARRY_LIMIT, cout > CARRY_LIMIT))
    check('negative_carry_control', z3.sat, partial == RADIX * cout, cout == -1)
    return results


def check_evaluation_basis():
    # Construct Lagrange cardinal polynomials for the actual evaluation points.
    # Their evaluation matrix must be the identity over the proof field.
    for node in POINTS:
        coeffs = [1]
        denominator = 1
        for other in POINTS:
            if other == node:
                continue
            expanded = [0] * (len(coeffs) + 1)
            for i, coeff in enumerate(coeffs):
                expanded[i] -= other * coeff
                expanded[i + 1] += coeff
            coeffs = expanded
            denominator = denominator * (node - other) % FIELD
        inverse = pow(denominator, -1, FIELD)
        poly = [c * inverse % FIELD for c in coeffs]
        require(all(evaluate(poly, t) == int(t == node) for t in POINTS), 'evaluation basis')
    # A general degree-16 residual can vanish at the first sixteen points.
    poly = [1]
    for t in POINTS[:-1]:
        poly = [a - t * b for a, b in zip([0] + poly, poly + [0])]
    require(all(evaluate(poly, t) == 0 for t in POINTS[:-1]) and evaluate(poly, POINTS[-1]) != 0,
            'omitted evaluation control')


def exercise():
    rng = random.Random(5011060)
    edges = [0, 1, RADIX - 1, RADIX, FIELD - 1, FIELD, CURVE // 2, CURVE - 2, CURVE - 1]
    pairs = [(x, y) for x in edges for y in edges]
    pairs.extend((rng.randrange(CURVE), rng.randrange(CURVE)) for _ in range(128))
    largest_carry = 0
    for x, y in pairs:
        a, b, q, r, c = witness(x, y)
        require(verify(a, b, q, r, c), 'valid multiplication rejected')
        largest_carry = max(largest_carry, max(map(abs, c)))
        quotient, remainder = divmod(x * y, CURVE)
        require(not verify(a, b, q, limbs((remainder + 1) % CURVE), c), 'wrong remainder')
        require(not verify(a, b, limbs((quotient + 1) % CURVE), r, c), 'wrong quotient')
        for index in range(1, SLOTS):
            changed = list(c)
            changed[index] += 1
            require(not verify(a, b, q, r, changed), 'wrong carry')
    a, b, q, r, c = witness(3, 5)
    alias = limbs(15 + FIELD)
    require(canonical(alias) and evaluate(alias, RADIX) == evaluate(r, RADIX), 'whole-word alias control')
    require(not verify(a, b, q, alias, c), 'accepted whole-word alias')
    require(not verify(a, b, q, MODULUS_LIMBS, c), 'accepted noncanonical remainder')
    return {'products_checked': len(pairs), 'interior_carry_mutations': len(pairs) * (SLOTS - 1),
            'largest_observed_absolute_carry': largest_carry}


def replay():
    names = ['implementation/formal/release_pq_frame_overhead_z3.py',
             'implementation/formal/release_ots_key_reference_scope_z3.py',
             'implementation/crypto/bip86_signed_digit_limb_lookup.py']
    hashes = {}
    for name in names:
        path = ROOT / name
        run = subprocess.run([sys.executable, str(path)], cwd=ROOT, text=True,
                             stdout=subprocess.PIPE, check=True, timeout=180)
        hashes[name] = digest(path.read_bytes())
        if name == names[-1]:
            record = json.loads(run.stdout.strip())
            require(record['status'] == 'PASS' and record['checked_mode_window_digit_cases'] == 4896,
                    'Turn 1059 coverage drift')
            require(record['totals_including_digit_booleanity'] == {'ordinary': 868, 'shifted': 817, 'signed': 666},
                    'Turn 1059 product count drift')
    return hashes


SECTION = '''

== Checking a curve multiplication in the Goldilocks field

SIT-BIP-0501 remains under review. Turn 1059 checked 4,896 window and digit cases. Given four prevalidated scalar limbs, its point selectors used 868 products with ordinary digits, 817 with a shifted table and 666 with signed digits, including digit Booleanity. Those counts concern selection in the curve field. A prover using the Goldilocks field also needs a representation for curve coordinates and their arithmetic.

The release check represents a secp256k1 base-field multiplication with nine radix-$2^29$ limbs per operand. The prover supplies the quotient and canonical remainder of the integer product divided by the curve prime. The two limb polynomials have degree at most eight. Checking their product at 17 distinct Goldilocks points takes 17 witness-by-witness products, compared with 81 for direct nine-by-nine convolution. Quotient multiplication uses coefficients fixed by the curve prime.

The evaluation checks bind every coefficient of a polynomial of degree at most 16. Z3 bounds each signed coefficient residual strictly inside one Goldilocks modulus on either side of zero. Its vanishing in the proof field therefore gives an exact integer equation. Multiplying the coefficient equations by successive radix powers cancels all internal carries. Zero endpoint carries and a canonical remainder then give the desired modular product.

The 17-product count assumes range constraints on the four limb vectors and 16 interior carries. It excludes those constraints, linear rows, point addition, transcript costs and proof serialization. Multiplying the Turn 1059 selector total by 17 would give no reliable estimate of full-circuit cost. A complete spend-bound proof, serialized bytes and verifier time remain open.
'''


def archive():
    target = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = target.read_bytes()
    addition = SECTION.encode('utf-8')
    header = SECTION.strip().splitlines()[0].encode('utf-8')
    if header in before:
        require(addition in before, 'existing archival section requires review')
        candidate = before
    else:
        candidate = before + addition
    # Keep the check PDF private. A failed compile leaves the draft untouched.
    with tempfile.TemporaryDirectory(dir=target.parent) as work:
        with tempfile.NamedTemporaryFile(dir=target.parent, suffix='.typ', delete=False) as tmp:
            draft = Path(tmp.name)
        try:
            draft.write_bytes(candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(draft), str(Path(work) / 'check.pdf')],
                           cwd=ROOT, check=True, timeout=180)
            require(target.read_bytes() == before, 'archival source changed during compile')
            if candidate != before:
                draft.chmod(target.stat().st_mode)
                draft.replace(target)
        finally:
            draft.unlink(missing_ok=True)
    return digest(candidate)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    checks = prove_carry_bounds()
    check_evaluation_basis()
    report = exercise()
    report.update({'z3': checks, 'z3_version': z3.get_version_string(),
                   'direct_limb_products': WIDTH ** 2, 'evaluation_products': len(POINTS),
                   'interior_carries': SLOTS - 1, 'scope': 'variable products for one base-field multiplication with separately constrained canonical limbs and bounded carries'})
    if args.archive:
        pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
        require(digest(pdf.read_bytes()) == PUBLIC_HASH, 'public v0.7 checksum mismatch')
        report['public_v07_sha256'] = PUBLIC_HASH
        report['replayed_sources_sha256'] = replay()
        report['compile_checked_draft_sha256'] = archive()
    report['status'] = 'PASS'
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
