"""Check fixed-site privacy of three radix-four layers by coset interpolation."""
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
P = 2013265921
N = 32768
GROUP = 64
GEN = 31
GRID = 4096
MODULUS_INVERSE_N = pow(N, -1, P)
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
EXTERNAL = 'implementation/formal/release_slh128s_complete_fors_floor_z3.py'
ORIGINAL = 'implementation/redteam/sit_bip_0501_sr1_f15_mask_rate_fixed_point_audit.py'
ARCHIVE = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
MARK = '// release-sr1-three-layer-coset-interpolation-v1'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def evaluate(coefficients, x):
    value = 0
    for coefficient in reversed(coefficients):
        value = (value * x + coefficient) % P
    return value


def lagrange_basis(nodes):
    # Product in Y, little-endian. Its roots are the distinct coset labels X^64.
    product = [1]
    for y in nodes:
        out = [0] + product
        for i, value in enumerate(product):
            out[i] = (out[i] - y * value) % P
        product = out
    basis = []
    for y in nodes:
        quotient = [0] * len(nodes)
        carry = product[-1]
        for i in range(len(nodes) - 1, -1, -1):
            quotient[i] = carry
            carry = (product[i] + y * carry) % P
        check(carry == 0, 'nonzero synthetic-division remainder')
        scale = pow(evaluate(quotient, y), -1, P)
        row = [(value * scale) % P for value in quotient]
        check(all(evaluate(row, other) == int(y == other) for other in nodes), 'Lagrange basis failed')
        basis.append(row)
    return basis


def indicator_residue(h, y):
    # L_h(X) = sum((X/h)^k, k=0..N-1)/N is the Boolean indicator at trace row h.
    # Reduce it modulo X^64-y. The geometric factor is shared by all columns.
    h_inv = pow(h, -1, P)
    ratio = y * pow(h_inv, GROUP, P) % P
    factor = (pow(ratio, N // GROUP, P) - 1) * pow((ratio - 1) % P, -1, P) % P
    return [factor * MODULUS_INVERSE_N * pow(h_inv, r, P) % P for r in range(GROUP)]


def recover_mask(h, nodes, targets, basis):
    # R(X) = sum_r X^r A_r(X^64). Each A_r interpolates one residue column.
    samples = []
    for y, target in zip(nodes, targets):
        z_inv = pow((pow(y, N // GROUP, P) - 1) % P, -1, P)
        trace = indicator_residue(h, y)
        samples.append([(a - b) * z_inv % P for a, b in zip(target, trace)])
    columns = []
    for r in range(GROUP):
        coefficients = [sum(sample[r] * row[j] for sample, row in zip(samples, basis)) % P for j in range(len(nodes))]
        columns.append(coefficients)
    return columns


def certificate(queries, coefficients, degree_bound):
    groups, mask, bound = z3.Ints('groups mask bound')
    solver = z3.Solver()
    solver.add(groups == queries, mask >= GROUP * groups, bound % GRID == 0, bound >= N + 2 * mask)
    for extra, expected in [(mask < coefficients, z3.unsat), (bound < degree_bound, z3.unsat), (z3.And(mask == coefficients, bound == degree_bound), z3.sat)]:
        solver.push()
        solver.add(extra)
        check(solver.check() == expected, 'incorrect interpolation or rounded degree boundary')
        solver.pop()


def panel(blowup, queries):
    domain = blowup * N
    omega = pow(GEN, (P - 1) // domain, P)
    step = pow(omega, domain // GROUP, P)
    check(pow(omega, domain, P) == 1 and pow(omega, domain // 2, P) != 1, 'domain order')
    # 37 is coprime to the power-of-two coset count. The shift keeps Z_H nonzero.
    starts = [GEN * pow(omega, 37 * i, P) % P for i in range(queries)]
    nodes = [pow(x, GROUP, P) for x in starts]
    check(len(set(nodes)) == queries and all(pow(y, N // GROUP, P) != 1 for y in nodes), 'coset labels')
    basis = lagrange_basis(nodes)
    rng = random.Random(87931 + blowup)
    targets = [[rng.randrange(P) for _ in range(GROUP)] for _ in nodes]
    trace_rows = (1, pow(omega, blowup, P))
    check(trace_rows[1] != 1 and pow(trace_rows[1], N, P) == 1, 'indicator rows coincide')
    masks = [recover_mask(h, nodes, targets, basis) for h in trace_rows]
    check(masks[0] != masks[1], 'distinct traces recovered the same mask')
    transcript = hashlib.sha256()
    points = set()
    for j, (start, y) in enumerate(zip(starts, nodes)):
        z = (pow(y, N // GROUP, P) - 1) % P
        z_inv = pow(z, -1, P)
        residues = [[evaluate(column, y) for column in mask] for mask in masks]
        x = start
        for _ in range(GROUP):
            check(x not in points, 'overlapping evaluation points')
            points.add(x)
            target = evaluate(targets[j], x)
            target_q = target * (target - 1) * z_inv % P
            for h, residue in zip(trace_rows, residues):
                # Independent evaluation of L_h via its barycentric formula.
                trace = h * z * MODULUS_INVERSE_N * pow((x - h) % P, -1, P) % P
                masked = (trace + z * evaluate(residue, x)) % P
                quotient = masked * (masked - 1) * z_inv % P
                check((masked, quotient) == (target, target_q), 'trace or Boolean quotient differs')
            for value in (x, target, target_q):
                transcript.update(value.to_bytes(4, 'little'))
            x = x * step % P
        check(x == start, 'coset did not close')
    # Change an actual recovered coefficient and rerun the first point comparison.
    masks[0][0][0] = (masks[0][0][0] + 1) % P
    x, y = starts[0], nodes[0]
    z = (pow(x, N, P) - 1) % P
    changed_r = evaluate([evaluate(column, y) for column in masks[0]], x)
    changed_t = (z * MODULUS_INVERSE_N * pow(x - 1, -1, P) + z * changed_r) % P
    check((changed_t - evaluate(targets[0], x)) % P == z != 0, 'changed mask control')
    count = GROUP * queries
    bound = ((N + 2 * count + GRID - 1) // GRID) * GRID
    certificate(queries, count, bound)
    return {'blowup': blowup, 'queries': queries, 'distinct_points': len(points), 'interpolated_coefficients': count, 'rounded_quotient_dimension': bound, 'domain_points': domain, 'valid_boolean_traces': len(trace_rows), 'trace_and_quotient_sha256': transcript.hexdigest()}


def replay(relative):
    path = ROOT / relative
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
    run = subprocess.run([sys.executable, str(path)], cwd=ROOT, env=env, capture_output=True, text=True, timeout=600)
    check(run.returncode == 0, relative + '\n' + (run.stdout + run.stderr)[-3500:])
    if relative == ORIGINAL:
        check('q=171 M=7866' in run.stdout and 'q=121 M=5566' in run.stdout, 'F15 profile replay changed')
    return {'file': relative, 'source_sha256': digest(path), 'exit': run.returncode}


def archive(panels):
    original = ARCHIVE.read_bytes()
    section = [MARK, '== SR-1 privacy across three FRI layers', '', 'Turn 1259 corrected the quotient budget at dimension 36,864 to 2,048 trace-mask coefficients. Its fixed-point calculation uses the observed rank per query group as a necessary privacy condition. The release check below constructs masks for the trace and its pointwise Boolean quotient on the same fixed sites.', '']
    for row in panels:
        section.append('At blowup {blowup}, {queries} disjoint query groups cover {distinct_points} raw points. Interpolation with {interpolated_coefficients} coefficients reproduced every trace and quotient value for two distinct Boolean traces. Rounding the resulting quotient dimension to a multiple of 4,096 gives {rounded_quotient_dimension} on a domain of {domain_points} points.'.format(**row))
        section.append('')
    section.append('Each group contains the 64 inputs to three radix-four layers. The trace zerofier is a nonzero constant on each group. Interpolation can therefore assign every raw value independently. Uniform independent mask coefficients give the same fixed-site distribution for every trace, and deterministic folds of those values preserve that equality. The coefficient count is sufficient for the folded observations and exact for arbitrary assignments to all raw points. The changed rate needs a new soundness calculation. Later folds, Fiat–Shamir query selection, commitments, seed linkage and serialized recovery weight remain open.')
    addition = ('\n\n' + '\n'.join(section) + '\n').encode()
    if MARK.encode() in original:
        check(addition in original, 'existing archive entry differs')
        return 'already recorded'
    candidate = None
    try:
        with tempfile.NamedTemporaryFile(dir=ARCHIVE.parent, suffix='.typ', delete=False) as handle:
            candidate = Path(handle.name)
            handle.write(original + addition)
        shutil.copymode(ARCHIVE, candidate)
        with tempfile.TemporaryDirectory() as directory:
            preview = Path(directory) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(preview)], cwd=ROOT, check=True, timeout=300)
            check(preview.read_bytes().startswith(b'%PDF-'), 'missing Typst preview')
        check(ARCHIVE.read_bytes() == original, 'archival draft changed during preview')
        os.replace(candidate, ARCHIVE)
        return 'appended after preview'
    finally:
        if candidate is not None:
            candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    check(digest(public) == PUBLIC_SHA, 'v0.7 digest mismatch')
    replays = [replay(path) for path in (EXTERNAL, ORIGINAL)]
    panels = [panel(16, 121), panel(8, 171)]
    entry = archive(panels) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'panels': panels, 'replays': replays, 'archive': entry, 'source_sha256': digest(Path(__file__)), 'public_v07_sha256': PUBLIC_SHA, 'z3': z3.get_version_string(), 'scope': 'Fixed off-trace sites and fixed folds through three layers, with trace and pointwise Boolean quotient on the same cosets. Full-transcript privacy and soundness at the changed rates remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
