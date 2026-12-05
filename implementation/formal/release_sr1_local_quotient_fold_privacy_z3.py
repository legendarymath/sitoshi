"""Check privacy of local SR-1 Booleanity quotient folds on fixed query paths.

Let H have n points, Z = X^n - 1, and A = T + ZR. The mask R has h
independent uniform field coefficients. For any two legal traces T and U
and any fixed set E of at most h distinct off-H points, interpolate D of
degree < |E| with D(x) = (T(x) - U(x)) / Z(x) on E. Translation R -> R+D
is a bijection of the entire mask space. It preserves A on E and therefore
also Q = A(A-1)/Z on E. Every deterministic local fold of these values
has the same joint distribution, including observations from earlier levels.

The set E must cover every leaf used by every observable in the claim.
Commitment digests, adaptive queries and terminal coefficients are outside it.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
EXTERNAL = 'implementation/formal/release_slh128s_complete_fors_floor_z3.py'
TRACE = 'implementation/crypto/sr1_shifted_trace_oracle_privacy.py'
TRACE_DIGEST = '357a627976a4a6a51bb59af5429aed1c199c7efb3968903159ff3c94563f4cdd'
PUBLIC_DIGEST = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
P, N, H, M = 257, 8, 32, 128  # prime, trace rows, mask coefficients, coset size


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inv(x):
    require(x % P != 0, 'singular interpolation point')
    return pow(x % P, P - 2, P)


def evaluate(poly, x):
    value = 0
    for coefficient in reversed(poly):
        value = (value * x + coefficient) % P
    return value


def product(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            out[i + j] = (out[i + j] + v * w) % P
    return out


def interpolate(xs, ys):
    require(len(xs) == len(ys) and len(set(xs)) == len(xs), 'invalid interpolation data')
    poly = [0] * len(xs)
    basis = [1]
    for x, y in zip(xs, ys):
        scale = (y - evaluate(poly, x)) * inv(evaluate(basis, x)) % P
        for j, coefficient in enumerate(basis):
            poly[j] = (poly[j] + scale * coefficient) % P
        basis = product(basis, [-x, 1])
    require([evaluate(poly, x) for x in xs] == list(ys), 'interpolation mismatch')
    return poly


def masked(trace, mask):
    out = list(trace) + [0] * (N + H - len(trace))
    for j, r in enumerate(mask):
        out[j] = (out[j] - r) % P
        out[j + N] = (out[j + N] + r) % P
    return out


def quotient(a):
    b = a[:]
    b[0] = (b[0] - 1) % P
    rem = product(a, b)
    q = [0] * (len(rem) - N)
    for i in range(len(rem) - 1, N - 1, -1):
        q[i - N] = rem[i]
        rem[i - N] = (rem[i - N] + rem[i]) % P
        rem[i] = 0
    require(not any(rem), 'Booleanity quotient has a remainder')
    return q


def folded_coefficients(poly, beta):
    return [evaluate(poly[i:i + 4], beta) for i in range(0, len(poly), 4)]


def observe(a, domain, roots, betas):
    q = quotient(a)
    a_values = [evaluate(a, x) for x in domain]
    values = [evaluate(q, x) for x in domain]
    for x, y, v in zip(domain, a_values, values):
        require(v * (pow(x, N, P) - 1) % P == y * (y - 1) % P, 'quotient evaluation mismatch')
    visible = []
    points = domain[:]
    poly = q
    for level, beta in enumerate(betas):
        stride = len(points) // 4
        outputs = []
        for j in range(stride):
            ids = [j + k * stride for k in range(4)]
            local = interpolate([points[i] for i in ids], [values[i] for i in ids])
            outputs.append(evaluate(local, beta))
        # For each requested level-two root retain its entire dependency tree.
        # A group has 16 original leaves or four level-one descendants.
        width = M // 16
        indices = sorted({r + k * width for r in roots for k in range(len(points) // width)})
        if level == 0:
            visible.extend(a_values[i] for i in indices)
        visible.extend(values[i] for i in indices)
        points = [pow(x, 4, P) for x in points[:stride]]
        require(len(set(points)) == stride, 'invalid folded domain')
        poly = folded_coefficients(poly, beta)
        require(outputs == [evaluate(poly, x) for x in points], 'coset fold disagrees with coefficient fold')
        values = outputs
    visible.extend(values[i] for i in roots)
    return visible


def fixture():
    generator = 3
    require(pow(generator, 128, P) == P - 1, 'wrong primitive root')
    trace_points = [pow(generator, 256 // N * i, P) for i in range(N)]
    domain = [pow(generator, 1 + 256 // M * i, P) for i in range(M)]
    require(len(set(domain)) == M and set(domain).isdisjoint(trace_points), 'bad domain')
    roots = (1, 3)
    leaves = [domain[r + k * (M // 16)] for r in roots for k in range(16)]
    require(len(set(leaves)) == H, 'fixture should use the full mask dimension')
    traces = [interpolate(trace_points, [(word >> i) & 1 for i in range(N)]) for word in (0, 0x35, 0xa6, 0xff)]
    betas = (11, 19)
    cases = 0
    for index, trace in enumerate(traces):
        other = traces[(index + 1) % len(traces)]
        delta = interpolate(leaves, [(evaluate(trace, x) - evaluate(other, x)) * inv(pow(x, N, P) - 1) % P for x in leaves])
        for trial in range(3):
            mask = [int.from_bytes(hashlib.sha256(bytes([index, trial, j])).digest(), 'big') % P for j in range(H)]
            moved = [(r + d) % P for r, d in zip(mask, delta)]
            require([(v - d) % P for v, d in zip(moved, delta)] == mask, 'translation did not invert')
            left, right = masked(trace, mask), masked(other, moved)
            require(left != right, 'fixture did not change the underlying trace')
            require(observe(left, domain, roots, betas) == observe(right, domain, roots, betas), 'local observations changed')
            cases += 1
    return {'prime': P, 'trace_rows': N, 'mask_coefficients': H, 'distinct_leaves': len(set(leaves)), 'coupled_cases': cases}


def budget():
    # The 68-path layout is an explicit profile. Shared ancestors only reduce
    # the number of distinct leaves. Deeper values are free here only when
    # their complete dependencies are already inside the union.
    paths, leaves = z3.Ints('paths leaves')
    rows = []
    for depth in (1, 2, 3):
        width = 4 ** depth
        s = z3.Solver()
        s.add(paths >= 0, paths <= 68, leaves >= 0, leaves <= paths * width, leaves > 2048)
        result = s.check()
        require(result == (z3.unsat if depth <= 2 else z3.sat), 'unexpected leaf budget result')
        rows.append({'fold_depth': depth, 'leaf_union_upper_bound': 68 * width, 'arithmetic_overflow_possible': result == z3.sat})
    return rows


def replay(rel):
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
    run = subprocess.run([sys.executable, str(ROOT / rel)], cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=300)
    require(run.returncode == 0, rel + ' failed\n' + run.stdout[-3000:])
    return run.stdout


def archive():
    marker = '// release-sr1-local-quotient-fold-privacy-v1'
    original = DRAFT.read_bytes()
    section = '''

// release-sr1-local-quotient-fold-privacy-v1
== SR-1 privacy through two local quotient folds

Turn 1203 established a first-layer privacy result for a fresh mask. Turn 1205 reproduced full mask rank on 16 fixed trace-oracle schedules. The quotient used for Booleanity is quadratic, so a trace-only rank calculation leaves a separate question.

For any two legal traces, interpolate their difference divided by the trace vanishing polynomial on the observed off-domain leaves. Adding this interpolant to the mask preserves each masked trace value on those leaves. It therefore preserves the quotient there and every public fold computed solely from those values. Addition by a fixed interpolant permutes the space of uniform masks. This gives equality of the joint observation distributions whenever the leaf union fits the mask dimension.

In a fixed profile of 68 paths, two nested radix-four folds use at most 1,088 distinct leaves, within the 2,048-coefficient mask. Three folds give an upper bound of 4,352 leaves. That upper bound alone gives no privacy verdict at depth three. Over the field of 257 elements, the executable fixture changes the secret Boolean trace in 12 coupled cases and checks both rounds against independent coefficient folds.

The argument assumes fixed public challenges and query positions, a fresh uniform mask, and off-domain leaves. Terminal coefficients, commitment digests, adaptive transcript choices and the link to a funded wallet remain open. SIT-BIP-0501 stays under review.
'''
    if marker.encode() in original:
        require(section.encode() in original, 'archive marker exists with different text')
        return 'already present'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as work:
        preview = Path(work) / 'preview.pdf'
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
            candidate = Path(tmp.name)
        try:
            candidate.write_bytes(original + section.encode())
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(preview)], cwd=ROOT, check=True, timeout=240)
            require(preview.read_bytes().startswith(b'%PDF-'), 'invalid preview')
            require(DRAFT.read_bytes() == original, 'draft changed during preview')
            os.chmod(candidate, DRAFT.stat().st_mode & 0o777)
            os.replace(candidate, DRAFT)
        finally:
            if candidate.exists():
                candidate.unlink()
    return 'appended after preview compile'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    require(digest(public.read_bytes()) == PUBLIC_DIGEST, 'public v0.7 hash mismatch')
    small, bounds = fixture(), budget()
    replay(EXTERNAL)
    trace_output = replay(TRACE)
    require(re.search(r'"rows_sha256"\s*:\s*"' + TRACE_DIGEST + '"', trace_output), 'Turn 1205 row digest changed')
    require(re.search(r'"schedules_with_full_mask_image"\s*:\s*16\b', trace_output), 'Turn 1205 schedule count changed')
    result = {'status': 'PASS', 'fixture': small, 'fixed_profile': bounds, 'z3_version': z3.get_version_string(), 'turn_1205_rows_sha256': TRACE_DIGEST, 'public_v07_sha256': PUBLIC_DIGEST, 'replayed_source_sha256': {rel: digest((ROOT / rel).read_bytes()) for rel in (EXTERNAL, TRACE)}, 'scope': 'Fixed local openings. Terminal coefficients, commitments, adaptive transcripts and funded-wallet binding remain open.'}
    if args.archive:
        result['archive'] = archive()
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
