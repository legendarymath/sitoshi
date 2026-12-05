"""Check the SR1-F5 mask at fixed first-oracle coordinates.

Let H have size n, Z(X) = X^n - 1, and let x_i be k distinct points outside H.
For any trace polynomial T and target vector y, a mask must satisfy
R(x_i) = (y_i - T(x_i)) / Z(x_i). Interpolation gives a unique solution
of degree < k. Thus k uniform field coefficients give exactly uniform joint
openings. For h >= k each target has p^(h-k) preimages. For h < k the image
has at most p^h elements. This necessity is for uniformity over the full
field vector in this mask family. The points are fixed independently of the
commitment. The lemma omits roots, later folds and Fiat-Shamir selection.

Run with no arguments for a read-only replay. --record also appends the
verified research addendum to the archival Typst source after a preview build.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import stat
import subprocess
import sys
import tempfile

import z3
from sympy import isprime

ROOT = Path(__file__).resolve().parents[2]
FRI = ROOT / 'implementation/crypto/sr1_fri_boolean_trace_openings.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
REPLAYS = {
    'release_slh128s_complete_fors_floor_z3.py': 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186',
    'release_fe1_reference_prefix_induction_z3.py': 'd04ea8f681fd715aca99c8e1dc15fe19e25fa5be7b926154b6bbdc32dbd8ba98',
}
N = 32768
K = 272


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def repository_field():
    sys.path.insert(0, str(FRI.parent))
    try:
        bindings = runpy.run_path(str(FRI), run_name='sr1_release_field_source')
    finally:
        sys.path.pop(0)
    candidates = {v for v in bindings.values() if type(v) is int and
                  2**240 < v < 2**256 and (v - 1) % (8*N) == 0 and isprime(v)}
    require(len(candidates) == 1, 'Could not identify a unique FRI field in the checked source')
    return candidates.pop()


def domain_root(p):
    order = 8*N
    for a in range(2, 1024):
        w = pow(a, (p - 1)//order, p)
        if pow(w, order//2, p) == p - 1 and pow(w, order, p) == 1:
            return w
    raise ValueError('No evaluation-domain generator found')


def coordinates(xs, p):
    require(all(0 <= x < p for x in xs), 'Noncanonical coordinate')
    require(len(set(xs)) == len(xs), 'Repeated coordinate')
    vanishing = [(pow(x, N, p) - 1) % p for x in xs]
    require(all(vanishing), 'Coordinate on the trace domain')
    return vanishing


def evaluate(xs, coeffs, x, p):
    value = 0
    for j in range(len(coeffs) - 1, -1, -1):
        value = (coeffs[j] + (x - xs[j])*value) % p
    return value


def interpolate(xs, ys, p):
    coeffs = []
    for j, (x, y) in enumerate(zip(xs, ys, strict=True)):
        pivot = 1
        for prev in xs[:j]:
            pivot = pivot*(x - prev) % p
        residual = y - evaluate(xs, coeffs, x, p)
        coeffs.append(residual*pow(pivot, -1, p) % p)
    return coeffs


def check_openings(p):
    w = domain_root(p)
    xs = [pow(w, 2*i + 1, p) for i in range(K)]
    zs = coordinates(xs, p)
    for bad, reason in (([xs[0], xs[0]], 'Repeated coordinate'), ([1], 'Coordinate on the trace domain')):
        try:
            coordinates(bad, p)
        except ValueError as exc:
            require(str(exc) == reason, 'Unexpected control result')
        else:
            raise ValueError('Invalid interpolation input accepted')

    # L_0 is the Lagrange indicator of 1 in H. Its complement is also Boolean on H.
    first = [z*pow(N*(x-1) % p, -1, p) % p for x, z in zip(xs, zs)]
    traces = (first, [(1-t) % p for t in first])
    require(traces[0] != traces[1], 'Coincident trace fixtures')
    targets = [int.from_bytes(hashlib.sha256(f'SR1-fixed-point/{i}'.encode()).digest(), 'big') % p for i in range(K)]
    for trace in traces:
        required = [(y-t)*pow(z, -1, p) % p for t, y, z in zip(trace, targets, zs)]
        mask = interpolate(xs, required, p)
        for x, t, z, y in zip(xs, trace, zs, targets):
            r = evaluate(xs, mask, x, p)
            require((t + z*r) % p == y, 'Masked opening mismatch')
            old_q = (t*t - t)*pow(z, -1, p) % p
            masked_q = (old_q + (2*t-1)*r + z*r*r) % p
            require(masked_q == (y*y-y)*pow(z, -1, p) % p, 'Same-point quotient mismatch')

    # This target vanishes at the first k-1 points. A degree < k-1 mask
    # attaining it would have k-1 roots and would also be zero at the last point.
    sharp = interpolate(xs, [0]*(K-1) + [1], p)
    require(all(c == 0 for c in sharp[:-1]) and sharp[-1] != 0, 'Sharpness fixture failed')
    require(evaluate(xs, sharp, xs[-1], p) == 1, 'Sharpness endpoint failed')
    return {'fixed_points': K, 'boolean_traces': len(traces), 'distinct_targets_per_trace': str(p) + '^' + str(K),
            'minimum_mask_coefficients_for_full_uniformity': K, 'same_point_quotients_checked': 2*K}


def algebra_checks():
    t, z, r, q = z3.Ints('t z r q')
    masked = t + z*r
    updated = q + (2*t-1)*r + z*r*r
    # An integer polynomial identity also holds after reduction modulo p.
    residue = z*updated - (masked*masked-masked) - (z*q - (t*t-t))
    solver = z3.Solver()
    solver.add(z3.simplify(residue, som=True) != 0)
    require(solver.check() == z3.unsat, 'Boolean quotient identity failed')
    # T has degree < n and R has degree < h. The quotient divides exactly
    # because T is Boolean on H. Check the doubled degree envelope for all
    # mask lengths up to the one used in the published masking fixture.
    h = z3.Int('h')
    solver = z3.Solver()
    solver.add(h >= 1, h <= 2048, z3.Or(N+h-1 >= 2*N, N+2*h-2 >= 2*N))
    require(solver.check() == z3.unsat, 'Mask exceeds declared degree envelope')
    return {'quotient_identity_counterexample': 'unsat', 'degree_overflow_for_h_1_to_2048': 'unsat',
            'at_h_2048': {'trace_degree_at_most': N+2048-1, 'quotient_degree_at_most': N+4096-2}}


def replay():
    results = {}
    for name, expected in REPLAYS.items():
        path = Path(__file__).resolve().parent / name
        require(digest(path) == expected, f'Archived source changed: {name}')
        result = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, text=True, timeout=180)
        if result.returncode:
            raise RuntimeError(f'{name}: {(result.stdout + result.stderr)[-2000:]}')
        results[name] = {'source_sha256': expected, 'exit': result.returncode}
    return results


ENTRY = '''// release-editor: sr1-fixed-opening-mask-v1
== Recovery proof privacy and Falcon verification costs

*Recovery proof (SIT-BIP-0501, under review).* Turn 1183 used a deterministic commitment to the HMAC trace. The rate-1/8 fixture revealed 272 first-layer field values and the audit checked the linear evaluation identity at 16 of them. Three field elements have enough encoding capacity to distinguish all 512-bit seeds. Capacity alone establishes neither injectivity of the seed-to-opening map nor a method for recovering a seed. The Red-Team privacy veto remains open.

On the matched Turn 1183 fixtures, masking changed the proof from 100,008 to 119,720 bytes. Median verification on that host rose from 18.6 to 21.1 ms. The release check establishes a narrower privacy property. At 272 fixed, distinct points outside the trace domain, interpolation gives one mask of degree below 272 for every prescribed vector of openings and every trace. Choosing its coefficients independently and uniformly therefore hides those trace values exactly. The Boolean quotient at the same points is determined by the masked values. Commitment roots, challenge selection and later folds still require a joint privacy argument. The 119,720 bytes describe the tested proof component. A complete private wallet recovery proof remains outstanding.

*Batch recovery.* At the R6 row floor for 1,024 owners, Turn 1185 found that the modeled evaluation domain requires a root of unity of order two to the power of 35. The Goldilocks base field supports orders through two to the power of 32. Turn 1185 tested an alternative field and sampled folds. The native aggregate proof size and verifier time remain open.

*Falcon verification (SIT-BIP-0304, under review).* Turn 1186 measured references to stored evaluation tables on one x86 core. The maximum paired ratios for flushed evaluations against pre-touched stock keys were 0.634660, 0.621040 and 0.619395 at 32, 256 and 1,024 keys respectively, rounded to six decimals. Turn 1187 reported a modeled worst block of 1.1991 times the honest baseline for evaluation slots. Its encoded-key implementations reached 1.3596 times with eager construction and 1.3297 times with construction on reference. The model allows about 0.1261 stock verifications of insertion work per disclosure under its frozen inputs. ARM64 measurements of insertion and reference costs remain open.

*Standard SLH-DSA signer.* Turn 1184 verified eight signatures and withheld the signature tail for all 80 bad paths. Each assisted approval used 144 host-supplied path bytes. The cache occupied 16,352 bytes per key and the signature remained 7,856 bytes. The experiment timed the top layer on a host. Physical-signer peak memory and leakage remain open.
'''


def record():
    before = DRAFT.read_bytes()
    newline = b'\r\n' if b'\r\n' in before else b'\n'
    addition = ENTRY.encode().replace(b'\n', newline)
    marker = addition.splitlines()[0]
    if marker in before:
        require(before.count(marker) == 1 and addition in before, 'Existing addendum differs; review archival text')
        return 'present'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as directory:
        # Keep the input beside the original to preserve relative asset paths.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
            staged = Path(f.name)
        try:
            staged.write_bytes(before + newline*2 + addition)
            preview = Path(directory) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(preview)], cwd=ROOT, check=True, timeout=180)
            require(preview.stat().st_size > 0, 'Empty archival preview')
            require(DRAFT.read_bytes() == before, 'Archival source changed during preview')
            staged.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(staged, DRAFT)
        finally:
            staged.unlink(missing_ok=True)
    return 'appended after preview compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    require(digest(PUBLIC) == PUBLIC_SHA, 'Public v0.7 digest mismatch')
    p = repository_field()
    result = {'field': str(p), 'field_source_sha256': digest(FRI), 'openings': check_openings(p),
              'z3': algebra_checks(), 'replays': replay(), 'public_v07_sha256': PUBLIC_SHA,
              'scope': 'Fixed-coordinate first-oracle values and same-coordinate Boolean quotient only.'}
    if args.record:
        result['archival_source'] = record()
    result['status'] = 'PASS'
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
