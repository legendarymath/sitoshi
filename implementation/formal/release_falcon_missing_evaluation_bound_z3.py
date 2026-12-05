"""Certify a correction-count bound for Falcon-512 first disclosure.

Write f for the decoded signature polynomial s2, S for its squared Euclidean
norm, and k for its number of zeros among the roots of X^512+1 modulo q.
Multiplication by f in the integral negacyclic ring has determinant D. Over
F_q, evaluation at the distinct roots diagonalizes that map, giving nullity k.
Gaussian elimination modulo q can be lifted to integer row operations with
determinant coprime to q, leaving k rows divisible by q. Thus q^k divides D.
For nonzero f, D is nonzero because X^512+1 is cyclotomic and irreducible over
Q. Each multiplication-matrix column is a signed rotation of f. Hadamard then
gives q^k <= |D| <= S^256. The zero polynomial has all 512 slots missing.

The Z3 check covers injectivity of the paired evaluation butterfly. The
integer determinant, its divisibility, and the Hadamard inequality are checked
independently on each fixture. This is a necessary arithmetic bound. It does
not price CPU time or establish the existence of a payment attaining the cap.
"""
import base64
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
N = 512
Q = 12289
NORM_LIMIT = 34034726
RECEIPT_SHA = '7e4a98e390aedf7e230feafa62ac7e173997106f7cfc31be357a308ac436b26b'
PDF_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
BASELINES = {
    'implementation/formal/release_pq_frame_overhead_z3.py': '659a3d8f684d486920280bc16adb2e7f510f1d032ba6af140955db4fbd1e9609',
    'implementation/formal/release_ots_key_reference_scope_z3.py': '4a9ba71a4a8146e6f44bab18ebb4574f56d7a5ecc647607b735f1072164bb247',
}


def require(ok, explanation):
    if not ok:
        raise ValueError(explanation)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load_receipt():
    for path in sorted((ROOT / 'benchmarks').glob('falcon*.json')):
        data = path.read_bytes()
        if sha(data) == RECEIPT_SHA:
            return json.loads(data)
    raise FileNotFoundError('The exact Turn 1065 fixture receipt is required')


def signature_bytes(value):
    if isinstance(value, dict):
        for child in value.values():
            yield from signature_bytes(child)
    elif isinstance(value, list):
        if len(value) == 666 and all(type(x) is int and 0 <= x < 256 for x in value):
            yield bytes(value)
        else:
            for child in value:
                yield from signature_bytes(child)
    elif isinstance(value, str):
        value = value.strip().removeprefix('0x')
        if len(value) == 1332:
            try:
                yield bytes.fromhex(value)
            except ValueError:
                pass
        elif len(value) == 888:
            try:
                yield base64.b64decode(value, validate=True)
            except ValueError:
                pass


def decode_s2(signature):
    require(len(signature) == 666 and signature[0] == 0x39, 'Falcon-padded-512 envelope')
    bits = ''.join(format(octet, '08b') for octet in signature[41:])
    at = 0
    coefficients = []
    for _ in range(N):
        require(at + 8 <= len(bits), 'truncated coefficient')
        negative = bits[at] == '1'
        low = int(bits[at + 1:at + 8], 2)
        at += 8
        stop = bits.find('1', at)
        require(stop >= at and stop - at <= 15, 'invalid unary magnitude')
        magnitude = low + 128 * (stop - at)
        require(magnitude or not negative, 'negative zero')
        coefficients.append(-magnitude if negative else magnitude)
        at = stop + 1
    require('1' not in bits[at:], 'nonzero padding')
    return coefficients


def ring_square(values):
    size = len(values)
    product = [0] * (2 * size - 1)
    for i, value in enumerate(values):
        product[2 * i] += value * value
        for j in range(i):
            product[i + j] += 2 * value * values[j]
    for i in range(size, len(product)):
        product[i - size] -= product[i]
    return product[:size]


def determinant(values):
    # Pair the factors at X and -X. With Y=X^2 the next polynomial is
    # even(Y)^2 - Y*odd(Y)^2 modulo Y^(n/2)+1. All operations are integral.
    while len(values) > 1:
        even = ring_square(values[::2])
        odd = ring_square(values[1::2])
        shifted = [-odd[-1], *odd[:-1]]
        values = [a - b for a, b in zip(even, shifted)]
    return values[0]


def evaluation_points():
    for base in range(2, Q):
        root = pow(base, (Q - 1) // (2 * N), Q)
        if pow(root, N, Q) == Q - 1:
            points = [pow(root, 2 * i + 1, Q) for i in range(N)]
            require(len(set(points)) == N, 'incomplete evaluation basis')
            return points
    raise ValueError('missing primitive root')


def evaluate(coefficients, point):
    result = 0
    for value in reversed(coefficients):
        result = (result * point + value) % Q
    return result


def norm_cap(squared_norm):
    if squared_norm == 0:
        return N
    ceiling = squared_norm ** (N // 2)
    low, high = 0, N + 1
    while high - low > 1:
        middle = (low + high) // 2
        if Q ** middle <= ceiling:
            low = middle
        else:
            high = middle
    return low


def inspect_fixture(signature, points):
    values = decode_s2(signature)
    squared = sum(x * x for x in values)
    require(squared <= NORM_LIMIT, 's2 alone exceeds the Falcon signature norm bound')
    evaluations = [evaluate(values, p) for p in points]
    missing = evaluations.count(0)
    det = abs(determinant(values))
    # The modular product checks the determinant calculation even when the
    # determinant is a unit at q. The integral norm here is nonnegative since
    # the complex roots occur in conjugate pairs.
    residue = 1
    for value in evaluations:
        residue = residue * value % Q
    require(det % Q == residue, 'determinant disagrees with the field product')
    cap = norm_cap(squared)
    if squared:
        require(0 < det <= squared ** (N // 2), 'Hadamard certificate failed')
        unit = det
        valuation = 0
        while unit % Q == 0:
            unit //= Q
            valuation += 1
        require(missing <= valuation <= cap, 'root multiplicity certificate failed')
    else:
        require(det == 0 and missing == cap == N, 'zero-polynomial branch')
        valuation = None
    return {'signature_sha256': sha(signature), 's2_squared_norm': squared,
            'missing': missing, 'determinant_q_valuation': valuation, 'norm_only_cap': cap}


def butterfly_check():
    # Differences of two canonical field elements, with the odd coordinate
    # already multiplied by a nonzero twiddle. A single output is insufficient.
    a, b, j, k = z3.Ints('a b j k')
    solver = z3.Solver()
    solver.set(timeout=5000)
    solver.add(-Q < a, a < Q, -Q < b, b < Q, z3.Or(a != 0, b != 0), a + b == j * Q)
    single = solver.check()
    solver.add(a - b == k * Q)
    both = solver.check()
    require(single == z3.sat and both == z3.unsat, 'paired evaluation injectivity')
    return {'single_output_collision': str(single), 'paired_output_collision': str(both)}


def replay_baselines():
    results = {}
    with tempfile.TemporaryDirectory() as directory:
        mirror = Path(directory)
        for name in ('implementation', 'benchmarks', 'specs'):
            shutil.copytree(ROOT / name, mirror / name, ignore=shutil.ignore_patterns('__pycache__', 'target', '.venv'))
        for name, expected in BASELINES.items():
            require(sha((mirror / name).read_bytes()) == expected, 'baseline source changed: ' + name)
            result = subprocess.run([sys.executable, '-B', name], cwd=mirror, capture_output=True, timeout=45)
            if result.returncode:
                raise RuntimeError(name + '\n' + (result.stdout + result.stderr).decode(errors='replace')[-3000:])
            results[name] = expected
    return results


def update_archive(rows, universal_cap):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    title = '== Missing evaluations in Falcon first disclosure'
    tight = sum(r['determinant_q_valuation'] == r['missing'] for r in rows)
    text = (title + '\n\nTurn 1065 measured 48 signed payments. Direct polynomial evaluation reproduces the two payments with missing key evaluations. '
            + f'The power of 12,289 dividing the integer determinant gives the exact missing count on {tight} of the 48 fixtures. '
            + f'For a nonzero signature polynomial, the Falcon squared norm limit gives an upper bound of {universal_cap} missing evaluations out of 512. '
            + 'The zero polynomial has 512 missing evaluations. Attainability under the complete signature check and worst-case block time remain open.\n\n'
            + 'Turn 1069 separately measured a median of 23.682 microseconds per payment when the verifier committed to key evaluations, against 27.997 for coefficient recovery and 38.205 for stock verification. Its median recovery operand was 615 bytes. The evaluation commitment changes what the output binds. R6.24 retains FD-1 for first disclosure under leaf version 0xc2.\n')
    addition = text.encode()
    if title.encode() in original:
        require(original.count(title.encode()) == 1 and addition in original, 'existing archive section differs')
        candidate = original
    else:
        candidate = original.rstrip(b'\r\n') + b'\n\n' + addition
    with tempfile.TemporaryDirectory() as out, tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as handle:
        staged = Path(handle.name)
        try:
            handle.write(candidate)
            handle.close()
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(out) / 'draft.pdf')], cwd=ROOT, check=True, timeout=50)
            require(draft.read_bytes() == original, 'archival draft changed during verification')
            if candidate != original:
                shutil.copymode(draft, staged)
                os.replace(staged, draft)
        finally:
            staged.unlink(missing_ok=True)
    return sha(candidate)


def main():
    require(sha((ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf').read_bytes()) == PDF_SHA, 'public v0.7 digest mismatch')
    receipt = load_receipt()
    signatures = sorted({s for s in signature_bytes(receipt) if len(s) == 666 and s[0] == 0x39})
    require(len(signatures) == 48, 'expected 48 distinct padded signatures in the pinned receipt')
    points = evaluation_points()
    require(determinant([3, 4]) == 25 and determinant([1, 1, 0, 0]) == 2, 'small exact determinant controls')
    require(determinant([0] * N) == 0 and norm_cap(0) == N, 'zero-polynomial control')
    rows = [inspect_fixture(s, points) for s in signatures]
    require(sum(r['missing'] > 0 for r in rows) == 2, 'Turn 1065 missing-evaluation count differs')
    cap = norm_cap(NORM_LIMIT)
    require(Q ** cap <= NORM_LIMIT ** (N // 2) < Q ** (cap + 1), 'universal cap rounding')
    report = {'status': 'PASS', 'receipt_sha256': RECEIPT_SHA, 'public_v07_sha256': PDF_SHA,
              'nonzero_norm_only_cap': cap, 'zero_polynomial_slots': N, 'fixtures': rows,
              'z3_version': z3.get_version_string(), 'z3': butterfly_check(), 'baseline_sources_replayed': replay_baselines()}
    report['compile_checked_archive_sha256'] = update_archive(rows, cap)
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
