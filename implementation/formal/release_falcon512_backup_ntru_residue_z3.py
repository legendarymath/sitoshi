"""Check the Falcon-512 backup equation and optionally record the verified scope."""
import argparse
import hashlib
import json
import shutil
import subprocess
import tempfile
from pathlib import Path

import oqs
import z3


N = 512
Q = 12289
LOW = 512
BOUND = 2 * N * 31 * 127 + Q
ROOT = Path(__file__).resolve().parents[2]
PUBLIC_SHA = '1b0739b52294bc610c8695f001d8cf6a7c6bc62ee52580f81f8518fd8c4611d3'
MARKER = '// release-editor: falcon512-bounded-ntru-residue-v1'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def prove_lift():
    # Each negacyclic product coefficient sums N signed products.
    # After subtracting the constant polynomial q, every residual is in this interval.
    residual, quotient = z3.Ints('residual quotient')
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(residual >= -BOUND, residual <= BOUND, residual != 0,
               residual == Q * quotient, residual % LOW == 0)
    result = solver.check()
    require(result == z3.unsat, f'residue lift returned {result}')
    return str(result)


def unpack(data, width, signed):
    require(len(data) * 8 == N * width, 'unexpected packed length')
    packed = int.from_bytes(data, 'big')
    radix = 1 << width
    out = []
    for i in range(N):
        value = (packed >> ((N - 1 - i) * width)) & (radix - 1)
        if signed and value >= radix // 2:
            value -= radix
        if signed:
            require(value != -(radix // 2), 'forbidden signed coefficient')
        else:
            require(value < Q, 'noncanonical public coefficient')
        out.append(value)
    return out


def exact_product(a, b):
    # Independent oracle: ordinary integer convolution followed by x^N = -1.
    linear = [0] * (2 * N)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            linear[i + j] += ai * bj
    return [linear[i] - linear[i + N] for i in range(N)]


def low_equation(f, g, big_f, big_g):
    # Check one coefficient at a time. Wrapped indices have the opposite sign.
    for k in range(N):
        residue = 0
        for i in range(N):
            j = (k - i) % N
            term = f[i] * big_g[j] - g[i] * big_f[j]
            residue = (residue + (term if i <= k else -term)) % LOW
        if residue != (Q % LOW if k == 0 else 0):
            return False
    return True


def controls():
    zero = [0] * N
    one = [1] + [0] * (N - 1)
    # Determinant zero agrees with q modulo q alone.
    require(not low_equation(one, zero, zero, zero), 'low residue missed zero determinant')
    # Determinant one agrees with q modulo 512 alone.
    require(low_equation(one, zero, zero, one) and 1 % Q != 0, 'moduli control failed')


def unit_roots():
    # An element whose 512th power is -1 has order 1024 here.
    for base in range(2, Q):
        w = pow(base, (Q - 1) // (2 * N), Q)
        if pow(w, N, Q) == Q - 1:
            return [pow(w, 2 * j + 1, Q) for j in range(N)]
    raise ArithmeticError('no primitive root of order 1024')


def evaluate(poly, point):
    total = 0
    for coefficient in reversed(poly):
        total = (total * point + coefficient) % Q
    return total


def stock_fixture(roots):
    with oqs.Signature('Falcon-padded-512') as signer:
        pk = bytes(signer.generate_keypair())
        sk = bytes(signer.export_secret_key())
    require(len(sk) == 1281 and sk[0] == 0x59, 'unexpected stock private encoding')
    require(len(pk) == 897 and pk[0] == 0x09, 'unexpected stock public encoding')
    f = unpack(sk[1:385], 6, True)
    g = unpack(sk[385:769], 6, True)
    big_f = unpack(sk[769:], 8, True)
    h = unpack(pk[1:], 14, False)
    require(all(evaluate(f, x) != 0 for x in roots), 'f is not invertible modulo q')
    require(all((a - b) % Q == 0 for a, b in zip(exact_product(f, h), g)), 'receiving-key mismatch')
    # In R_q the two modular identities imply fG - gF = 0.
    big_g = [(c + Q // 2) % Q - Q // 2 for c in exact_product(h, big_f)]
    require(all(abs(c) <= 127 for c in big_g), 'G exceeds the coefficient bound')
    require(low_equation(f, g, big_f, big_g), 'low residue mismatch')
    left, right = exact_product(f, big_g), exact_product(g, big_f)
    require([a - b for a, b in zip(left, right)] == [Q] + [0] * (N - 1), 'exact NTRU equation failed')
    return hashlib.sha256(pk).hexdigest()


def update_archive():
    target = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = target.read_bytes()
    section = '''// release-editor: falcon512-bounded-ntru-residue-v1
= Falcon backup checks after v1.0

Turn 1926 recovered all 24 stock Falcon-padded-512 receiving keys using the 897-byte output as the only polynomial buffer. That experiment checked the relationship between the receiving key and the two short secret polynomials. The third stored polynomial, `F`, enters a separate check.

Given the expected public polynomial `h`, the release verifier checks that `f` is invertible and `f*h = g` modulo 12,289. It reconstructs `G = h*F` modulo 12,289 and checks that every centered coefficient lies between −127 and 127. All products use the ring with `x^512 = -1`. These steps establish the NTRU equation modulo 12,289. A second pass checks each coefficient modulo 512. Each integer residual of `f*G - g*F - 12289` has absolute value at most 4,043,777. A nonzero common multiple of the two moduli has absolute value at least 6,291,968, so the two checks establish the exact equation.

Z3 excluded a nonzero residual in that interval. Four fresh stock keys passed both the residue check and an independent integer convolution. This result establishes algebraic consistency with the supplied receiving key. Authentication of the original backup bytes, signing memory on a target device, physical leakage and FN-DSA conformance remain open.

= FE-1 measurement status after v1.0

Turn 1924 landed the executable R6.5.3 profile gate. Turn 1929 timed the length-dependent x86 decoder component at all 2,901 lengths from 685 through 3,585 bytes. Turn 1930 confirmed that the gate still accepts sparse profiles whose bounding argument needs a condition on work between samples. Red-Team requires complete per-byte coverage for adoption. The full verifier and ARM64 evidence remain outstanding. FE-1 remains under review.
'''
    payload = section.encode('utf-8')
    if MARKER.encode() in before:
        require(payload in before.replace(b'\r\n', b'\n'), 'archive marker has divergent text')
        return 'already recorded'
    with tempfile.TemporaryDirectory(dir=target.parent) as directory:
        # Keep the candidate beside the original so relative Typst imports resolve identically.
        with tempfile.NamedTemporaryFile(dir=target.parent, suffix='.typ', delete=False) as handle:
            candidate = Path(handle.name)
        try:
            candidate.write_bytes(before + b'\n\n' + payload)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(directory) / 'preview.pdf')], cwd=ROOT, check=True, timeout=120)
            shutil.copymode(target, candidate)
            require(target.read_bytes() == before, 'draft changed during compilation')
            candidate.replace(target)
        finally:
            candidate.unlink(missing_ok=True)
    return 'recorded'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.0.pdf'
    digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
    require(digest == PUBLIC_SHA, 'public v1.0 checksum mismatch')
    proof = prove_lift()
    controls()
    roots = unit_roots()
    require(len(set(roots)) == N, 'incomplete root set')
    keys = [stock_fixture(roots) for _ in range(4)]
    require(len(set(keys)) == len(keys), 'stock fixtures repeated')
    archive = update_archive() if args.update_draft else 'verification only'
    print(json.dumps({'status': 'PASS', 'z3_version': z3.get_version_string(), 'nonzero_residual': proof, 'absolute_bound': BOUND, 'moduli_product': Q * LOW, 'stock_public_key_sha256': keys, 'arithmetic_controls': 2, 'public_v1_sha256': digest, 'draft': archive}, sort_keys=True))


if __name__ == '__main__':
    main()
