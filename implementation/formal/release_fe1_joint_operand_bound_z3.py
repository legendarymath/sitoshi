"""Verify the FE-1 operand envelope under Falcon-512's joint norm constraint.

For nonzero s2, multiplication by s2 in Z[x]/(x^512+1) has nonzero
integer determinant D because x^512+1 is cyclotomic and irreducible over Q.
Modulo q the ring splits at 512 distinct roots. Exactly z zero evaluations
mean rank deficiency z, so Smith normal form gives q^z dividing D. The
negacyclic matrix has columns of squared length E = ||s2||^2. Hadamard
therefore gives q^z <= |D| <= E^256. This step has a mathematical argument
here. Z3 checks the subsequent integer optimization. The all-zero polynomial
has D=0 and uses a separate branch. The result is an upper bound on wire
length under the stated framing, not a claim that any maximum is attainable.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
N, Q, LIMIT = 512, 12289, 34034726
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
MARK = '// FE-1 joint operand envelope, revision 1'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay(name, expected_sha):
    path = FORMAL / name
    if digest(path) != expected_sha:
        raise ValueError(f'Formal replay source differs from receipt: {name}')
    run = subprocess.run([sys.executable, '-B', str(path)], cwd=ROOT, text=True,
                         capture_output=True, timeout=240)
    if run.returncode:
        raise RuntimeError(f'{name} exited {run.returncode}: {run.stderr[-1600:]} {run.stdout[-800:]}')
    decoder = json.JSONDecoder()
    for line in reversed(run.stdout.splitlines()):
        if line.startswith('{'):
            entry = decoder.decode(line)
            if entry.get('status') == 'PASS':
                if name.startswith('release_slh'):
                    assert entry['relaxed_floor_bytes']['16'] == 50768
                return {'script': name, 'sha256': expected_sha, 'status': 'PASS'}
    raise ValueError(f'Missing PASS receipt: {name}')


def min_s2_energy(zeros):
    target = Q ** zeros
    lo, hi = 1, LIMIT + 1
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** (N // 2) >= target:
            hi = mid
        else:
            lo = mid + 1
    return lo


def min_s1_energy(high_sum):
    # Balancing integer quotients minimizes sum of squares at fixed sum.
    level, extra = divmod(high_sum, N)
    return 128 ** 2 * (N * level ** 2 + extra * (2 * level + 1))


def max_high_sum(remaining):
    lo, hi = 0, math.isqrt(N * remaining) // 128 + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if min_s1_energy(mid) <= remaining:
            lo = mid
        else:
            hi = mid
    assert min_s1_energy(lo) <= remaining < min_s1_energy(lo + 1)
    return lo


def size(zeros, high_sum):
    # Per coefficient: sign, seven low bits, high quotient in unary with stop bit.
    return 1 + (9 * N + high_sum + 7) // 8 + 2 * zeros


def envelope(nonzero):
    energies = [(z, min_s2_energy(z)) for z in range(N + 1)] if nonzero else [(N, 0)]
    feasible = [(z, e) for z, e in energies if e <= LIMIT]
    best = max(size(z, max_high_sum(LIMIT - e)) for z, e in feasible)
    if nonzero:
        for z, e in energies:
            assert (e - 1) ** (N // 2) < Q ** z
            assert e > LIMIT or Q ** z <= e ** (N // 2)
    # Independent upper model. For each integer quotient h and integer j,
    # (h-j)(h-j-1) >= 0 gives a linear lower bound on h^2. Summing it over
    # coefficients avoids assuming a particular distribution of s1.
    zeros, energy, high_sum = z3.Ints('zeros energy high_sum')
    solver = z3.SolverFor('QF_LIA')
    solver.set(timeout=60000)
    solver.add(high_sum >= 0, z3.Or(*[z3.And(zeros == z, energy >= e) for z, e in feasible]))
    for j in range(math.isqrt(LIMIT // N) // 128 + 2):
        solver.add(energy + 128 ** 2 * ((2*j+1)*high_sum - N*j*(j+1)) <= LIMIT)
    wire = 1 + (9*N + high_sum + 7) / 8 + 2*zeros
    solver.push()
    solver.add(wire > best)
    assert solver.check() == z3.unsat, 'Larger operand not excluded'
    solver.pop()
    solver.add(wire == best)
    assert solver.check() == z3.sat, 'Optimization model is vacuous or inconsistent'
    return {'operand_bound_bytes': best, 'largest_zero_count_in_relaxation': feasible[-1][0],
            'larger_wire_query': 'unsat', 'at_bound_in_integer_relaxation': 'sat'}


def coefficients(signature):
    assert len(signature) == 666 and signature[0] == 0x39
    raw = signature[41:]
    bits = ''.join(f'{b:08b}' for b in raw)
    pos, out = 0, []
    for _ in range(N):
        head = int(bits[pos:pos+8], 2)
        pos += 8
        stop = bits.index('1', pos)
        value = (head & 127) + 128 * (stop - pos)
        assert value <= 2047 and (value or head < 128)
        out.append(-value if head >= 128 else value)
        pos = stop + 1
    assert '1' not in bits[pos:]
    return out


def hash_point(nonce, message):
    xof = hashlib.shake_256(nonce + message)
    length = 2 * N
    while True:
        raw = xof.digest(length)
        words = [int.from_bytes(raw[i:i+2], 'big') for i in range(0, length, 2)]
        point = [w % Q for w in words if w < 5*Q]
        if len(point) >= N:
            return point[:N]
        length *= 2


def recover_s1(pk, s2, point):
    assert len(pk) == 897 and pk[0] == 9
    packed = int.from_bytes(pk[1:], 'big')
    h = [(packed >> (14*(N-1-i))) & 16383 for i in range(N)]
    assert max(h) < Q
    product = [0] * (2*N)
    for i, a in enumerate(h):
        for j, b in enumerate(s2):
            product[i+j] += a*b
    residues = [(c-product[i]+product[N+i]) % Q for i, c in enumerate(point)]
    return [x-Q if x > Q//2 else x for x in residues]


def zero_slots(poly, roots):
    total = 0
    for r in roots:
        v = 0
        for a in reversed(poly):
            v = (v*r + a) % Q
        total += v == 0
    return total


def stock_checks(bounds):
    root = next(r for r in range(2, Q) if pow(r, N, Q) == Q-1)
    roots = [pow(root, 2*i+1, Q) for i in range(N)]
    assert len(set(roots)) == N
    assert zero_slots([0], roots) == N and zero_slots([1], roots) == 0
    assert zero_slots([-root, 1], roots) == 1 and (root**N + 1) % Q == 0
    cases = []
    for i in range(8):
        msg = b'Sitoshi/FE1/joint-envelope/' + bytes([i])
        with oqs.Signature('Falcon-padded-512') as falcon:
            pk = falcon.generate_keypair()
            sig = falcon.sign(msg)
            assert falcon.verify(msg, sig, pk)
        s2 = coefficients(sig)
        s1 = recover_s1(pk, s2, hash_point(sig[1:41], msg))
        e1, e2 = sum(x*x for x in s1), sum(x*x for x in s2)
        z = zero_slots(s2, roots)
        assert e1 + e2 <= LIMIT
        if e2:
            assert Q**z <= e2**(N//2)
        else:
            assert z == N
        length = size(z, sum(abs(x)//128 for x in s1))
        assert length <= bounds[bool(e2)]['operand_bound_bytes']
        cases.append({'zero_slots': z, 'joint_squared_norm': e1+e2, 'modeled_operand_bytes': length})
    return cases


def archive(nonzero, zero):
    text = (f'{MARK}\n== Falcon opening length under the joint norm bound\n\n'
            f'For SIT-BIP-0304 FE-1, an opening with a nonzero Falcon signature polynomial s2 occupies at most '
            f'{nonzero:,} bytes under the one-byte tag, compressed s1 and two-byte-per-zero-slot framing. '
            f'The zero-polynomial branch retains a separate ceiling of {zero:,} bytes. '
            'For nonzero s2, every vanishing evaluation contributes a factor of 12,289 to the determinant '
            'of negacyclic multiplication. Hadamard’s inequality bounds that determinant using the squared '
            'norm of s2. The remaining norm bounds the unary part of s1. Z3 excluded longer encodings in '
            'each integer model. Attainability by a valid signature remains unestablished. Eight stock '
            'padded Falcon signatures passed independent norm and length checks. These bounds concern '
            'operand length. The native opening audit and council vote have separate receipts.\n')
    original = DRAFT.read_bytes()
    if MARK.encode() in original:
        assert text.encode() in original, 'Existing archival result differs'
        return 'already recorded'
    candidate = None
    try:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
            candidate = Path(f.name)
            f.write(original + b'\n' + text.encode())
        with tempfile.TemporaryDirectory() as out:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(out)/'check.pdf')],
                           cwd=ROOT, check=True, timeout=180)
        candidate.chmod(DRAFT.stat().st_mode & 0o777)
        if DRAFT.read_bytes() != original:
            raise RuntimeError('Archival source changed during compile; retry on the current draft')
        os.replace(candidate, DRAFT)
        return 'updated'
    finally:
        if candidate is not None:
            candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Verification requires Python assertions enabled')
    public_sha = digest(ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf')
    assert public_sha == V07
    bounds = {nz: envelope(nz) for nz in (False, True)}
    nz = bounds[True]['operand_bound_bytes']
    zero = bounds[False]['operand_bound_bytes']
    assert nz < zero == 1730
    fixtures = stock_checks(bounds)
    replays = [replay('release_slh128s_complete_fors_floor_z3.py', 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186'),
               replay('release_fe1_reference_prefix_induction_z3.py', 'd04ea8f681fd715aca99c8e1dc15fe19e25fa5be7b926154b6bbdc32dbd8ba98')]
    state = archive(nz, zero) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'nonzero_s2': bounds[True], 'zero_s2': bounds[False],
                      'conditional_reduction_bytes': zero-nz, 'stock_fixtures': fixtures,
                      'public_v07_sha256': public_sha, 'formal_replays': replays,
                      'z3_version': z3.get_version_string(), 'draft': state}, sort_keys=True))


if __name__ == '__main__':
    main()
