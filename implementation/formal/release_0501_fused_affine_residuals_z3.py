"""Check three secp256k1 affine identities directly over Goldilocks. Run with --archive to record a passing receipt."""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798, 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
F = 2**64 - 2**32 + 1
B = 2**29
L = 9
K = 2**34
POINTS = tuple(range(2 * L - 1))
WINDOWS = 51


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def limbs(value):
    require(0 <= value < B**L, 'unsigned limb encoding')
    return tuple((value >> (29 * i)) & (B - 1) for i in range(L))


MOD = limbs(P)
ZERO = (0,) * L


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def evaluate(coeff, t):
    acc = 0
    for a in reversed(coeff):
        acc = (acc * t + a) % F
    return acc


def integer(coeff):
    return sum(c * B**i for i, c in enumerate(coeff))


def residuals(left, right, result, slope):
    # Every returned triple encodes A*D + E = p*q. D and E are linear forms.
    x, y, u, v, h, j, s = map(limbs, (*left, *right, *result, slope))
    return ((s, sub(u, x), sub(y, v)),
            (s, s, tuple(-a-b-c for a, b, c in zip(x, u, h))),
            (s, sub(x, h), tuple(-a-b for a, b in zip(y, j))))


def make_witness(row):
    a, d, e = row
    q, remainder = divmod(integer(a) * integer(d) + integer(e), P)
    require(remainder == 0 and -P < q < P, 'integer quotient')
    biased = limbs(q + P)
    signed_q = sub(biased, MOD)
    coeff = list(e) + [0] * (L - 1)
    for i in range(L):
        for j in range(L):
            coeff[i+j] += a[i]*d[j] - MOD[i]*signed_q[j]
    carries = [0]
    for c in coeff:
        nxt, rem = divmod(c + carries[-1], B)
        require(rem == 0 and -K < nxt < K, 'carry construction')
        carries.append(nxt)
    require(carries[-1] == 0, 'final carry')
    return biased, tuple(carries)


def accepts(row, witness):
    a, d, e = row
    biased, carries = witness
    if len(biased) != L or any(not 0 <= x < B for x in biased):
        return False
    if len(carries) != len(POINTS)+1 or carries[0] or carries[-1] or any(abs(c) >= K for c in carries):
        return False
    signed_q = sub(biased, MOD)
    for t in POINTS:
        v = evaluate(a, t)*evaluate(d, t) + evaluate(e, t) - evaluate(MOD, t)*evaluate(signed_q, t)
        v += evaluate(carries[:-1], t) - B*evaluate(carries[1:], t)
        if v % F:
            return False
    return True


def formal_bounds():
    # Two convolutions of at most nine signed digit products, plus a linear term.
    cmax = 2*L*(B-1)**2 + 3*(B-1)
    c, old, new = z3.Ints('coefficient previous_carry next_carry')
    common = [c >= -cmax, c <= cmax, old > -K, old < K]
    residual = c + old - B*new
    checks = {}
    def check(name, clauses, expected):
        s = z3.Solver()
        s.set(timeout=20000)
        s.add(*clauses)
        actual = s.check()
        require(actual == expected, f'{name}: {actual}')
        checks[name] = str(actual)
    check('coefficient_can_wrap', common + [new > -K, new < K, z3.Or(residual >= F, residual <= -F)], z3.unsat)
    check('exact_carry_escapes_range', common + [residual == 0, z3.Or(new >= K, new <= -K)], z3.unsat)
    check('unbounded_carry_wrap_control', common + [residual == F], z3.sat)
    # These envelopes follow directly from canonical coordinate and slope bounds.
    t = P-1
    for name, lower, upper in [('slope', -t*t-t, t*t+t), ('x', -3*t, t*t), ('y', -t*t-2*t, t*t)]:
        q = z3.Int('quotient_' + name)
        check(name + '_quotient_exceeds_bias', [P*q >= lower, P*q <= upper, z3.Or(q <= -P, q >= P)], z3.unsat)
    require(2*P < B**L, 'biased quotient capacity')
    # An invertible Vandermonde matrix makes the 17 tests an identity check.
    determinant = 1
    for i, x in enumerate(POINTS):
        for y in POINTS[:i]:
            determinant = determinant*(x-y) % F
    require(determinant*pow(determinant, -1, F) % F == 1, 'singular evaluation matrix')
    return checks


def add(left, right):
    x, y = left
    u, v = right
    if x == u:
        require(left == right and y != 0, 'point at infinity in fixture builder')
        s = 3*x*x*pow(2*y, -1, P) % P
    else:
        s = (v-y)*pow(u-x, -1, P) % P
    h = (s*s-x-u) % P
    return (h, (s*(x-h)-y) % P), s


def materialized_check(left, right, result, s):
    x, y = left
    u, v = right
    h, j = result
    vals = tuple(n % P for n in (u-x, v-y, x+u+h, x-h, y+j))
    encoded = [limbs(n) for n in vals]
    dx, dy, xs, back, ys = map(integer, encoded)
    require((s*dx-dy) % P == (s*s-xs) % P == (s*back-ys) % P == 0, 'split baseline')
    return sum(map(len, encoded))


def openssl_key(k):
    # RFC 5915 ECPrivateKey with the secp256k1 named-curve OID, no embedded public key.
    der = bytes.fromhex('302e0201010420') + k.to_bytes(32, 'big') + bytes.fromhex('a00706052b8104000a')
    cmd = ['openssl', 'ec', '-inform', 'DER', '-pubout', '-outform', 'DER', '-conv_form', 'compressed']
    spki = subprocess.run(cmd, input=der, capture_output=True, check=True).stdout
    prefix = bytes.fromhex('3036301006072a8648ce3d020106052b8104000a032200')
    require(spki.startswith(prefix) and len(spki) == len(prefix)+33, 'unexpected OpenSSL SPKI')
    return spki[len(prefix):]


def trace_checks():
    base = add(G, G)[0]
    tables = []
    for _ in range(WINDOWS):
        table = [None, base]
        for _ in range(2, 32):
            table.append(add(table[-1], base)[0])
        tables.append(table)
        for _ in range(5):
            base = add(base, base)[0]
    tests = dict(keys=0, additions=0, identities=0, split_intermediate_limbs=0, bad_carries=0, bad_quotients=0, bad_coordinates=0)
    for sample in range(12):
        k, point = 1, G
        for w, table in enumerate(tables):
            raw = hashlib.sha256(f'Sitoshi affine residue/{sample}/{w}'.encode()).digest()
            digit = 1 + int.from_bytes(raw[:4], 'big') % (15 if w == WINDOWS-1 else 31)
            target = table[digit]
            require(point[0] != target[0], 'fixture is outside distinct-x domain')
            result, s = add(point, target)
            tests['split_intermediate_limbs'] += materialized_check(point, target, result, s)
            rows = residuals(point, target, result, s)
            ws = [make_witness(row) for row in rows]
            for row, (biased, carries) in zip(rows, ws):
                require(accepts(row, (biased, carries)), 'honest identity rejected')
                tests['identities'] += 1
                if sample == 0:
                    for i in range(1, len(carries)-1):
                        bad = list(carries)
                        bad[i] += 1
                        require(not accepts(row, (biased, bad)), 'carry mutation accepted')
                        tests['bad_carries'] += 1
                    bad = list(biased)
                    bad[0] ^= 1
                    require(not accepts(row, (bad, carries)), 'quotient mutation accepted')
                    tests['bad_quotients'] += 1
            for axis in (0, 1):
                changed = list(result)
                changed[axis] = (changed[axis]+1) % P
                other = residuals(point, target, changed, s)
                require(not all(accepts(r, v) for r, v in zip(other, ws)), 'coordinate mutation accepted')
                tests['bad_coordinates'] += 1
            k += digit << (1+5*w)
            point = result
            tests['additions'] += 1
        actual = bytes([2+(point[1]&1)]) + point[0].to_bytes(32, 'big')
        require(0 < k < N and actual == openssl_key(k), 'OpenSSL key disagreement')
        tests['keys'] += 1
    require(tests['split_intermediate_limbs'] == 45*tests['additions'], 'limb comparison')
    return tests


def replays():
    paths = {
        'implementation/formal/release_pq_frame_overhead_z3.py': '659a3d8f684d486920280bc16adb2e7f510f1d032ba6af140955db4fbd1e9609',
        'implementation/formal/release_ots_key_reference_scope_z3.py': '4a9ba71a4a8146e6f44bab18ebb4574f56d7a5ecc647607b735f1072164bb247',
        'implementation/crypto/bip86_signed_digit_limb_lookup.py': '6f4b678c26626660b68084034efbd8373b986a948a05466824301b13691e3628',
    }
    for path, expected in paths.items():
        require(digest((ROOT/path).read_bytes()) == expected, 'replay source drift: '+path)
        proc = subprocess.run([sys.executable, str(ROOT/path)], cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True, timeout=300)
        if path.endswith('bip86_signed_digit_limb_lookup.py'):
            receipt = json.loads(next(line for line in reversed(proc.stdout.splitlines()) if line.startswith('{')))
            require(receipt['status'] == 'PASS' and receipt['checked_mode_window_digit_cases'] == 4896 and receipt['totals_including_digit_booleanity']['signed'] == 666, 'lookup benchmark drift')
    return paths


def archive(stats):
    title = '= Direct affine equations for BIP-86 recovery'
    note = (title + '\n\nFor canonical secp256k1 coordinates, a canonical slope, and distinct input x coordinates, the prover can enforce the three affine addition equations directly. Each equation uses 17 Goldilocks evaluation points, a biased modular quotient and 16 interior carries. Z3 checked the coefficient and carry bounds. In the separately reduced comparison, five intermediate residues occupy 45 radix limbs per addition, or 2,295 across 51 additions. Direct equations remove those intermediate limbs. Both versions still need the slope, coordinates and modular multiplication checks.\n\n'
            + f"The RunPod fixture checked {stats['identities']:,} identities across {stats['keys']} complete public keys against OpenSSL. The fixtures use nonzero unsigned window entries. Turn 1066 covers exceptional denominators for its centered schedule separately. Total constraint rows, serialized recovery proof bytes and verifier time remain open.\n")
    original = ARCHIVE.read_bytes()
    old_text = original.decode('utf-8')
    if title in old_text:
        require(note in old_text, 'archive section already exists with different text')
        candidate = original
    else:
        candidate = original + ('\n\n'+note).encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=ARCHIVE.parent, suffix='.typ', delete=False) as f:
        tmp = Path(f.name)
        f.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as out:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(tmp), str(Path(out)/'candidate.pdf')], cwd=ROOT, check=True, timeout=300)
        require(ARCHIVE.read_bytes() == original, 'archival draft changed during compile')
        if candidate != original:
            os.chmod(tmp, ARCHIVE.stat().st_mode & 0o777)
            os.replace(tmp, ARCHIVE)
    finally:
        tmp.unlink(missing_ok=True)
    return digest(candidate)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(digest(PUBLIC.read_bytes()) == PUBLIC_SHA, 'public v0.7 digest')
    manifest = (PUBLIC.parent/'SHA256SUMS.txt').read_text().splitlines()
    require(any(PUBLIC.name in line and PUBLIC_SHA in line.lower() for line in manifest), 'public manifest')
    bounds = formal_bounds()
    stats = trace_checks()
    sources = replays()
    receipt = dict(status='PASS', z3_version=z3.get_version_string(), z3=bounds, fixtures=stats, source_sha256=digest(Path(__file__).read_bytes()), replayed_sources=sources, public_v07_sha256=PUBLIC_SHA, split_limbs_removed_per_addition=45, scope='Distinct-x affine gadget with canonical inputs. Cost difference counts intermediate radix limbs. End-to-end proof size, rows and timings are unmeasured.')
    if args.archive:
        receipt['compile_checked_archive_sha256'] = archive(stats)
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()
