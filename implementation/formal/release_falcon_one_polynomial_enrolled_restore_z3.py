"""Offline Falcon recovery research. Run with --update-draft to archive a passing panel."""
import argparse
import hashlib
import hmac
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

from flint import fmpz_poly
import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
ALG = 'Falcon-padded-512'
N = 512
Q = 12289
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
MODULI = {n: fmpz_poly([1] + [0] * (n - 1) + [1]) for n in (2, 4, 8, 16, 32, 64, 128, 256, 512)}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def coefficients(p, n):
    return [int(p[i]) if i < len(p) else 0 for i in range(n)]


def product(a, b):
    n = len(a)
    require(len(b) == n, 'ring dimension mismatch')
    if n == 1:
        return [a[0] * b[0]]
    return coefficients((fmpz_poly(a) * fmpz_poly(b)) % MODULI[n], n)


def flip(a):
    return [v if i % 2 == 0 else -v for i, v in enumerate(a)]


def lift(a):
    result = [0] * (2 * len(a))
    result[::2] = a
    return result


def norm_down(a):
    result = product(a, flip(a))
    require(not any(result[1::2]), 'field norm has an odd coefficient')
    return result[::2]


def adjoint(a):
    return [a[0]] + [-v for v in a[:0:-1]]


def inverse_certificate(a):
    # Returns (b,d) with a*b = d in the negacyclic ring.
    if len(a) == 1:
        require(a[0] != 0, 'zero norm')
        return [1], a[0]
    b, d = inverse_certificate(norm_down(a))
    return product(flip(a), lift(b)), d


def bezout(a, b):
    old, cur = abs(a), abs(b)
    x, u, y, v = 1, 0, 0, 1
    while cur:
        k, rem = divmod(old, cur)
        old, cur = cur, rem
        x, u = u, x - k * u
        y, v = v, y - k * v
    return old, x if a >= 0 else -x, y if b >= 0 else -y


def particular(f, g):
    if len(f) == 1:
        d, x, y = bezout(f[0], g[0])
        require(d and Q % d == 0, 'no scalar lift through this norm tower')
        return [-y * (Q // d)], [x * (Q // d)]
    small_f, small_g = particular(norm_down(f), norm_down(g))
    return product(lift(small_f), flip(g)), product(lift(small_g), flip(f))


def add(a, b):
    return [x + y for x, y in zip(a, b)]


def subtract(a, b):
    return [x - y for x, y in zip(a, b)]


def complete_basis(f, g):
    big_f, big_g = particular(f, g)
    denominator = add(product(f, adjoint(f)), product(g, adjoint(g)))
    numerator = add(product(big_f, adjoint(f)), product(big_g, adjoint(g)))
    inverse, d = inverse_certificate(denominator)
    require(product(denominator, inverse) == [d] + [0] * (len(f) - 1), 'inverse certificate')
    scaled = product(numerator, inverse)
    if d < 0:
        d, scaled = -d, [-v for v in scaled]
    nearest = [(2 * v + d) // (2 * d) for v in scaled]
    big_f = subtract(big_f, product(nearest, f))
    big_g = subtract(big_g, product(nearest, g))
    require(subtract(product(f, big_g), product(g, big_f)) == [Q] + [0] * (len(f) - 1), 'NTRU determinant')
    return big_f


def unpack(data, width, signed):
    require(len(data) * 8 == N * width, 'packed length')
    word = int.from_bytes(data, 'big')
    mask = (1 << width) - 1
    values = [(word >> (width * (N - 1 - i))) & mask for i in range(N)]
    if signed:
        sign = 1 << (width - 1)
        values = [v if v < sign else v - 2 * sign for v in values]
        require(-sign not in values, 'reserved signed coefficient')
    return values


def pack_signed(values, width):
    limit = 1 << (width - 1)
    require(len(values) == N and all(-limit < v < limit for v in values), 'coefficient outside stock format')
    word = 0
    for v in values:
        word = (word << width) | (v % (2 * limit))
    return word.to_bytes(N * width // 8, 'big')


def reconstruct(record, public):
    require(len(record) == 385 and record[0] == 0xa1, 'compact format')
    require(len(public) == 897 and public[0] == 9, 'enrolled public format')
    f = unpack(record[1:], 6, True)
    h = unpack(public[1:], 14, False)
    require(max(h) < Q, 'noncanonical public coefficient')
    g = [(v + Q // 2) % Q - Q // 2 for v in product(h, f)]
    encoded_g = pack_signed(g, 6)
    encoded_F = pack_signed(complete_basis(f, g), 8)
    return bytes([0x59]) + record[1:] + encoded_g + encoded_F


def digest(key):
    return hashlib.sha256(b'Sitoshi/Falcon/enrolled-stock-key/v1\x00' + key).digest()


def enroll(key, public):
    require(len(key) == 1281 and key[0] == 0x59, 'stock secret format')
    compact = bytes([0xa1]) + key[1:385]
    try:
        recovered = reconstruct(compact, public)
    except ValueError:
        return key, digest(key)
    return (compact if hmac.compare_digest(recovered, key) else key), digest(key)


def restore(record, public, trusted_digest):
    if len(record) == 1281 and record[0] == 0x59:
        key = record
    else:
        key = reconstruct(record, public)
    require(hmac.compare_digest(digest(key), trusted_digest), 'enrollment digest mismatch')
    return key


def must_reject(record, public, tag):
    try:
        restore(record, public, tag)
    except ValueError:
        return
    raise RuntimeError('damaged or mismatched compact enrollment accepted')


def formal_checks():
    a, b = z3.Ints('coefficient_a coefficient_b')
    solver = z3.Solver()
    solver.add(a >= -31, a <= 31, b >= -31, b <= 31, (a - b) % Q == 0, a != b)
    require(solver.check() == z3.unsat, 'ambiguous six-bit lift')
    f, g, F, G, k = z3.Ints('f g F G k')
    difference = f * (G-k*g) - g * (F-k*f) - (f*G-g*F)
    require(z3.is_true(z3.simplify(difference == 0, som=True)), 'determinant reduction identity')
    require(complete_basis([1, 0], [0, 0]) == [0, 0], 'small-ring control')
    return ['unique six-bit lift modulo 12289', 'determinant-preserving reduction identity']


def run_panel():
    fixtures = []
    for _ in range(8):
        with oqs.Signature(ALG) as signer:
            public = signer.generate_keypair()
            fixtures.append((public, signer.export_secret_key()))
    require(len({pk for pk, _ in fixtures}) == len(fixtures), 'duplicate enrollment')
    rows = []
    with oqs.Signature(ALG) as verifier:
        for i, (public, key) in enumerate(fixtures):
            record, tag = enroll(key, public)
            start = time.perf_counter_ns()
            restored = restore(record, public, tag)
            elapsed = time.perf_counter_ns() - start
            require(hmac.compare_digest(restored, key), 'stock key mismatch')
            message = hashlib.sha256(b'Sitoshi/payment-fixture/' + public).digest()
            with oqs.Signature(ALG, secret_key=restored) as signer:
                signature = signer.sign(message)
            require(verifier.verify(message, signature, public), 'payment authorization failed')
            require(not verifier.verify(bytes([message[0] ^ 1]) + message[1:], signature, public), 'changed digest verified')
            require(restore(key, public, tag) == key, 'literal fallback failed')
            must_reject(record, public, bytes([tag[0] ^ 1]) + tag[1:])
            must_reject(record[:-1] + bytes([record[-1] ^ 1]), public, tag)
            compact = len(record) == 385
            if compact:
                must_reject(record, fixtures[(i + 1) % len(fixtures)][0], tag)
            rows.append({'slot': i, 'compact': compact, 'record_and_digest_B': len(record) + len(tag), 'restore_ns': elapsed})
    require(any(row['compact'] for row in rows), 'no enrollment qualified for compact storage')
    return rows


def archive(text):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    begin = '// BEGIN release-falcon-one-polynomial-restore'
    end = '// END release-falcon-one-polynomial-restore'
    section = (begin + '\n' + text + '\n' + end).encode()
    left, right = begin.encode(), end.encode()
    require(original.count(left) == original.count(right) <= 1, 'ambiguous draft markers')
    if left in original:
        i, j = original.index(left), original.index(right)
        require(j > i, 'reversed draft markers')
        candidate = original[:i] + section + original[j + len(right):]
    else:
        candidate = original.rstrip(b'\r\n') + b'\n\n' + section + b'\n'
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as temp:
        path = Path(temp.name)
    try:
        path.write_bytes(candidate)
        os.chmod(path, draft.stat().st_mode & 0o777)
        with tempfile.TemporaryDirectory() as folder:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(Path(folder) / 'preview.pdf')], check=True, timeout=120)
        require(draft.read_bytes() == original, 'draft changed during preview')
        os.replace(path, draft)
    finally:
        path.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
    require(hashlib.sha256(pdf.read_bytes()).hexdigest() == PUBLIC_HASH, 'published v1.3 checksum mismatch')
    lemmas = formal_checks()
    gate = ROOT / 'specs/drafts/sit_bip_0002_r6_6_f1_fe1_panel_intake.py'
    replay = subprocess.run([sys.executable, str(gate)], cwd=ROOT, capture_output=True, text=True, timeout=90)
    if replay.returncode:
        raise RuntimeError((replay.stdout + replay.stderr)[-2000:])
    lines = [line for line in replay.stdout.splitlines() if line.startswith('PASS:') and 'F1_FE1_PANEL_INTAKE_FROZEN' in line and '20/20' in line]
    require(len(lines) == 1, 'missing F1 replay receipt')
    rows = run_panel()
    compact_times = [r['restore_ns'] for r in rows if r['compact']]
    median_ms = statistics.median(compact_times) / 1e6
    count = len(compact_times)
    text = (f'== Falcon recovery with an enrolled public key\n\nOf {len(rows)} fresh Falcon-padded-512 enrollments, {count} qualified for retaining one secret polynomial. Enrollment used the compact form only after reconstructing all 1,281 bytes of the stock signing key exactly. The other {len(rows) - count} used literal storage. All {len(rows)} restored keys signed their intended payment digest, and verification rejected every changed digest.\n\n'
            f'The compact record uses 384 secret bytes, one format byte and a separately trusted 32-byte enrollment digest. A wallet that already retains the enrolled public key therefore needs 417 additional bytes per compact enrollment. With a separate 897-byte public-key copy, the total reaches 1,314 bytes. The intact key and digest occupy 1,313 bytes. Turn 2527 measured 801 bytes for its two-polynomial backup independent of the public key.\n\n'
            f'The median compact restore took {median_ms:.3f} ms on this host, timed once per qualifying key. The implementation uses variable-time integer arithmetic for offline recovery. Hardware-signer RAM and leakage remain unmeasured. The F1 intake replay passed 20 of 20 checks. Direct FE-1 calibration and physical cross-architecture reports remain open.')
    if args.update_draft:
        archive(text)
    print(json.dumps({'scheme': ALG, 'fresh_enrollments': len(rows), 'exact_restores': len(rows), 'compact_enrollments': count, 'verified_payments': len(rows), 'changed_digest_rejections': len(rows), 'wrong_public_key_controls': count, 'compact_restore_median_ms': median_ms, 'rows': rows, 'formal': lemmas, 'sitoshi_f1': lines[0], 'public_v13_sha256': PUBLIC_HASH, 'draft_updated': args.update_draft, 'scope': 'Fresh-key panel. Compact eligibility is tested at enrollment. Restore timing excludes signing, enrollment and storage I/O.'}))


if __name__ == '__main__':
    main()
