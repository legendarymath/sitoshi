"""Measure exact Falcon secret-key recompletion from two secret polynomials.

Offline research benchmark. All keys are fresh and ephemeral. The integer
arithmetic is variable-time. No private coefficients or backup digests are
printed. The caller supplies an independently trusted enrollment digest.
"""
import hashlib
import hmac
import json
import math
import os
import platform
import statistics
import time

import flint
import oqs
from flint import fmpz_poly as Poly


ALG = 'Falcon-padded-512'
N = 512
Q = 12289
RAW = 0x59
COMPACT = 0x01
PART = N * 6 // 8
PREFIX = 1 + 2 * PART
FULL = PREFIX + N
SLOTS = 16
ANCHOR_DOMAIN = b'Sitoshi/offline-falcon512-basis-backup/v1\x00'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def coeffs(p, width):
    values = list(p.coeffs())
    if len(values) > width:
        raise ArithmeticError('polynomial degree exceeds representation')
    return values + [0] * (width - len(values))


def fold(p, n):
    # Every product here has degree less than 2n. Reduce using x^n = -1.
    c = coeffs(p, 2 * n)
    return Poly([c[i] - c[n + i] for i in range(n)])


def mul(a, b, n):
    return fold(a * b, n)


def adjoint(p, n):
    c = coeffs(p, n)
    return Poly([c[0]] + [-x for x in reversed(c[1:])])


def cofactor(p, n):
    """Return t and d with p*t=d in Z[x]/(x^n+1), using field norms."""
    c = coeffs(p, n)
    if n == 1:
        return Poly([1]), int(c[0])
    even = Poly(c[::2])
    odd = Poly(c[1::2])
    norm = fold(even * even - Poly([0, 1]) * odd * odd, n // 2)
    t, d = cofactor(norm, n // 2)
    lifted = [0] * n
    lifted[::2] = coeffs(t, n // 2)
    conjugate = Poly([v if i % 2 == 0 else -v for i, v in enumerate(c)])
    return mul(conjugate, Poly(lifted), n), d


def complete_basis(f, g, n):
    """Find a canonical integral F,G satisfying fG-gF=q when norms are coprime."""
    ft, a = cofactor(f, n)
    gt, b = cofactor(g, n)
    if a <= 0 or b <= 0 or math.gcd(a, b) != 1:
        return None
    require(mul(f, ft, n) == Poly([a]), 'f cofactor identity')
    require(mul(g, gt, n) == Poly([b]), 'g cofactor identity')
    u = pow(a, -1, b) if b > 1 else 0
    v = (1 - u * a) // b
    F0 = gt * (-Q * v)
    G0 = ft * (Q * u)

    # Subtract a multiple of (f,g) to reduce the large Bezout solution.
    # Projection and nearest-integer rounding are exact. Half ties go up.
    fs = adjoint(f, n)
    gs = adjoint(g, n)
    gram = mul(f, fs, n) + mul(g, gs, n)
    inv, denominator = cofactor(gram, n)
    require(denominator > 0, 'nonpositive Gram norm')
    require(mul(gram, inv, n) == Poly([denominator]), 'Gram cofactor identity')
    numerator = mul(mul(F0, fs, n) + mul(G0, gs, n), inv, n)
    k = Poly([(2 * int(x) + denominator) // (2 * denominator)
              for x in coeffs(numerator, n)])
    F = F0 - mul(f, k, n)
    G = G0 - mul(g, k, n)
    require(mul(f, G, n) - mul(g, F, n) == Poly([Q]), 'NTRU equation')
    return F, G


def unpack_short(data):
    if len(data) != PART:
        raise ValueError('short polynomial length')
    out = []
    for i in range(0, len(data), 3):
        word = int.from_bytes(data[i:i + 3], 'big')
        for shift in (18, 12, 6, 0):
            v = (word >> shift) & 63
            if v == 32:
                raise ValueError('reserved short coefficient')
            out.append(v if v < 32 else v - 64)
    return Poly(out)


def candidate(body):
    if len(body) != 2 * PART:
        raise ValueError('compact body length')
    pair = complete_basis(unpack_short(body[:PART]), unpack_short(body[PART:]), N)
    if pair is None:
        return None
    values = [int(x) for x in coeffs(pair[0], N)]
    if any(abs(x) > 127 for x in values):
        return None
    return bytes([RAW]) + body + bytes(x % 256 for x in values)


def anchor(sk):
    return hashlib.sha256(ANCHOR_DOMAIN + sk).digest()


def enroll(sk):
    if len(sk) != FULL or sk[0] != RAW or 128 in sk[PREFIX:]:
        raise ValueError('unsupported stock secret encoding')
    body = sk[1:PREFIX]
    recovered = candidate(body)
    if recovered is not None and hmac.compare_digest(sk, recovered):
        return bytes([COMPACT]) + body
    return sk


def restore(record, trusted_digest):
    if len(record) == FULL and record[0] == RAW:
        sk = record
    elif len(record) == PREFIX and record[0] == COMPACT:
        sk = candidate(record[1:])
    else:
        raise ValueError('backup framing')
    if sk is None or not hmac.compare_digest(anchor(sk), trusted_digest):
        raise ValueError('enrolled signing key mismatch')
    return sk


def must_reject(record, digest):
    try:
        restore(record, digest)
    except ValueError:
        return
    raise RuntimeError('backup control accepted')


def arithmetic_self_test():
    for entries in ([1, 2], [3, 0, -2, 1], [0, 1, 2, -3, 0, 1, -2, 1]):
        n = len(entries)
        p = Poly(entries)
        t, d = cofactor(p, n)
        require(mul(p, t, n) == Poly([d]), 'small ring cofactor')
        require(adjoint(adjoint(p, n), n) == p, 'adjoint involution')
    F, G = complete_basis(Poly([1]), Poly([1]), 8)
    require(F == Poly([-6145]) and G == Poly([6144]), 'rounding convention')
    require(complete_basis(Poly([2]), Poly([2]), 8) is None, 'noncoprime norms')


def main():
    arithmetic_self_test()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    rows = []
    previous_digest = None
    with oqs.Signature(ALG) as verifier:
        for slot in range(SLOTS):
            with oqs.Signature(ALG) as signer:
                pk = signer.generate_keypair()
                original = signer.export_secret_key()
            digest = anchor(original)
            start = time.perf_counter_ns()
            record = enroll(original)
            enroll_ns = time.perf_counter_ns() - start
            # Only the record and its independent digest enter the decoder.
            start = time.perf_counter_ns()
            rebuilt = restore(record, digest)
            restore_ns = time.perf_counter_ns() - start
            require(rebuilt == original, 'restored bytes differ')
            require(restore(original, digest) == original, 'literal restore')
            payment = hashlib.sha256(b'Sitoshi/basis-test/payment/' + slot.to_bytes(4, 'big')).digest()
            changed = bytes([payment[0] ^ 1]) + payment[1:]
            with oqs.Signature(ALG, secret_key=rebuilt) as restored_signer:
                sig = restored_signer.sign(payment)
            require(verifier.verify(payment, sig, pk), 'intended payment failed')
            require(not verifier.verify(changed, sig, pk), 'changed payment accepted')
            must_reject(record[:-1], digest)
            must_reject(record + b'\x00', digest)
            must_reject(bytes([255]) + record[1:], digest)
            damaged = bytearray(record)
            damaged[-1] ^= 1
            must_reject(bytes(damaged), digest)
            if previous_digest is not None:
                must_reject(record, previous_digest)
            previous_digest = digest
            rows.append({'slot': slot, 'mode': 'compact' if record[0] == COMPACT else 'literal',
                         'record_B': len(record), 'digest_B': len(digest),
                         'standalone_total_B': len(record) + len(digest),
                         'saved_vs_stock_with_same_digest_B': len(original) - len(record),
                         'enroll_ns': enroll_ns, 'restore_ns': restore_ns})
    modes = {}
    for mode in ('compact', 'literal'):
        subset = [r for r in rows if r['mode'] == mode]
        modes[mode] = {'count': len(subset), 'median_restore_ms':
                       statistics.median(r['restore_ns'] for r in subset) / 1e6 if subset else None}
    print(json.dumps({'status': 'PASS', 'algorithm': ALG, 'python_flint': flint.__version__,
                      'machine': platform.machine(), 'cpu': cpu, 'rows': rows, 'modes': modes,
                      'exact_restores': len(rows), 'verified_payments': len(rows),
                      'changed_payments_rejected': len(rows), 'public_key_bytes_used_by_restore': 0,
                      'total_saved_B': sum(r['saved_vs_stock_with_same_digest_B'] for r in rows),
                      'scope': 'Offline, variable-time host reference. PASS includes literal fallback. The compact count measures how often the stock signing key was reproduced from f and g. Storage counts include the trusted digest and exclude encryption framing.'}))


if __name__ == '__main__':
    main()
