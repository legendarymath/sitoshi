"""Test omission of Falcon's F polynomial from an authenticated per-key backup.

For f*G - g*F = q, subtracting (k*f, k*g) from (F, G) preserves the
key equation. Solve it over the integer negacyclic ring, then choose k by
rounding each coefficient of (F*adj(f) + G*adj(g))/(f*adj(f) + g*adj(g)).
Round exact halves toward positive infinity. Enrollment compares the resulting
native encoding with the original before selecting the compact representation.

Research codec for disposable keys. The calculation uses variable-time big
integers. The caller supplies an already authenticated, decrypted record.
"""
import json
import os
import platform
import statistics
import time

import flint
import oqs
from flint import fmpz_poly


Q = 12289
N = 512
ALG = 'Falcon-padded-512'
RAW_TAG = 0x59
COMPACT_TAG = 0xF1
FG_BYTES = 2 * N * 6 // 8
RAW_BYTES = 1 + FG_BYTES + N
COMPACT_BYTES = 1 + FG_BYTES


class Ineligible(ValueError):
    pass


def mul(a, b):
    """Exact product in Z[x]/(x**n + 1), in ascending coefficient order."""
    n = len(a)
    assert len(b) == n
    product = fmpz_poly(a) * fmpz_poly(b)
    out = [0] * n
    for i in range(len(product)):
        if i < n:
            out[i] = int(product[i])
        else:
            out[i - n] -= int(product[i])
    return out


def flip(a):
    return [v if i % 2 == 0 else -v for i, v in enumerate(a)]


def adj(a):
    return a[:1] + [-v for v in reversed(a[1:])]


def lift(a):
    out = [0] * (2 * len(a))
    out[::2] = a
    return out


def norm(a):
    product = mul(a, flip(a))
    assert not any(product[1::2])
    return product[::2]


def bezout(a, b):
    r, s = abs(a), abs(b)
    u, v, w, z = 1, 0, 0, 1
    while s:
        k = r // s
        r, s = s, r - k * s
        u, v = v, u - k * v
        w, z = z, w - k * z
    return r, u if a >= 0 else -u, w if b >= 0 else -w


def particular(f, g):
    if len(f) == 1:
        d, u, v = bezout(f[0], g[0])
        if d == 0 or Q % d:
            raise Ineligible('scalar norm equation has no integral solution')
        scale = Q // d
        return [-scale * v], [scale * u]
    small_F, small_G = particular(norm(f), norm(g))
    return mul(flip(g), lift(small_F)), mul(flip(f), lift(small_G))


def inverse_fraction(a):
    """Return integer polynomial b and scalar d with a*b = d."""
    if len(a) == 1:
        return [1], a[0]
    b, d = inverse_fraction(norm(a))
    return mul(flip(a), lift(b)), d


def reduced_solution(f, g):
    F, G = particular(f, g)
    af, ag = adj(f), adj(g)
    denominator = [x + y for x, y in zip(mul(f, af), mul(g, ag))]
    numerator = [x + y for x, y in zip(mul(F, af), mul(G, ag))]
    inv, d = inverse_fraction(denominator)
    if d <= 0:
        raise Ineligible('singular or nonpositive projection denominator')
    assert mul(denominator, inv) == [d] + [0] * (len(f) - 1)
    projected = mul(numerator, inv)
    k = [(2 * value + d) // (2 * d) for value in projected]
    assert all(-d <= 2 * (value - step * d) < d for value, step in zip(projected, k))
    F = [x - y for x, y in zip(F, mul(k, f))]
    G = [x - y for x, y in zip(G, mul(k, g))]
    equation = [x - y for x, y in zip(mul(f, G), mul(g, F))]
    assert equation == [Q] + [0] * (len(f) - 1)
    return F, G


def coefficients(payload):
    if len(payload) != FG_BYTES:
        raise ValueError('wrong f,g length')
    out = []
    for i in range(0, len(payload), 3):
        word = int.from_bytes(payload[i:i + 3], 'big')
        for shift in (18, 12, 6, 0):
            digit = (word >> shift) & 63
            if digit == 32:
                raise ValueError('reserved signed coefficient')
            out.append(digit - 64 if digit >= 32 else digit)
    return out[:N], out[N:]


def restore(record):
    if len(record) == RAW_BYTES and record[0] == RAW_TAG:
        return record
    if len(record) != COMPACT_BYTES or record[0] != COMPACT_TAG:
        raise ValueError('unknown archive framing')
    f, g = coefficients(record[1:])
    F, G = reduced_solution(f, g)
    if any(abs(v) > 127 for poly in (F, G) for v in poly):
        raise Ineligible('reconstructed coefficients exceed the eligible range')
    return bytes([RAW_TAG]) + record[1:] + bytes(v & 255 for v in F)


def enroll(raw):
    if len(raw) != RAW_BYTES or raw[0] != RAW_TAG:
        raise ValueError('unexpected liboqs private-key format')
    candidate = bytes([COMPACT_TAG]) + raw[1:COMPACT_BYTES]
    try:
        recovered = restore(candidate)
    except Ineligible as exc:
        return raw, str(exc)
    if recovered != raw:
        return raw, 'different integral representative'
    return candidate, 'exact compact match'


def controls():
    # x**4 = -1. The adjoint maps x to its multiplicative inverse.
    x = [0, 1, 0, 0]
    assert mul(x, adj(x)) == [1, 0, 0, 0]
    F, G = reduced_solution([1, 0, 0, 0], x)
    assert F == [0, 0, 0, Q // 2] and G == [Q - Q // 2, 0, 0, 0]
    for malformed in (b'', bytes(COMPACT_BYTES), bytes([COMPACT_TAG]) + bytes(FG_BYTES - 1), bytes([COMPACT_TAG]) + bytes(FG_BYTES + 1)):
        try:
            restore(malformed)
        except ValueError:
            continue
        raise AssertionError('malformed record accepted')


def main():
    controls()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    rows = []
    with oqs.Signature(ALG) as verifier:
        for index in range(8):
            with oqs.Signature(ALG) as generator:
                public = generator.generate_keypair()
                original = bytes(generator.export_secret_key())
            assert restore(original) == original
            start = time.thread_time_ns()
            record, reason = enroll(original)
            enroll_ns = time.thread_time_ns() - start
            start = time.thread_time_ns()
            recovered = restore(record)
            restore_ns = time.thread_time_ns() - start
            assert recovered == original
            message = b'Sitoshi/Falcon/disposable-payment/' + index.to_bytes(4, 'big')
            with oqs.Signature(ALG, secret_key=recovered) as signer:
                signature = signer.sign(message)
            assert verifier.verify(message, signature, public)
            assert not verifier.verify(message + b'!', signature, public)
            rows.append({'case': index, 'record_bytes': len(record), 'selection': reason, 'enroll_thread_ns': enroll_ns, 'restore_thread_ns': restore_ns})
    compact_times = [row['restore_thread_ns'] for row in rows if row['selection'] == 'exact compact match']
    print(json.dumps({'status': 'PASS', 'algorithm': ALG, 'machine': platform.machine(), 'cpu': cpu, 'python_flint': flint.__version__, 'keys': len(rows), 'compact_keys': len(compact_times), 'raw_fallback_keys': len(rows) - len(compact_times), 'panel_bytes_saved_vs_native': sum(RAW_BYTES - row['record_bytes'] for row in rows), 'median_compact_restore_thread_ns': statistics.median(compact_times) if compact_times else None, 'exact_restores': len(rows), 'valid_payments': len(rows), 'changed_payments_rejected': len(rows), 'rows': rows, 'scope': 'Per-key authenticated-backup payload only. Stock signing is outside timing. Eligibility is checked per key. Hardware RAM, leakage and FN-DSA conformance remain open.'}))


if __name__ == '__main__':
    main()
