"""Test a public coordinate shift for the SR-1 Booleanity trace oracle.

Let H be the n-th roots of unity. Use X = T - c as the FRI coordinate.
On the trace points H-c, Z(X)=(X+c)^n-1 vanishes. Encode a trace as
F(X)=f(X)+Z(X)R(X), with deg(f)<n and deg(R)<h. Translation preserves
both the trace and the degree budget. The verifier would evaluate Z in the
new coordinate. This experiment changes no wallet or consensus rule.

For fixed fold challenges and queries, let L collect every transmitted
query-pair value and every terminal coefficient. These are linear maps.
Polynomial division by monic Z makes (f,R) a parametrization of every
polynomial of degree < n+h. Thus rank(L) is the joint image dimension.
Uniform R hides the trace in this observation exactly when rank(LZ)
equals rank(L): all traces then induce the same uniform distribution.

Only field openings of this oracle enter L. Hash commitments, the quotient,
Fiat-Shamir conditioning, multi-row transitions and production dimensions
need separate analysis. The public deterministic RNG generates test vectors.
"""

import hashlib
import json
import math
import random

P = (1 << 64) - (1 << 32) + 1
INV2 = (P + 1) // 2


def root(order):
    assert order >= 2 and order & (order - 1) == 0 and (P - 1) % order == 0
    value = pow(7, (P - 1) // order, P)
    assert pow(value, order // 2, P) == P - 1
    return value


def evaluate(coeffs, x):
    result = 0
    for a in reversed(coeffs):
        result = (result * x + a) % P
    return result


def shift_polynomial(coeffs, shift):
    # Horner composition with the polynomial X + shift, low degree first.
    translated = []
    for a in reversed(coeffs):
        nxt = [a] + translated.copy()
        for i, value in enumerate(translated):
            nxt[i] = (nxt[i] + shift * value) % P
        translated = nxt
    return translated


def trace_fixture(n, rng):
    bits = [rng.randrange(2) for _ in range(n)]
    assert len(set(bits)) == 2
    omega = root(n)
    points = [pow(omega, i, P) for i in range(n)]
    inv_n = pow(n, -1, P)
    coeffs = []
    for j in range(n):
        total = sum(bit * points[(-i * j) % n] for i, bit in enumerate(bits))
        coeffs.append(total * inv_n % P)
    assert [evaluate(coeffs, t) for t in points] == bits
    return coeffs, points, bits


def rank(rows):
    pivots = {}
    for source in rows:
        row = source.copy()
        for col in range(len(row)):
            value = row[col]
            if value == 0:
                continue
            if col not in pivots:
                inv = pow(value, -1, P)
                pivots[col] = [v * inv % P for v in row[col:]]
                break
            for j, pivot in enumerate(pivots[col], col):
                row[j] = (row[j] - value * pivot) % P
    return len(pivots)


def dot(a, b):
    assert len(a) == len(b)
    return sum(x * y for x, y in zip(a, b)) % P


def public_shifts(n, domain):
    # Keep every opening point outside the trace domain. Select using public
    # parameters alone, before drawing the trace, queries or challenges.
    shifts = []
    for c in range(1, 4097):
        if all(pow((x + c) % P, n, P) != 1 for x in domain):
            shifts.append(c)
            if len(shifts) == 2:
                return shifts
    raise ValueError('could not select two disjoint translated domains')


def measure(n, domain, c, schedule):
    h = n
    width = n + h
    # Reinitialize per shift so that both shifts see identical fixtures.
    rng = random.Random(f'SR1-shifted-trace/v1/{n}/{schedule}')
    trace_t, trace_points, bits = trace_fixture(n, rng)
    trace_x = shift_polynomial(trace_t, c)
    mask = [rng.randrange(P) for _ in range(h)]
    vanishing = [math.comb(n, j) * pow(c, n-j, P) % P for j in range(n+1)]
    vanishing[0] = (vanishing[0] - 1) % P
    for t, bit in zip(trace_points, bits):
        x = (t - c) % P
        assert evaluate(vanishing, x) == 0 and evaluate(trace_x, x) == bit

    # Evaluation-side oracle uses the original T-coordinate trace and a
    # direct exponentiation for Z. It does not use the coefficient rows.
    xs = domain.copy()
    values = [(evaluate(trace_t, (x+c) % P) + (pow(x+c, n, P)-1) * evaluate(mask, x)) % P for x in xs]
    joint_rows = []
    mask_rows = []

    def record(row):
        # Column j of multiplication by Z is X^j Z.
        blind_row = [dot(row[j:j+n+1], vanishing) for j in range(h)]
        mask_rows.append(blind_row)
        joint_rows.append(row)
        return (dot(row[:n], trace_x) + dot(blind_row, mask)) % P

    indices = rng.sample(range(len(xs)//2), 3 if n == 64 else 6)
    weights = [1]
    while width // len(weights) > 4:
        half = len(xs) // 2
        parents = sorted({i % half for i in indices})
        b = len(weights)
        # After log2(b) folds, monomial X^k contributes
        # weights[k mod b] * Y^floor(k/b) with Y=X^b.
        for parent in parents:
            for idx in (parent, parent + half):
                y = xs[idx]
                powers = [pow(y, j, P) for j in range(width // b)]
                row = [weights[k % b] * powers[k // b] % P for k in range(width)]
                assert record(row) == values[idx]
        alpha = rng.randrange(1, P)
        folded = []
        for i in range(half):
            pos, neg = values[i], values[i + half]
            y = xs[i]
            assert xs[i + half] == -y % P
            folded.append(((pos + neg) + alpha * (pos - neg) * pow(y, -1, P)) * INV2 % P)
        values = folded
        xs = [x*x % P for x in xs[:half]]
        weights += [alpha * w % P for w in weights]
        indices = parents

    terminal = []
    b = len(weights)
    for j in range(width // b):
        row = [0] * width
        row[j*b:(j+1)*b] = weights
        terminal.append(record(row))
    assert len(terminal) == 4
    assert [evaluate(terminal, y) for y in xs] == values
    joint_rank = rank(joint_rows)
    blind_rank = rank(mask_rows)
    assert 0 < blind_rank <= joint_rank <= len(joint_rows)
    assert joint_rank - blind_rank <= n
    return {'trace_rows': n, 'mask_coefficients': h, 'public_shift': c,
            'schedule': schedule, 'observed_field_elements': len(joint_rows),
            'terminal_coefficients': len(terminal), 'joint_rank': joint_rank,
            'mask_rank': blind_rank, 'rank_gap': joint_rank - blind_rank}


def main():
    assert rank([[0, 0], [1, 2], [2, 4]]) == 1
    assert rank([[0, 1], [1, 0], [1, 1]]) == 2
    results = []
    for n in (64, 128):
        domain_size = 8 * (2*n)
        omega = root(domain_size)
        domain = [7 * pow(omega, i, P) % P for i in range(domain_size)]
        assert len(set(domain)) == domain_size
        shifts = public_shifts(n, domain)
        for schedule in range(4):
            for c in shifts:
                results.append(measure(n, domain, c, schedule))
    assert len(results) == 16
    passed = sum(r['rank_gap'] == 0 for r in results)
    digest = hashlib.sha256(json.dumps(results, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    print(json.dumps({'arithmetic_checks': 'PASS', 'schedules_with_full_mask_image': passed,
                      'shift_schedule_pairs': len(results), 'rows_sha256': digest,
                      'candidate_result': 'passes sampled trace-oracle criterion' if passed == len(results) else 'fails sampled trace-oracle criterion',
                      'scope': 'Fixed challenges and queries; trace-oracle field values only.',
                      'results': results}, sort_keys=True))


if __name__ == '__main__':
    main()
