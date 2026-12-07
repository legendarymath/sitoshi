"""Exact fixed-statement soundness bounds for candidate BIP84 batch coefficients.

Write each public key difference as d_i G in the prime-order group. This
is a mathematical representation. The verifier never needs a discrete log.
Choose any nonzero d_i before sampling the challenges. Conditional on all
other coefficients, acceptance requires d_i * a_i = c modulo the order.
At most one scalar a_i can satisfy this equation. Its probability is at
most the largest digest preimage count divided by the digest space size.

The bounds below require an independent uniform digest for the chosen
coordinate after conditioning. Repeated inputs need distinct challenge
labels if independence is justified by separate random-oracle calls.
This file does not identify the draft's encoding or prove commitment
binding, transcript independence, or adaptive classical or QROM security.
"""

from collections import Counter
from fractions import Fraction
import json
import subprocess

import sympy as sp
import z3


ORDER = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)
MODES = ('reduce', 'one_plus_reduce', 'zero_to_one')


def prove(label, assumptions, claim):
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(*assumptions, z3.Not(claim))
    result = solver.check()
    if result != z3.unsat:
        raise RuntimeError(f'{label}: {result}')


def check_cancellation():
    run = subprocess.run(['gp', '-fq'], input=f'print(isprime({ORDER}))\n',
                         text=True, capture_output=True, check=True, timeout=60)
    if run.stdout.strip() != '1':
        raise AssertionError('PARI did not certify the subgroup order as prime')
    # Two solutions give d*delta = n*j. Bezout gives inv*d - n*k = 1
    # for every nonzero residue d. This identity certifies n divides delta.
    d, delta, n, inv, j, k = sp.symbols('d delta n inv j k')
    left = delta - n * (inv*j - k*delta)
    right = inv*(d*delta - n*j) - (inv*d - n*k - 1)*delta
    if sp.expand(left - right) != 0:
        raise AssertionError('cancellation certificate failed')
    x, y, multiple = z3.Ints('x y multiple')
    prove('unique canonical scalar', [0 <= x, x < ORDER, 0 <= y, y < ORDER,
          x - y == ORDER * multiple], x == y)


def modulus(order, mode):
    return order - 1 if mode == 'one_plus_reduce' else order


def encode(word, order, mode):
    residue = word % modulus(order, mode)
    if mode == 'one_plus_reduce':
        return 1 + residue
    if mode == 'zero_to_one' and residue == 0:
        return 1
    return residue


def max_bucket(order, bits, mode):
    space = 1 << bits
    m = modulus(order, mode)
    q, r = divmod(space, m)
    def count(residue):
        return q + int(residue < r)
    if mode == 'zero_to_one':
        return count(0) + count(1)
    return count(0)


def check_small_field():
    # Exhaust both the digest map and every nonzero pivot coefficient.
    # Counting all right-hand sides checks tightness in the scalar model.
    prime = 7
    for bits in (3, 4, 5, 8):
        for mode in MODES:
            words = [encode(w, prime, mode) for w in range(1 << bits)]
            for pivot in range(1, prime):
                for other_sum in range(prime):
                    counts = Counter((pivot*a + other_sum) % prime for a in words)
                    if max(counts.values()) != max_bucket(prime, bits, mode):
                        raise AssertionError((bits, mode, pivot, other_sum))


def check_profile(bits, mode):
    space = 1 << bits
    m = modulus(ORDER, mode)
    q, r = divmod(space, m)
    a, j = z3.Ints('residue quotient')
    domain = [0 <= a, a < m]
    word = j*m + a
    in_digest = z3.And(0 <= word, word < space)
    counted = z3.And(j >= 0, z3.Or(j < q, z3.And(j == q, a < r)))
    prove('exact residue multiplicity', domain, in_digest == counted)
    count = q + z3.If(a < r, 1, 0)
    bound = max_bucket(ORDER, bits, mode)
    if mode == 'zero_to_one':
        # Scalar 1 receives both entire buckets. All scalars >= 2 retain
        # their original bucket, while scalar 0 has no preimages.
        prove('unmerged bucket bound', domain + [a >= 2], count <= bound)
        peak_scalar = 1
        peak_count = (q + int(0 < r)) + (q + int(1 < r))
    else:
        prove('ordinary bucket bound', domain, count <= bound)
        peak_scalar = int(mode == 'one_plus_reduce')
        peak_count = q + int(0 < r)
    if peak_count != bound or q*m + r != space:
        raise AssertionError('maximum bucket accounting failed')
    probability = Fraction(bound, space)
    # Largest integer b for which the rigorous ceiling is <= 2**(-b).
    floor_bits = (space // bound).bit_length() - 1
    if not (bound * (1 << floor_bits) <= space < bound * (1 << (floor_bits + 1))):
        raise AssertionError('whole-bit bound failed')
    return {'digest_bits': bits, 'encoding': mode, 'peak_scalar': peak_scalar,
            'max_preimages': str(bound), 'fixed_relation_probability_upper_bound': str(probability),
            'whole_bits_in_fixed_relation_bound': floor_bits}


if __name__ == '__main__':
    check_cancellation()
    check_small_field()
    rows = [check_profile(bits, mode) for bits in (256, 512) for mode in MODES]
    print(json.dumps({'status': 'verified', 'profiles': rows,
                      'scope': 'Fixed residual vector and conditionally uniform pivot digest. Draft conformance and adaptive QROM security remain open.'}))
