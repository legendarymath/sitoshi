"""Exact fixed-relation soundness bounds for a prime-order weighted key check.

Write each fixed point discrepancy as d_i times a generator of order n.
With one nonzero d_i, acceptance requires its coefficient to be zero.
With at least two, select two nonzero discrepancies. Assume the two digest
outputs are independent and uniform conditional on the residual vector and
all remaining coefficients. Fixing the remaining sum makes the second
coefficient an affine permutation of the first at acceptance. If h[x] is
the number of digest preimages of x and M is the digest space size, the
acceptance probability is the inner product of h and its permutation,
divided by M squared. Cauchy-Schwarz bounds it by sum(h[x]**2) / M**2.
The identity permutation attains this bound for two opposite discrepancies.
This argument does not establish independence for either draft transcript.
"""

import json
from fractions import Fraction
from itertools import product

ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
ENCODINGS = ('reduce', 'one_plus_reduce', 'zero_to_one')


def mass_counts(order, bits, encoding):
    """Return the zero-bin count and sum of squared bin counts in constant space."""
    if encoding not in ENCODINGS:
        raise ValueError(encoding)
    modulus = order - 1 if encoding == 'one_plus_reduce' else order
    quotient, remainder = divmod(1 << bits, modulus)
    squares = remainder * (quotient + 1) ** 2 + (modulus - remainder) * quotient ** 2
    zero = quotient + int(remainder > 0)
    if encoding == 'one_plus_reduce':
        return 0, squares
    if encoding == 'zero_to_one':
        one = quotient + int(remainder > 1)
        return 0, squares + 2 * zero * one
    return zero, squares


def enumerate_bins(order, bits, encoding):
    bins = [0] * order
    for digest in range(1 << bits):
        if encoding == 'one_plus_reduce':
            scalar = 1 + digest % (order - 1)
        else:
            scalar = digest % order
            if encoding == 'zero_to_one' and scalar == 0:
                scalar = 1
        bins[scalar] += 1
    return bins


def check_small_fields():
    permutations_checked = 0
    for order, bits, encoding in product((5, 7, 11, 13), (3, 5, 8), ENCODINGS):
        bins = enumerate_bins(order, bits, encoding)
        zero, squares = mass_counts(order, bits, encoding)
        assert sum(bins) == 1 << bits
        assert zero == bins[0]
        assert squares == sum(count * count for count in bins)
        largest = 0
        for scale, offset in product(range(1, order), range(order)):
            accepting = sum(count * bins[(scale * x + offset) % order] for x, count in enumerate(bins))
            assert accepting <= squares
            largest = max(largest, accepting)
            permutations_checked += 1
        assert largest == squares
    return permutations_checked


def main():
    checked = check_small_fields()
    profiles = []
    for bits, encoding in product((256, 512), ENCODINGS):
        size = 1 << bits
        zero, squares = mass_counts(ORDER, bits, encoding)
        single = Fraction(zero, size)
        pair_bound = Fraction(squares, size * size)
        # Compare with a uniform scalar over the full prime-order field.
        relative_excess = ORDER * pair_bound - 1
        assert 0 <= relative_excess < Fraction(1, 1 << 127)
        assert (single == 0) == (encoding != 'reduce')
        profiles.append({'digest_bits': bits, 'encoding': encoding, 'one_nonzero_residual_exact': str(single), 'two_or_more_fixed_nonzero_residuals_upper_bound': str(pair_bound), 'relative_excess_over_uniform_collision_probability': str(relative_excess)})
    print(json.dumps({'status': 'verified', 'small_field_affine_permutations_checked': checked, 'profiles': profiles, 'scope': 'Fixed discrepancies with two conditionally independent digest outputs. Draft encoding, transcript binding, adaptive queries and proof CPU require separate evidence.'}))


if __name__ == '__main__':
    main()
