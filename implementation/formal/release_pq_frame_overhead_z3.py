"""Reconstruct Turn 938 frames and prove their uniform per-input overhead limits."""
import json

import oqs
import z3


BUDGET = 8192
# Turn 938 receipt: serialized frame width, checks admitted, unused bytes.
RECEIPT = {
    'ML-DSA-44': (3739, 2, 714),
    'Falcon-padded-512': (1570, 5, 342),
    'SQIsign-p324-3': (286, 28, 184),
}


def compact_size(value):
    if value < 253:
        return bytes([value])
    for prefix, width in ((253, 2), (254, 4), (255, 8)):
        if value < 1 << (8 * width):
            return bytes([prefix]) + value.to_bytes(width, 'little')
    raise ValueError('length exceeds CompactSize range')


def fresh_frame_size(algorithm):
    message = b'Sitoshi release editor / full disclosure / ' + algorithm.encode('ascii')
    with oqs.Signature(algorithm) as signer:
        public_key = signer.generate_keypair()
        signature = signer.sign(message)
    with oqs.Signature(algorithm) as verifier:
        if not verifier.verify(message, signature, public_key):
            raise ValueError(f'{algorithm} failed fresh-signature verification')
    frame = compact_size(2) + compact_size(len(public_key)) + public_key
    frame += compact_size(len(signature)) + signature
    return len(frame)


def check_overhead(algorithm, receipt):
    expected_width, count, slack = receipt
    width = fresh_frame_size(algorithm)
    if width != expected_width or divmod(BUDGET, width) != (count, slack):
        raise ValueError(f'{algorithm} framing differs from Turn 938')

    # h is the complete extra serialized byte cost on EACH input. Shared
    # transaction overhead must be budgeted separately by the caller.
    limit = slack // count
    overhead = z3.Int('extra_bytes_per_input')
    solver = z3.Solver()
    solver.add(overhead >= 0)
    solver.add(z3.Xor(count * (width + overhead) <= BUDGET, overhead <= limit))
    if solver.check() != z3.unsat:
        raise AssertionError(f'{algorithm} overhead equivalence did not prove')
    last_count = BUDGET // (width + limit)
    next_count = BUDGET // (width + limit + 1)
    if last_count != count or next_count >= count:
        raise AssertionError(f'{algorithm} boundary failed integer replay')
    return {
        'verified_frame_bytes': width,
        'turn_938_count': count,
        'turn_938_unused_bytes': slack,
        'largest_uniform_extra_bytes_preserving_count': limit,
        'count_at_one_more_byte_per_input': next_count,
        'counterexample_to_exact_limit': 'unsat',
    }


if __name__ == '__main__':
    results = {name: check_overhead(name, row) for name, row in RECEIPT.items()}
    print(json.dumps({'budget_bytes': BUDGET, 'schemes': results}, sort_keys=True))
