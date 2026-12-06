"""Count fixed-sum Winternitz work across heterogeneous payment profiles."""
import argparse
import hashlib
import itertools
import json
import math
import os
from fractions import Fraction
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PAYMENTS = 64
BYTE_BUDGET = 50_000
BLOCK_WU = 4_000_000
NODE_BYTES = 32
DIGEST_BITS = 256
GRIND_BITS = 16
MARK = '// release-0414-mixed-batch-count-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def first_sufficient_steps(dimensions, needed):
    """The number of nonnegative d-tuples of sum at most s is C(s+d,d)."""
    require(dimensions > 0 and needed > 1, 'Invalid counting problem')
    low, high = 0, 1
    while math.comb(high + dimensions, dimensions) < needed:
        high *= 2
    while high - low > 1:
        mid = (low + high) // 2
        if math.comb(mid + dimensions, dimensions) >= needed:
            high = mid
        else:
            low = mid
    return high


def small_exact_checks():
    # Enumerate the entire ball. Also project Cartesian products of small
    # fixed-sum layers with different arities, endpoints and work totals.
    for d in range(1, 5):
        for s in range(7):
            count = sum(sum(v) <= s for v in itertools.product(range(s + 1), repeat=d))
            require(count == math.comb(s + d, d), 'Stars-and-bars mismatch')
            if s:
                require(first_sufficient_steps(d, count) == s, 'Inverse count mismatch')
    profiles = [((2,), 1), ((3, 2), 3), ((2, 3, 1), 4)]
    layers = [[row for row in itertools.product(*(range(cap + 1) for cap in caps))
               if sum(row) == work] for caps, work in profiles]
    projected = set()
    for batch in itertools.product(*layers):
        key = tuple(v for payment in batch for v in payment[:-1])
        require(key not in projected, 'Projection collision')
        projected.add(key)
    d = sum(len(caps) - 1 for caps, _ in profiles)
    s = sum(work for _, work in profiles)
    require(len(projected) == math.prod(map(len, layers)) > 1, 'Empty or duplicate fixture')
    require(len(projected) <= math.comb(s + d, d), 'Fixture exceeds ball')


def excluded(name, *constraints):
    solver = z3.Solver()
    solver.add(*constraints)
    result = solver.check()
    require(result == z3.unsat, f'{name} returned {result}')
    return str(result)


def work_bound():
    # Fix each payment's profile and commitments. Each accepted 256-bit hash
    # maps injectively to its digit vector, hence to the vector of remaining
    # chain lengths. Acceptance >= 2^-16 gives >= 2^240 vectors per payment.
    # Take the Cartesian product of the layers as sets. This counting step
    # needs no independence between observed Bitcoin payments.
    required_bits = PAYMENTS * (DIGEST_BITS - GRIND_BITS)
    needed = 1 << required_bits
    max_openings = BYTE_BUDGET // NODE_BYTES
    d = max_openings - PAYMENTS
    # Delete one coordinate per payment. Its fixed work total and its other
    # coordinates determine the missing value. Pad any shorter projected
    # tuple with zeros for its fixed profile. Projected sum <= original work.
    floor = first_sufficient_steps(d, needed)
    below = math.comb(floor - 1 + d, d)
    at = math.comb(floor + d, d)
    require(below < needed <= at, 'Invalid exact threshold')
    # Independent recurrence checks the adjacent threshold certificate.
    require(at * floor == below * (floor + d), 'Adjacent counts disagree')
    retained, last_a, last_b, target = z3.Ints('retained last_a last_b target')
    k, steps, price = z3.Ints('openings steps integer_price')
    model_price = 6
    lemmas = {
        'dropped_coordinate_unique': excluded('projection', retained + last_a == target,
                                               retained + last_b == target, last_a != last_b),
        'opening_budget': excluded('wire', NODE_BYTES * k <= BYTE_BUDGET, k - PAYMENTS > d),
        'block_at_six_WU': excluded('weight', steps >= floor, model_price * steps <= BLOCK_WU),
    }
    # Derive the least whole-WU price that excludes the batch under this
    # relaxation. Exhibit slack at the previous integer *in the relaxation*.
    first_excluding = BLOCK_WU // floor + 1
    require((first_excluding - 1) * floor <= BLOCK_WU < first_excluding * floor,
            'Invalid integer price boundary')
    lemmas['lower_integer_price_excluded'] = excluded('price threshold',
        price >= 0, price < first_excluding, price * floor > BLOCK_WU)
    ratio = Fraction(BLOCK_WU, floor)
    return {'payments': PAYMENTS, 'opening_budget': max_openings, 'projection_dimensions': d,
            'required_count_log2': required_bits, 'chain_steps_lower_bound': floor,
            'count_below_bit_length': below.bit_length(), 'count_at_bit_length': at.bit_length(),
            'maximum_price_WU_per_step_fraction': str(ratio),
            'first_excluding_whole_WU_per_step': first_excluding,
            'WU_lower_bound_at_six': model_price * floor, 'z3': lemmas}


def formal_replays():
    paths = ('implementation/formal/release_wots_multiproof_byte_limits_z3.py',
             'implementation/formal/release_w10_parallel_prefix_builds_z3.py')
    for rel in paths:
        result = subprocess.run([sys.executable, str(ROOT / rel)], cwd=ROOT,
                                capture_output=True, text=True, timeout=90)
        print(json.dumps({'replay': rel, 'source_sha256': hashlib.sha256((ROOT / rel).read_bytes()).hexdigest(),
                          'exit': result.returncode, 'tail': (result.stdout + result.stderr)[-1200:]}), flush=True)
        result.check_returncode()


def archive(row):
    floor = row['chain_steps_lower_bound']
    text = f'''{MARK}
= Fixed-sum Winternitz payments under simultaneous byte and work budgets

Turn 2213 verified 64 payments per profile against an independent hashlib implementation. Giving the four-bit leading digit an endpoint of 15 reduced each payment from 47,085 to 43,005 chain hashes at 708 signature bytes. Median times on the same RunPod core were 175.044 ms for the original batch, 159.922 ms for the shortened batch and 1.213 ms for ML-DSA-44. The endpoint change requires a fresh key commitment.

For 64 payments, 50,000 bytes can carry at most 1,562 literal 32-byte chain openings before counters, paths or framing. Allow each payment its own opening count, endpoints and fixed verification work. Assume one injective encoding of candidate 256-bit hashes into digit vectors per profile and an accepting fraction of at least one in 65,536 for each payment.

Each payment then has at least 2 to the power 240 accepted vectors. Drop the last remaining-chain length of each payment. The fixed work total recovers it exactly. At most 1,498 coordinates remain across the batch. If the batch takes S chain steps, the sum of these coordinates is at most S, giving at most binomial(S + 1,498, 1,498) possible vectors. The first S for which that count reaches 2 to the power 15,360 is {floor:,}. This gives a necessary work floor even when every byte is available for openings. Attainability would require a separate construction.

At a hypothetical six WU per chain step, verification alone would require at least {row['WU_lower_bound_at_six']:,} WU. The exact break-even price allowed by this lower bound is {row['maximum_price_WU_per_step_fraction']} WU per step. A consensus price still requires hardware measurements. The calculation covers literal openings and fixed-sum profiles with the stated acceptance rate. Succinct proofs and other digest encodings require separate analysis. One-time-key recovery after restoration remains open.
'''
    original = DRAFT.read_bytes()
    decoded = original.decode('utf-8').replace('\r\n', '\n')
    if MARK in decoded:
        require(decoded.count(MARK) == 1 and text in decoded, 'Existing archive section differs')
        return
    newline = '\r\n' if b'\r\n' in original else '\n'
    addition = ('\n\n' + text).replace('\n', newline).encode('utf-8')
    fd, filename = tempfile.mkstemp(dir=DRAFT.parent, prefix='release-0414-', suffix='.typ')
    candidate = Path(filename)
    try:
        with os.fdopen(fd, 'wb') as stream:
            stream.write(original + addition)
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                            str(Path(tmp) / 'preview.pdf')], cwd=ROOT, check=True, timeout=90)
        shutil.copymode(DRAFT, candidate)
        require(DRAFT.read_bytes() == original, 'Archival draft changed during preview')
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    small_exact_checks()
    row = work_bound()
    print(json.dumps(row, sort_keys=True), flush=True)
    formal_replays()
    if args.update_draft:
        archive(row)
    print('PASS: mixed-profile work bound, exact counting controls and both formal replays')


if __name__ == '__main__':
    main()
