"""Bound the exceptional FE-1 opening under an ideal uniform Falcon challenge.

With s2 = 0 the verification equation fixes s1 coefficient by coefficient.
Every admissible centered challenge is an integer point in a Euclidean ball.
Disjoint unit cubes around those points give an upper bound on their count.
Only the new counting argument uses the uniform-challenge assumption. The
parser ceiling and Turn 1135's nonzero-polynomial bound are deterministic.
"""

import hashlib
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation' / 'formal'
DRAFT = ROOT / 'specs' / 'drafts' / 'SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs' / 'releases' / 'Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
N = 512
Q = 12289
NORM = 34034726
MARK = '// release-fe1-zero-polynomial-challenge-v1'


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay():
    script = FORMAL / 'release_fe1_joint_operand_bound_z3.py'
    run = subprocess.run([sys.executable, str(script)], cwd=ROOT, capture_output=True,
                         text=True, timeout=240)
    if run.returncode:
        raise RuntimeError((run.stdout + '\n' + run.stderr)[-5000:])
    decoder = json.JSONDecoder()
    for offset, char in enumerate(run.stdout):
        if char != '{':
            continue
        try:
            receipt, _ = decoder.raw_decode(run.stdout, offset)
        except ValueError:
            continue
        if isinstance(receipt, dict) and 'formal_replays' in receipt and 'nonzero_s2' in receipt:
            break
    else:
        raise RuntimeError('Missing Turn 1135 machine-readable receipt')
    require(receipt.get('status') == 'PASS', 'Turn 1135 replay failed')
    require(receipt.get('public_v07_sha256') == PUBLIC_SHA, 'Replay release hash mismatch')
    required = {'release_slh128s_complete_fors_floor_z3.py',
                'release_fe1_reference_prefix_induction_z3.py'}
    passed = {Path(row['script']).name for row in receipt['formal_replays']
              if row.get('status') == 'PASS'}
    require(required <= passed, 'Missing external SLH-DSA or original FE-1 replay')
    for branch, ceiling in [('nonzero_s2', 1570), ('zero_s2', 1730)]:
        row = receipt[branch]
        require(row['operand_bound_bytes'] == ceiling and row['larger_wire_query'] == 'unsat',
                'Operand ceiling failed for ' + branch)
    return {name: digest(FORMAL / name) for name in sorted(required | {script.name})}


def coordinate_checks():
    # The norm cap alone puts every accepted coefficient inside the centered interval.
    limit = math.isqrt(NORM)
    half = Q // 2
    require(limit < half, 'Norm does not force a unique centered coefficient')
    challenge, coefficient = z3.Ints('challenge coefficient')
    solver = z3.Solver()
    solver.add(challenge >= -half, challenge <= half,
               coefficient >= -limit, coefficient <= limit,
               (coefficient - challenge) % Q == 0, coefficient != challenge)
    require(solver.check() == z3.unsat, 'Zero s2 did not fix the centered coefficient')

    # Check the rejection sampler model exhaustively for one uniform 16-bit word.
    counts = [0] * Q
    cutoff = (65536 // Q) * Q
    for word in range(cutoff):
        counts[word % Q] += 1
    require(min(counts) == max(counts) == 5, 'Unequal residue multiplicities')
    return {'different_centered_coefficient': 'unsat', 'accepted_words': cutoff,
            'accepted_words_per_residue': counts[0], 'max_abs_coefficient': limit}


def count_upper_bound(dimension, squared_norm):
    # Every unit cube centered at an admissible point is contained within
    # radius sqrt(squared_norm) + sqrt(dimension)/2. Round its squared radius
    # upward. For dimension 2k the ball volume is pi^k * radius^(2k) / k!.
    require(dimension > 0 and dimension % 2 == 0 and squared_norm >= 0, 'Invalid ball')
    product = dimension * squared_norm
    root = math.isqrt(product)
    ceil_root = root + int(root * root < product)
    radius_sq_times_four = 4 * squared_norm + 4 * ceil_root + dimension
    k = dimension // 2
    numerator = (22 * radius_sq_times_four) ** k
    denominator = 28 ** k * math.factorial(k)
    return numerator // denominator


def exact_small_ball(dimension, squared_norm):
    ways = [0] * (squared_norm + 1)
    ways[0] = 1
    limit = math.isqrt(squared_norm)
    for _ in range(dimension):
        following = [0] * len(ways)
        for coordinate in range(-limit, limit + 1):
            cost = coordinate * coordinate
            for used in range(squared_norm - cost + 1):
                following[used + cost] += ways[used]
        ways = following
    return sum(ways)


def challenge_bound():
    controls = 0
    for dimension in (2, 4, 6, 8):
        for squared_norm in (0, 1, 2, 4, 9, 17, 31):
            exact = exact_small_ball(dimension, squared_norm)
            require(exact <= count_upper_bound(dimension, squared_norm), 'Small ball undercount')
            if squared_norm == 1:
                require(exact == 1 + 2 * dimension, 'Enumeration control failed')
            controls += 1
    upper = count_upper_bound(N, NORM)
    total = Q ** N
    require(0 < upper < total, 'Trivial probability estimate')
    bits = (total // upper).bit_length() - 1
    require((upper << bits) <= total < (upper << (bits + 1)), 'Dyadic rounding error')
    return {'per_uniform_challenge_upper_bound': '2^(-%d)' % bits,
            'exponent': bits, 'challenge_space': '12289^512',
            'integer_point_count_upper': str(upper), 'exact_small_ball_controls': controls}


def archive(bits):
    block = f'''{MARK}
== Falcon FE-1 opening size and hash-to-point challenges

Turn 1134 replayed the native opening on two fresh key sets. All 20,887 comparisons agreed. The R3 table replay reported a worst block equivalent to 2,766.042 stock Falcon checks against a budget of 2,767.2. The R3-F candidate still awaits formal Red-Team clearance, an ARM64 price check or an exercised fallback, and Bitcoin Core relay and block replay of the disclosure and reference spend.

Turn 1135 established a 1,570-byte operand ceiling for a nonzero signature polynomial and a 1,730-byte ceiling across both branches. Equality in the integer relaxation alone does not establish a signed message attaining either ceiling.

If the signature polynomial is zero, the centered hash-to-point challenge itself must have squared norm at most 34,034,726. For one ideal uniform challenge in 512 dimensions modulo 12,289, the probability of meeting this necessary condition is at most 2^(-{bits}). The same upper bound covers the event that an accepted operand exceeds 1,570 bytes. The verifier must still accommodate the full 1,730-byte ceiling. This probability concerns one uniform draw. Concrete SHAKE256 security and quantum query costs require separate analysis.

The counting proof encloses a unit cube around each admissible integer point. These cubes have disjoint interiors. Their union fits inside a ball whose radius is the original radius plus half the unit cube's diagonal. The verifier evaluates an upper bound on that volume using integer arithmetic and the inequality pi < 22/7.
'''
    before = DRAFT.read_bytes()
    addition = block.encode('utf-8')
    if MARK.encode() in before:
        require(before.count(MARK.encode()) == 1 and addition in before, 'Archive marker conflict')
        return 'already present'
    candidate = before + b'\n\n' + addition
    with tempfile.TemporaryDirectory() as output:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as file:
            path = Path(file.name)
        try:
            path.write_bytes(candidate)
            shutil.copymode(DRAFT, path)
            pdf = Path(output) / 'draft-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(pdf)],
                           cwd=ROOT, check=True, timeout=180)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Draft compilation missing PDF')
            require(DRAFT.read_bytes() == before, 'Draft changed during compilation')
            os.replace(path, DRAFT)
        finally:
            path.unlink(missing_ok=True)
    return 'updated'


def main():
    require(digest(PUBLIC) == PUBLIC_SHA, 'Public v0.7 checksum mismatch')
    sources = replay()
    coordinates = coordinate_checks()
    bound = challenge_bound()
    result = {'prior_replay_source_sha256': sources, 'coordinate_checks': coordinates,
              'challenge_bound': bound, 'z3_version': z3.get_version_string(),
              'public_v07_sha256': PUBLIC_SHA, 'draft': archive(bound['exponent']),
              'status': 'PASS'}
    print(json.dumps(result, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
