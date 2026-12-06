"""Search exact characteristic-two equations for the R9.7 binary carry columns."""
import hashlib
import itertools
import json
import os
import stat
import subprocess
import sys
import tempfile
from collections import Counter
from functools import lru_cache, reduce
from pathlib import Path

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
MARK = '// release-sr1h-balanced-carry-equations-v1'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def wires(k):
    # Each entry is (integer weight, originally on the left). The output low
    # bit and carry bits together encode the entire unsigned column sum.
    m = (k - 1).bit_length()
    return ([(1, True)] * k + [(1 << j, True) for j in range(m)]
            + [(1, False)] + [(2 << j, False) for j in range(m)])


@lru_cache(None)
def subset_histogram(counts, top):
    # Number of distinct literal products at each (integer weight, degree).
    terms = Counter({(0, 0): 1})
    for j, count in enumerate(counts):
        w = 1 << j
        for _ in range(count):
            extra = Counter({(s + w, d + 1): n for (s, d), n in terms.items() if s + w <= top})
            terms.update(extra)
    return tuple((s, d, n) for (s, d), n in terms.items() if d)


def contributes(target, weight, shift):
    gap = target - weight
    return gap >= 0 and (gap & shift) == gap


@lru_cache(None)
def side_cost(counts, shift, top):
    # Bit j of S is the coefficient of t^(2^j) in (1+t)^S over F2.
    # A constant shift contributes binomial(shift,gap) mod 2 by Lucas.
    degrees = Counter()
    for weight, degree, count in subset_histogram(counts, top):
        for j in range(top.bit_length()):
            if contributes(1 << j, weight, shift):
                degrees[degree] += count
    return max(degrees, default=0), sum(n for d, n in degrees.items() if d >= 2)


def choose_split(layout, top):
    weights = tuple(1 << j for j in range(top.bit_length()))
    counts = tuple(sum(w == v for w, _ in layout) for v in weights)
    original = tuple(sum(w == v and left for w, left in layout) for v in weights)
    initial_weight = sum(w for w, left in layout if left)
    modulus = 2 * top

    def evaluate(left, shift):
        right = tuple(c - n for c, n in zip(counts, left))
        # Moving w*x across the equality replaces x by 1-x. The net change
        # in left minus right is the change in total left-side wire weight.
        delta = sum(w * n for w, n in zip(weights, left)) - initial_weight
        other_shift = (shift + delta) % modulus
        dl, nl = side_cost(left, shift, top)
        dr, nr = side_cost(right, other_shift, top)
        return (max(dl, dr), nl + nr), (left, shift, other_shift)

    baseline, split = evaluate(original, 0)
    best = baseline
    for left in itertools.product(*(range(c + 1) for c in counts)):
        for shift in range(modulus):
            rank, candidate = evaluate(left, shift)
            if rank < best:
                best, split = rank, candidate
    return baseline, best, split


def emit(layout, top, split):
    counts, left_shift, right_shift = split
    remaining = list(counts)
    sides = [[], []]
    for i, (weight, original_left) in enumerate(layout):
        j = weight.bit_length() - 1
        now_left = remaining[j] > 0
        if now_left:
            remaining[j] -= 1
        sides[0 if now_left else 1].append((i, now_left != original_left, weight))
    equations = [[] for _ in range(top.bit_length())]
    for side, shift in zip(sides, (left_shift, right_shift)):
        for degree in range(len(side) + 1):
            for subset in itertools.combinations(side, degree):
                weight = sum(w for _, _, w in subset)
                for j, equation in enumerate(equations):
                    if contributes(1 << j, weight, shift):
                        equation.append(tuple((i, flip) for i, flip, _ in subset))
    return equations


def exhaustive(k, m, n, equations):
    # Bit a of each Python integer represents assignment a. Evaluate every
    # emitted product, including complemented and constant literals.
    assignments = 1 << n
    full = (1 << assignments) - 1
    blocks = [1 << i for i in range(n)]
    truth = [(full // ((1 << b) + 1)) << b for b in blocks]
    accepted = full
    for equation in equations:
        residual = 0
        for term in equation:
            value = full
            for i, flip in term:
                value &= truth[i] ^ (full if flip else 0)
            residual ^= value
        accepted &= full ^ residual
    expected = 0
    for inputs in range(1 << k):
        for carry in range(1 << m):
            total = inputs.bit_count() + carry
            assignment = inputs | (carry << k) | (total << (k + m))
            expected |= 1 << assignment
    require(accepted == expected, f'exhaustive integer mismatch at arity {k}')
    return assignments, expected.bit_count()


def certify(k):
    m = (k - 1).bit_length()
    top = 1 << m
    layout = wires(k)
    baseline, best, split = choose_split(layout, top)
    equations = emit(layout, top, split)
    lengths = [len(term) for eq in equations for term in eq]
    require((max(lengths), sum(d >= 2 for d in lengths)) == best, 'cost/emitter mismatch')
    total, accepted = exhaustive(k, m, len(layout), equations)

    inputs = [z3.Bool(f'k{k}_wire{i}') for i in range(len(layout))]
    zero = z3.BitVecVal(0, m + 1)
    left = right = zero
    for bit, (weight, originally_left) in zip(inputs, layout):
        value = z3.If(bit, z3.BitVecVal(weight, m + 1), zero)
        if originally_left:
            left = left + value
        else:
            right = right + value
    # Both original unsigned sums are <= 2^(m+1)-1, so this bit-vector
    # comparison is also integer equality over the entire encoded domain.
    guards = []
    for eq in equations:
        terms = [z3.And(*[z3.Not(inputs[i]) if flip else inputs[i] for i, flip in term])
                 if term else z3.BoolVal(True) for term in eq]
        guards.append(z3.Not(reduce(z3.Xor, terms, z3.BoolVal(False))))
    solver = z3.Solver()
    solver.add(z3.And(*guards) != (left == right))
    answer = solver.check()
    require(answer == z3.unsat, f'arity {k} disagreement query returned {answer}')
    return {'arity': k, 'ordinary_degree': baseline[0], 'balanced_degree': best[0],
            'ordinary_nonlinear_terms': baseline[1], 'balanced_nonlinear_terms': best[1],
            'left_counts_by_weight': split[0], 'left_shift': split[1], 'right_shift': split[2],
            'extra_witness_bits': 0, 'assignments': total, 'accepted': accepted, 'disagreement': str(answer)}


def replay(relative, expected_digest=None, expected_line=None):
    source = ROOT / relative
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    if expected_digest:
        require(digest == expected_digest, f'archived source digest changed for {relative}')
    run = subprocess.run([sys.executable, str(source)], cwd=ROOT, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(run.returncode == 0, f'{relative} failed | {run.stdout[-1800:]}')
    if expected_line:
        require(expected_line in run.stdout, f'R9.7 width replay differed | {run.stdout[-1800:]}')
    return {'path': relative, 'sha256': digest, 'exit': run.returncode}


def archive(rows):
    before = DRAFT.read_bytes()
    section = [MARK, '== Private SHA-512 carry checks in SIT-BIP-0501 R9.7', '',
               'Turn 1743 counted 195,590 witness bits with the inner HMAC digest private. The following experiment rewrites each binary addition column using its existing operand, carry and sum bits. Moving a bit to the other side of the equation complements it and introduces a known offset. Both sides are compared one binary digit at a time.', '',
               '#table(columns: 6, [Operands], [Original degree], [Balanced degree], [Original products], [Balanced products], [Patterns checked],']
    for row in rows:
        values = [row[key] for key in ('arity', 'ordinary_degree', 'balanced_degree', 'ordinary_nonlinear_terms', 'balanced_nonlinear_terms', 'assignments')]
        section.append('  ' + ', '.join(f'[{v}]' for v in values) + ',')
    section.extend([')', '', 'Degree is the largest number of literals in an emitted product. Product counts include each occurrence with two or more literals, before sharing. The search minimizes degree first and product count second across the tested partitions and constant offsets. Exhaustive integer enumeration and Z3 agreed on every column, including the full encoded carry-in range.', '',
                    'The identities apply to Boolean wires in characteristic two. Integrating them into the authenticated HMAC verifier still requires timing the emitted equations, checking a serialized payment proof and charging the complete verification cost under F36.', '// end release-sr1h-balanced-carry-equations-v1'])
    material = ('\n'.join(section) + '\n').encode()
    if MARK.encode() in before:
        require(before.count(MARK.encode()) == 1 and material in before, 'archival section differs from verified results')
        candidate = before
    else:
        candidate = before.rstrip(b'\r\n') + b'\n\n' + material
    with tempfile.TemporaryDirectory() as temp:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            source = Path(handle.name)
        try:
            source.write_bytes(candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(Path(temp) / 'private.pdf')], cwd=ROOT, check=True)
            require(DRAFT.read_bytes() == before, 'archival draft changed during verification')
            if candidate != before:
                os.chmod(source, stat.S_IMODE(DRAFT.stat().st_mode))
                os.replace(source, DRAFT)
        finally:
            source.unlink(missing_ok=True)
    return 'verified existing section' if candidate == before else 'added after private build'


def main():
    rows = [certify(k) for k in range(2, 9)]
    checks = [replay('implementation/formal/release_mldsa44_hint_reference_crossover_z3.py',
                     expected_digest='2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c'),
              replay('specs/drafts/sit_bip_0501_r9_7_fused_carry_hmac_width.py',
                     expected_line='PASS: R9.7 width 195590 <= T1712 212870')]
    result = {'status': 'PASS', 'z3': z3.get_version_string(), 'rows': rows,
              'repository_replays': checks, 'archive': archive(rows),
              'full_native_verifier_ms': None, 'serialized_payment_proof_bytes': None,
              'public_release_requested': False}
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
