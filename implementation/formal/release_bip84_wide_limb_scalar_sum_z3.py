"""Run from the repository root. Pass --archive to compile and install the draft note."""
import argparse
import hashlib
import json
import random
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import z3


ROOT = Path(__file__).resolve().parents[2]
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
FIELD = (1 << 64) - (1 << 32) + 1  # Goldilocks prime
PANELS = (1, 16, 64, 256)
MARKER = '// release-bip84-wide-limb-scalar-sum-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digits(value, count, base):
    result = []
    for _ in range(count):
        value, limb = divmod(value, base)
        result.append(limb)
    require(value == 0, 'insufficient limbs')
    return result


def bounds(pairs, width):
    base = 1 << width
    count = (ORDER.bit_length() + width - 1) // width
    last = base - 1
    left = pairs * count * last ** 2
    right = count * last ** 2  # Any quotient-times-order column has at most count terms.
    low = -(count * last + 1)
    high = pairs * count * last
    smallest = -right - last + low - base * high
    largest = left + high - base * low
    return base, count, left, right, low, high, smallest, largest


def fits(pairs, width):
    *_, smallest, largest = bounds(pairs, width)
    return -FIELD < smallest and largest < FIELD


def exclude(name, clauses):
    solver = z3.SolverFor('QF_LIA')
    solver.set(timeout=30000)
    solver.add(*clauses)
    result = solver.check()
    require(result == z3.unsat, f'{name}: {result}')


def prove_columns(pairs, width):
    base, _, lmax, mmax, low, high, _, _ = bounds(pairs, width)
    left, multiple, rem, incoming, outgoing, wraps = z3.Ints('left multiple rem incoming outgoing wraps')
    inputs = [left >= 0, left <= lmax, multiple >= 0, multiple <= mmax,
              rem >= 0, rem < base, incoming >= low, incoming <= high]
    residual = left - multiple - rem + incoming - base * outgoing
    exclude('honest integral carry closure', inputs + [residual == 0,
            z3.Or(outgoing < low, outgoing > high)])
    exclude('field equality lifts to integer equality', inputs + [outgoing >= low,
            outgoing <= high, residual == FIELD * wraps, wraps != 0])


def inverse_evaluation_matrix(size):
    # Rows of the inverse recover coefficients from evaluations at 0,...,size-1.
    forward = [[pow(point, degree, FIELD) for degree in range(size)] for point in range(size)]
    rows = [row + [int(i == j) for j in range(size)] for i, row in enumerate(forward)]
    for col in range(size):
        pivot = next(i for i in range(col, size) if rows[i][col])
        rows[col], rows[pivot] = rows[pivot], rows[col]
        scale = pow(rows[col][col], -1, FIELD)
        rows[col] = [v * scale % FIELD for v in rows[col]]
        for i in range(size):
            if i != col:
                factor = rows[i][col]
                rows[i] = [(a - factor * b) % FIELD for a, b in zip(rows[i], rows[col])]
    inverse = [row[size:] for row in rows]
    for i, row in enumerate(inverse):
        for j in range(size):
            require(sum(row[k] * forward[k][j] for k in range(size)) % FIELD == int(i == j),
                    'interpolation basis identity')
    return inverse


def evaluate(limbs, point):
    total = 0
    for limb in reversed(limbs):
        total = (total * point + limb) % FIELD
    return total


def field_columns(terms, width):
    base, count, *_ = bounds(len(terms), width)
    limbs = [(digits(a, count, base), digits(b, count, base)) for a, b in terms]
    size = 2 * count - 1
    inverse = inverse_evaluation_matrix(size)
    values = []
    products = 0
    for point in range(size):
        total = 0
        for a, b in limbs:
            total += evaluate(a, point) * evaluate(b, point)
            products += 1
        values.append(total % FIELD)
    recovered = [sum(a * b for a, b in zip(row, values)) % FIELD for row in inverse]
    independent = [0] * size
    for a, b in limbs:
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                independent[i + j] += x * y
    require(recovered == independent, 'field interpolation differs from exact integer convolution')
    return recovered, products


def residual_columns(columns, pairs, width, quotient, remainder):
    base, count, *_ = bounds(pairs, width)
    qmax = pairs * (ORDER - 1) ** 2 // ORDER
    require(0 <= quotient <= qmax and 0 <= remainder < ORDER, 'noncanonical quotient or remainder')
    q = digits(quotient, (qmax.bit_length() + width - 1) // width, base)
    modulus = digits(ORDER, count, base)
    r = digits(remainder, count, base)
    residual = list(columns) + [0] * max(0, len(q) + count - 1 - len(columns))
    for i, limb in enumerate(q):
        for j, fixed in enumerate(modulus):
            residual[i + j] -= limb * fixed
    for i, limb in enumerate(r):
        residual[i] -= limb
    return residual


def accepts(residual, carries, pairs, width):
    base, _, _, _, low, high, _, _ = bounds(pairs, width)
    return (len(carries) == len(residual) + 1 and carries[0] == carries[-1] == 0
            and all(low <= c <= high for c in carries)
            and all((v + carries[i] - base * carries[i + 1]) % FIELD == 0
                    for i, v in enumerate(residual)))


def exercise(terms, width):
    pairs = len(terms)
    columns, products = field_columns(terms, width)
    exact = sum(a * b for a, b in terms)
    quotient, remainder = divmod(exact, ORDER)
    residual = residual_columns(columns, pairs, width, quotient, remainder)
    carries = [0]
    for v in residual:
        carry, unused = divmod(v + carries[-1], 1 << width)
        require(unused == 0, 'honest column fails divisibility')
        carries.append(carry)
    require(accepts(residual, carries, pairs, width), 'honest relation rejected')
    changed = residual_columns(columns, pairs, width, quotient, (remainder + 1) % ORDER)
    require(not accepts(changed, carries, pairs, width), 'changed remainder accepted')
    bad = carries.copy()
    bad[1] += 1
    require(not accepts(residual, bad, pairs, width), 'changed carry accepted')
    bad[1] = carries[1] + FIELD
    require(not accepts(residual, bad, pairs, width), 'out-of-range field alias accepted')
    return products


def panel(pairs):
    width = max(w for w in range(16, 33) if fits(pairs, w))
    rng = random.Random(0xB184 + pairs)
    fixtures = [[(rng.randrange(ORDER), rng.randrange(ORDER)) for _ in range(pairs)],
                [(ORDER - 1, ORDER - 1)] * pairs, [(0, ORDER - 1)] * pairs]
    counts = []
    for w in (16, width):
        prove_columns(pairs, w)
        measured = {exercise(fixture, w) for fixture in fixtures}
        require(len(measured) == 1, 'data-dependent product count')
        counts.append(measured.pop())
    require(counts[0] == 31 * pairs and counts[1] < counts[0], 'baseline or improvement check')
    return {'pairs': pairs, 'width_bits': width, 'baseline_products': counts[0],
            'wide_products': counts[1], 'saved_products': counts[0] - counts[1]}


def replay_reference():
    # Older release scripts can compile or annotate a draft. Replay in a disposable tree.
    with tempfile.TemporaryDirectory(prefix='sitoshi-scalar-replay-') as scratch:
        root = Path(scratch)
        for name in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT / name, root / name, ignore=shutil.ignore_patterns('__pycache__'))
        ref = root / 'implementation/formal/release_bip84_scalar_product_evaluations_z3.py'
        run = subprocess.run([sys.executable, str(ref)], cwd=root, capture_output=True,
                             text=True, timeout=1200)
        require(run.returncode == 0, 'T2737 replay failed: ' + (run.stderr or run.stdout)[-1800:])
        for line in run.stdout.splitlines():
            try:
                report = json.loads(line)
            except ValueError:
                continue
            if isinstance(report, dict) and report.get('status') == 'verified' and 'T2709_replay' in report:
                break
        else:
            raise ValueError('T2737 did not emit its verified evidence record')
        ring = report['ml_dsa_44_ring']
        require(ring['ring_degree'] == ring['roots_checked_per_panel'] == 256 and
                set(ring['panels']) == {'dense', 'wrap'}, 'ML-DSA replay mismatch')
        require(report['T2709_replay']['compact_serialized_B'] == 4627476 and
                report['T2709_replay']['one_item_WU'] == 4627481, 'master proof replay mismatch')
        require([(p['pairs'], p['evaluation_products']) for p in report['scalar_panels']] ==
                [(m, 31 * m) for m in PANELS], 'T2737 scalar replay mismatch')
        return {'ml_dsa_ring': ring, 'master_proof': report['T2709_replay']}


def release_manifest():
    folder = ROOT / 'specs/releases'
    manifest = (folder / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig')
    checked = {}
    for pdf in sorted(folder.glob('Sitoshi-PQ-BTC-v*.pdf')):
        lines = [line for line in manifest.splitlines() if pdf.name in line]
        require(len(lines) == 1, f'missing or duplicate manifest entry for {pdf.name}')
        expected = re.findall(r'(?i)(?<![0-9a-f])[0-9a-f]{64}(?![0-9a-f])', lines[0])
        actual = hashlib.sha256(pdf.read_bytes()).hexdigest()
        require(len(expected) == 1 and expected[0].lower() == actual, f'hash mismatch for {pdf.name}')
        checked[pdf.name] = actual
    expected_names = set(re.findall(r'Sitoshi-PQ-BTC-v[0-9.]+\.pdf', manifest))
    require(set(checked) == expected_names and len(checked) >= 13 and
            'Sitoshi-PQ-BTC-v1.3.pdf' in checked, 'incomplete release archive')
    return checked


def archive(results):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = draft.read_bytes()
    rows = '\n'.join(f"  [{r['pairs']}], [{r['width_bits']}], [{r['baseline_products']}], [{r['wide_products']}]," for r in results)
    note = (MARKER + '\n== Wider limbs in the BIP84 recovery scalar check\n\n'
            'The recovery experiment sums products of Bitcoin scalars and public challenge weights. '
            'The table counts pointwise field multiplications with both operands supplied to the circuit. '
            'Each comparison uses the same operands at both widths.\n\n'
            '#table(columns: 4, [Scalar pairs], [Limb bits], [Products at 16 bits], [Products at tested width],\n'
            + rows + '\n)\n\n'
            'Z3 checked carry closure and excluded a nonzero field wrap in every column under the stated '
            'limb and carry ranges. The verifier must enforce those ranges, canonical scalar inputs, '
            'a canonical remainder, and zero carries at both ends. The counts exclude interpolation, '
            'linear forms, range checks, and the cost of enforcing the recovery transcript. '
            'Proof bytes, end-to-end verification time, and adaptive soundness remain open.\n\n'
            'The reference replay also checked the dense and wraparound ML-DSA ring controls. '
            'It reproduced the 4,627,476-byte master-HMAC proof, which occupies 4,627,481 WU '
            'as one witness item before transaction framing. This experiment measures a separate scalar kernel.\n')
    additions = note.encode('utf-8')
    if MARKER.encode() in before:
        require(before.count(additions) == 1 and before.count(MARKER.encode()) == 1,
                'existing archival note differs from the verified result')
        return 'verified note already present'
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as tmp:
        candidate = Path(tmp.name)
        tmp.write(before + b'\n\n' + additions)
    try:
        with tempfile.TemporaryDirectory() as output:
            pdf = Path(output) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)],
                           cwd=ROOT, check=True, timeout=240)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'draft compile produced no PDF')
        require(draft.read_bytes() == before, 'draft changed during compile; rerun against current draft')
        shutil.copymode(draft, candidate)
        candidate.replace(draft)
    finally:
        candidate.unlink(missing_ok=True)
    return 'archived after draft compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    results = [panel(m) for m in PANELS]
    controls = replay_reference()
    hashes = release_manifest()
    disposition = archive(results) if args.archive else 'verification only'
    print(json.dumps({'status': 'verified', 'field': FIELD, 'panels': results, 'controls': controls,
                      'public_pdf_hashes_checked': len(hashes), 'draft': disposition,
                      'scope': 'Pointwise product counts in the scalar arithmetic kernel. Full proof costs unmeasured.'}))


if __name__ == '__main__':
    main()
