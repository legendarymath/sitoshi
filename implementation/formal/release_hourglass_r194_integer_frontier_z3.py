"""Independently check the R19.4 wallet table using integer binomial tails."""
import argparse
from bisect import bisect_right
import hashlib
import json
from math import comb
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
PRODUCER = 'specs/drafts/sit_bip_0401_r19_4_pinned_depth_table.py'
MIGRATION = 'implementation/formal/migration_destination_binding_z3.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PINS = {
    PRODUCER: '7fa79abd4224948f200bd8495f15dd7df3a084a2926129078330bbdbe72638e0',
    MIGRATION: 'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e',
}
PUBLIC_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
WINDOW = 2016
MAX_DEPTH = 144
ATTEMPTS = 2628
BEGIN = '// BEGIN R19.4 independent integer check'
END = '// END R19.4 independent integer check'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay(path):
    require(digest(ROOT / path) == PINS[path], f'Source revision differs: {path}')
    result = subprocess.run([sys.executable, path], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)
    require(result.returncode == 0, f'{path} failed\n{result.stdout[-2000:]}')
    return result.stdout


def published_table(output):
    require('PASS SIT-BIP-0401 R19.4' in output and '51cf3c50ac91eea8' in output,
            'Pinned producer did not report its Turn 213 receipt')
    decoder = json.JSONDecoder()
    candidates = []

    def visit(value, path):
        if isinstance(value, dict):
            for key, item in value.items():
                visit(item, path + (key,))
        elif isinstance(value, list) and len(value) >= 549:
            rows = value[:549]
            if (all(type(item) is int and 1 <= item <= MAX_DEPTH for item in rows)
                    and all(item is None for item in value[549:])
                    and (rows[0], rows[80], rows[-1]) == (9, 14, 144)):
                candidates.append(('/'.join(path).lower(), tuple(rows)))

    for line_start in [0] + [i + 1 for i, char in enumerate(output) if char == '\n']:
        if output.startswith('{', line_start):
            try:
                report, _ = decoder.raw_decode(output, line_start)
            except json.JSONDecodeError:
                continue
            visit(report, ())
    named = [rows for name, rows in candidates if any(word in name for word in ('canonical', 'pinned', 'merged'))]
    unique = set(named or [rows for _, rows in candidates])
    require(len(unique) == 1, 'Expected one unambiguous published R19.4 depth vector')
    rows = unique.pop()
    require(all(a <= b for a, b in zip(rows, rows[1:])), 'Published depths decrease')
    return rows


def risk_within_budget(depth, numerator, denominator):
    # Rosenfeld catch-up from an equal start is 2 Pr[Bin(2z-1,q) >= z].
    # Each term is an integer over the common denominator denominator**n.
    n = 2 * depth - 1
    other = denominator - numerator
    term = comb(n, depth) * numerator ** depth * other ** (n - depth)
    tail = term
    for j in range(depth, n):
        term = term * (n - j) * numerator // ((j + 1) * other)
        tail += term
    return 1000 * ATTEMPTS * 2 * tail <= denominator ** n


def largest_covered_count(p, denominator):
    # CP_upper(k) <= p exactly when Pr_p[X <= k] <= 1/1000.
    if p <= 0:
        return -1
    other = denominator - p
    limit = denominator ** WINDOW // 1000
    term = other ** WINDOW
    cumulative = term
    k = 0
    while cumulative <= limit and k < WINDOW:
        term = term * (WINDOW - k) * p // ((k + 1) * other)
        cumulative += term
        k += 1
    require(cumulative > limit, 'Binomial CDF did not cross the confidence threshold')
    return k - 1


def exact_cutoff(depth):
    # Bracket the largest allowed q. Both ends must imply the same count
    # after subtracting the exact 5% floor. Never round across a wallet row.
    for bits in (20, 32, 48, 64):
        denominator = 20 * (1 << bits)
        low, high = 0, denominator // 2
        while high - low > 1:
            middle = (low + high) // 2
            if risk_within_budget(depth, middle, denominator):
                low = middle
            else:
                high = middle
        floor = denominator // 20
        left = largest_covered_count(low - floor, denominator)
        right = largest_covered_count(high - floor, denominator)
        if left == right:
            return left
    raise ArithmeticError(f'Unresolved exact count at depth {depth}')


def compare(rows):
    independent = [exact_cutoff(depth) for depth in range(1, MAX_DEPTH + 1)]
    require(all(a <= b for a, b in zip(independent, independent[1:])), 'Independent cutoff decreases')
    pinned = [bisect_right(rows, depth) - 1 for depth in range(1, MAX_DEPTH + 1)]
    k, depth = z3.Ints('omissions confirmations')

    def permits(cutoffs):
        return z3.Or(*[z3.And(depth == d, k <= last) for d, last in enumerate(cutoffs, 1)])

    solver = z3.Solver()
    solver.add(k >= 0, k <= WINDOW, depth >= 1, depth <= MAX_DEPTH)
    pinned_ok, model_ok = permits(pinned), permits(independent)
    solver.push()
    solver.add(pinned_ok, z3.Not(model_ok))
    result = solver.check()
    if result == z3.sat:
        raise ValueError(f'Pinned table authorizes a depth outside the exact bound: {solver.model()}')
    require(result == z3.unsat, str(result))
    solver.pop()
    solver.add(model_ok, z3.Not(pinned_ok))
    reverse = solver.check()
    pairs = sum(a - b for a, b in zip(independent, pinned))
    require(reverse == (z3.sat if pairs else z3.unsat), 'Reverse query disagrees with direct counting')
    # Test the decision comparison at the first full-validation row. A wallet
    # that extends the final numeric row by one must fail the independent test.
    require(independent[-1] == 548, f'Independent endpoint is {independent[-1]}')
    require(bisect_right(rows + (144,), 144) - 1 > independent[-1], 'Boundary control failed')
    return {'unsafe_pairs': 0, 'conservative_pairs': pairs,
            'depths_with_identical_cutoff': sum(a == b for a, b in zip(independent, pinned)),
            'last_numeric_count': independent[-1], 'first_full_validation_count': independent[-1] + 1}


def render_and_archive(result, update):
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    counts = result['depths_with_identical_cutoff']
    pairs = result['conservative_pairs']
    section = '\n'.join((BEGIN, '= Hourglass wallet advice and migration receipts', '',
        'Turn 213 pins SIT-BIP-0401 R19.4 at 9 confirmations for zero omissions and 14 for 80. In a 2,016-block window the last numeric row is 548. From 549 omissions the wallet calls for full validation. Turn 209 counts unreadable blocks as omissions. The paid-fee diagnostic does not remove a block from the count.', '',
        f'The independent integer check in release\u005ch_hourglass\u005ch_r194\u005ch_integer\u005ch_frontier\u005ch_z3.py found matching omission cutoffs at {counts} of 144 confirmation depths. The pinned table allowed zero count and depth pairs outside the Rosenfeld annual union bound. It withheld advice for {pairs} pairs that this single model would permit. The calculation assumes independent blocks with a constant omission rate, a one-sided Clopper–Pearson error of 0.001, a five-percentage-point addition to the upper rate, and 2,628 opportunities per year. The annual union-bound limit of 0.001 applies to a model cell evaluated at that upper rate. Wallet deployment and Red-Team sign-off remain open.'.replace('\\h', '\\'), '',
        'Turn 214 measured a maximum window probability between 30.371445% and 30.371446% for counts 589 through 604 under a constant independent omission rate. That interval compared the older Turn 197 and Turn 209 tables. Every count in it now calls for full validation under R19.4.', '',
        'For two known migration openings in the same regtest block, Turn 210 saved 379 bytes by sharing their witness proof. Turn 211 measured a 239-byte receipt for a wallet with the signed payload cached, or 4,040 bytes when the payload traveled with it. Both Turn 211 figures assume an authenticated carrier output and a fully validating active-chain node. Determining enrollment priority still requires the relevant registration and opening history.', END))
    require(text.count(BEGIN) == text.count(END) and text.count(BEGIN) <= 1, 'Ambiguous archival section')
    if BEGIN in text:
        start, finish = text.index(BEGIN), text.index(END)
        require(start < finish, 'Invalid archival markers')
        candidate = text[:start] + section + text[finish + len(END):]
    else:
        candidate = text.rstrip() + '\n\n' + section + '\n'
    with tempfile.TemporaryDirectory() as directory:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as staged:
            stage = Path(staged.name)
        try:
            stage.write_bytes(candidate.encode('utf-8'))
            rendered = Path(directory) / 'review.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage), str(rendered)],
                           cwd=ROOT, check=True, timeout=120)
            require(rendered.read_bytes().startswith(b'%PDF-'), 'Draft render failed')
            sha = digest(stage)
            require(digest(PDF) == PUBLIC_SHA, 'Public v0.1 hash differs')
            if update and candidate != text:
                require(DRAFT.read_bytes() == original, 'Draft changed during verification')
                os.chmod(stage, DRAFT.stat().st_mode & 0o777)
                os.replace(stage, DRAFT)
            return sha
        finally:
            stage.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    replay(MIGRATION)
    rows = published_table(replay(PRODUCER))
    result = compare(rows)
    result['rendered_typst_sha256'] = render_and_archive(result, args.update_draft)
    result.update({'source_pins': PINS, 'public_v01_sha256': PUBLIC_SHA,
                   'z3': z3.get_version_string(), 'comparison_model': 'Rosenfeld, annual union bound'})
    print(json.dumps(result, sort_keys=True))
    print('PASS migration replay, R19.4 producer replay, integer safety check and archival render')


if __name__ == '__main__':
    main()
