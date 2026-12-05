"""Check repeated cumulative reviews of the R10 canary count. Run from any directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from z3 import Real, Solver, Sum, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_HASH = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
PERIOD = 2016
LOOKS = 4
SCALE = 10**18
PPB = 10**9
HEADING = '= Hourglass canary counts across repeated reviews'


def check(ok, message):
    if not ok:
        raise ValueError(message)


def binomial_weights(n):
    # P(K=k) = weight[k] / 625**n at the published R10 fixture p=12/625.
    weight = 613**n
    for k in range(n + 1):
        yield weight
        if k < n:
            weight, rem = divmod(weight * (n - k) * 12, (k + 1) * 613)
            check(rem == 0, 'nonintegral binomial recurrence')


def cutoff(n, reciprocal_alpha):
    denominator = 625**n
    mass = 0
    for k, weight in enumerate(binomial_weights(n)):
        if (mass + weight) * reciprocal_alpha > denominator:
            check(mass * reciprocal_alpha <= denominator, 'lower boundary failed')
            return k - 1
        mass += weight
    raise ValueError('cutoff outside count support')


def period_kernel(max_count):
    denominator = 625**PERIOD
    lower, upper = [], []
    for k, weight in enumerate(binomial_weights(PERIOD)):
        lo, rem = divmod(weight * SCALE, denominator)
        lower.append(lo)
        upper.append(lo + int(rem != 0))
        if k == max_count:
            break
    return lower, upper


def first_crossing(cutoffs, kernel):
    # Each period contributes an independent count. The cumulative looks overlap.
    # Keep paths with no previous pass. Counts only increase, so paths above the
    # largest cutoff can never pass. Kernel entries have common denominator SCALE.
    limit = max(cutoffs)
    live = [1] + [0] * limit
    crossed = 0
    for boundary in cutoffs:
        following = [0] * (limit + 1)
        for count, mass in enumerate(live):
            if mass:
                for added in range(limit - count + 1):
                    following[count + added] += mass * kernel[added]
        crossed = crossed * SCALE + sum(following[:boundary + 1])
        live = [0] * (boundary + 1) + following[boundary + 1:]
    return crossed


def crossing_interval(cutoffs):
    lower, upper = period_kernel(max(cutoffs))
    lo = first_crossing(cutoffs, lower)
    hi = first_crossing(cutoffs, upper)
    denominator = SCALE**len(cutoffs)
    check(0 <= lo <= hi <= denominator, 'invalid crossing enclosure')
    return [lo * PPB // denominator, (hi * PPB + denominator - 1) // denominator]


def check_path_accounting():
    # Independent enumeration for a fair coin with two trials per period.
    # At most zero heads after two trials or at most one after four trials passes.
    from itertools import product
    direct = sum(sum(bits[:2]) == 0 or sum(bits) <= 1 for bits in product((0, 1), repeat=4))
    kernel = [SCALE // 4, SCALE // 2, SCALE // 4]
    check(first_crossing([0, 1], kernel) * 16 == direct * SCALE**2, 'first-crossing replay')


def prove_four_look_bound():
    # Atom m records exactly the set of looks that pass. Allow any dependence.
    atoms = [Real(f'probability_{mask}') for mask in range(1 << LOOKS)]
    solver = Solver()
    solver.add(*(value >= 0 for value in atoms), Sum(atoms) == 1)
    for j in range(LOOKS):
        marginal = Sum([value for mask, value in enumerate(atoms) if mask & (1 << j)])
        solver.add(80 * marginal <= 1)
    solver.add(20 * Sum(atoms[1:]) > 1)
    check(solver.check() == unsat, 'four-look error budget failed')


def result():
    check_path_accounting()
    prove_four_look_bound()
    sizes = [PERIOD * j for j in range(1, LOOKS + 1)]
    ordinary = [cutoff(n, 20) for n in sizes]
    allocated = [cutoff(n, 80) for n in sizes]
    check(ordinary[0] == 28, 'Turn 150 R10 fixture did not reproduce')
    check(all(0 <= b <= a for a, b in zip(ordinary, allocated)), 'cutoff ordering')
    ordinary_interval = crossing_interval(ordinary)
    allocated_interval = crossing_interval(allocated)
    check(ordinary_interval[0] > PPB // 20, 'repeated nominal reviews did not exceed 5%')
    check(allocated_interval[1] <= PPB // 20, 'allocated reviews exceeded 5%')
    return {'blocks': sizes, 'one_look_5pct_cutoffs': ordinary,
            'four_look_allocated_cutoffs': allocated, 'nominal_first_pass_ppb': ordinary_interval,
            'allocated_first_pass_ppb': allocated_interval, 'z3_union_above_budget': 'unsat'}


def archive_section(r):
    def bounds(interval):
        return ' to '.join(f'{v // 10000000}.{v % 10000000:07d}%' for v in interval)

    def counts(key):
        return ', '.join(str(k) for k in r[key])

    return '\n'.join([HEADING, '',
        'The R10 replay uses independent block trials with a constant inclusion probability of 1.92%. '
        'This is the published calibration fixture. Turn 150 separately derived the six-confirmation risk threshold under its annual opportunity model.', '',
        'At cumulative reviews after 2,016, 4,032, 6,048 and 8,064 blocks, the largest passing counts at a nominal 5% per review are '
        + counts('one_look_5pct_cutoffs') + ', respectively. Stopping on the first pass gives a probability of '
        + bounds(r['nominal_first_pass_ppb']) + ' at the calibration boundary.', '',
        'Predeclaring those four reviews and spending 1.25% at each gives cutoffs of '
        + counts('four_look_allocated_cutoffs') + '. The probability of at least one pass in the same fixture is '
        + bounds(r['allocated_first_pass_ppb']) + '. Exact integer binomial tails determine the cutoffs. '
        'A first-crossing recurrence encloses the probabilities with outward rounding. Z3 verified that four events with marginal probability at most 1.25% have union probability at most 5%, including when the reviews overlap.', '',
        'This allocation covers one canary statistic across the four specified looks. A joint deployment gate also needs to budget its other statistical tests and specify how pickup and unchecked extension are bounded. '
        'Turn 157 measured pickup of a 4,400-sat, 264-vbyte package at one miner configuration. Turn 159 kept the deployment veto open.'])


def update_archive(section):
    before = DRAFT.read_bytes()
    current = before.decode('utf-8')
    normalized = current.replace('\r\n', '\n')
    if HEADING in normalized:
        check(section in normalized, 'existing review section differs from replay')
        return hashlib.sha256(before).hexdigest()
    newline = '\r\n' if b'\r\n' in before else '\n'
    candidate = before + (newline * 2 + section.replace('\n', newline) + newline).encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
        source = Path(tmp.name)
    try:
        source.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as td:
            pdf = Path(td) / 'archive-check.pdf'
            if shutil.which('typst'):
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)], check=True)
            else:
                import typst
                typst.compile(str(source), output=str(pdf), root=str(ROOT))
            check(pdf.read_bytes().startswith(b'%PDF-'), 'archival render failed')
        shutil.copymode(DRAFT, source)
        check(DRAFT.read_bytes() == before, 'draft changed during render')
        os.replace(source, DRAFT)
    finally:
        source.unlink(missing_ok=True)
    return hashlib.sha256(candidate).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-archive', action='store_true')
    args = parser.parse_args()
    public_digest = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    check(public_digest == PUBLIC_HASH, 'public v0.1 digest mismatch')
    migration = ROOT / 'implementation/formal/migration_destination_binding_z3.py'
    subprocess.run([sys.executable, str(migration)], cwd=ROOT, check=True)
    receipt = result()
    receipt['public_v01_sha256'] = public_digest
    if args.update_archive:
        receipt['archival_source_sha256'] = update_archive(archive_section(receipt))
    print(json.dumps(receipt, indent=2))
    print('PASS migration replay, R10 cutoff, cumulative crossing bounds and four-look allocation')


if __name__ == '__main__':
    main()
