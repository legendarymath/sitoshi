"""Independently check the Hourglass canary cutoff and migration opening scope.

The default run is read-only. --archive records the results after a successful
Typst build. No public PDF or release manifest is written by this script.
"""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from decimal import Decimal, localcontext
from pathlib import Path

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_HASH = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
WINDOW = 2016
LIMIT = 28
# Turn 139 reports h* rounded to four decimal places. Reproduce the integer
# cutoff at that printed value, without claiming to reproduce its derivation.
PRINTED_GATE = Decimal('0.0192')
ALPHA = Decimal('0.05')
MARKER = '// release-observation-coverage-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check_result(results, name, expected, *conditions):
    solver = z3.Solver()
    solver.add(*conditions)
    actual = solver.check()
    require(actual == expected, f'{name}: expected {expected}, got {actual}')
    results[name] = str(actual)


def binomial_cdf(k, n, p):
    if p == 1:
        return Decimal(int(k >= n))
    mass = (1 - p) ** n
    total = mass
    for j in range(k):
        mass = mass * (n - j) * p / ((j + 1) * (1 - p))
        total += mass
    return total


def upper_endpoint(k):
    # One-sided 95% Clopper-Pearson endpoint. Keep the bracket rather than
    # deciding a release boundary by comparing rounded confidence limits.
    lo, hi = Decimal(0), Decimal(1)
    for _ in range(90):
        mid = (lo + hi) / 2
        if binomial_cdf(k, WINDOW, mid) > ALPHA:
            lo = mid
        else:
            hi = mid
    return lo, hi


def gate_replay():
    with localcontext() as ctx:
        ctx.prec = 65
        at_limit = binomial_cdf(LIMIT, WINDOW, PRINTED_GATE)
        at_next = binomial_cdf(LIMIT + 1, WINDOW, PRINTED_GATE)
        require(at_limit < ALPHA < at_next, 'printed gate does not reproduce the cutoff')
        lo, hi = upper_endpoint(LIMIT)
        next_lo, _ = upper_endpoint(LIMIT + 1)
        require(hi < PRINTED_GATE < next_lo, 'inverted confidence limits disagree')
        require(binomial_cdf(LIMIT, WINDOW, lo) >= ALPHA >= binomial_cdf(LIMIT, WINDOW, hi), 'invalid endpoint bracket')
        def pct(value):
            return format(100 * value, '.6f')
        return {
            'window': WINDOW, 'largest_passing_count_at_printed_gate': LIMIT,
            'printed_gate_fraction': str(PRINTED_GATE),
            'cdf_28_at_printed_gate': format(at_limit, '.10f'),
            'cdf_29_at_printed_gate': format(at_next, '.10f'),
            'upper_inclusion_percent_at_28': pct(hi),
            'upper_old_hash_percent_if_pickup_at_least_one_fifth': pct(min(Decimal(1), 5 * hi)),
        }


def canary_checks():
    h, pickup, q, upper, floor = z3.Reals('old_share pickup inclusion upper pickup_floor')
    law = z3.And(h >= 0, h <= 1, pickup >= 0, pickup <= 1, q == h * pickup)
    one_percent = z3.RealVal('1/100')
    five_percent = z3.RealVal('1/20')
    fifth = z3.RealVal('1/5')
    results = {}
    # Only old-template miners can include a qualifying canary in this model.
    # Pickup is conditional on an old-template discovery and includes actual
    # availability, selection and observation of a qualifying inclusion.
    check_result(results, 'full_pickup_population', z3.sat, law, h == one_percent, pickup == 1, q == one_percent)
    check_result(results, 'partial_pickup_population', z3.sat, law, h == five_percent, pickup == fifth, q == one_percent)
    check_result(results, 'inclusion_share_can_understate_old_share', z3.sat, law, pickup > 0, q < h)
    check_result(results, 'full_pickup_identifies_share', z3.unsat, law, pickup == 1, q != h)
    check_result(results, 'pickup_floor_transfers_upper_bound', z3.unsat, law, floor > 0, floor <= pickup, q <= upper, h * floor > upper)
    check_result(results, 'no_pickup_allows_all_old_templates', z3.sat, law, q == 0, pickup == 0, h == 1)
    return results


def migration_checks():
    # Turn 141 fixture order: early A, early repeat A, early B, late B.
    # Each record represents a valid signed opening bound to its carrier on
    # the active chain. The verifier only learns its key when supplied with
    # the opening. Cryptographic checks are assumptions of this abstraction.
    opened = z3.Bools('opened_A opened_repeat_A opened_B opened_late_B')
    deadline = 100  # Relative fixture heights, independent of regtest heights.
    records = [('A', deadline), ('A', deadline), ('B', deadline), ('B', deadline + 1)]

    def seen(key, flags):
        return z3.Or(*[flag for (candidate, height), flag in zip(records, flags)
                       if candidate == key and height <= deadline])

    a, b = seen('A', opened), seen('B', opened)
    all_supplied = [z3.BoolVal(True) for _ in records]
    results = {}
    check_result(results, 'visible_singleton_with_second_timely_approval', z3.sat,
                 opened[0], opened[1], z3.Not(opened[2]), opened[3], a, z3.Not(b), seen('B', all_supplied))
    check_result(results, 'opening_early_rival_preserves_singleton', z3.unsat,
                 opened[0], opened[2], z3.Not(z3.And(a, b)))
    check_result(results, 'late_opening_changes_eligible_key_set', z3.unsat,
                 z3.Or(*[seen(key, opened[:3] + [True]) != seen(key, opened[:3] + [False]) for key in ('A', 'B')]))
    check_result(results, 'complete_early_openings_miss_eligible_key', z3.unsat,
                 *opened[:3], z3.Or(a != seen('A', all_supplied), b != seen('B', all_supplied)))
    return results


def verify_public():
    require(sha(PUBLIC.read_bytes()) == PUBLIC_HASH, 'public v0.1 digest mismatch')
    manifest = (PUBLIC.parent / 'SHA256SUMS.txt').read_text().splitlines()
    for line in manifest:
        parts = line.split(maxsplit=1)
        if len(parts) == 2 and parts[0].lower() == PUBLIC_HASH and Path(parts[1].strip().lstrip('*')).name == PUBLIC.name:
            return
    raise RuntimeError('v0.1 filename and digest missing from the manifest')


def archive_section(gate):
    return f'''{MARKER}
== What an observed canary or migration opening establishes

Hourglass R10 (Turn 139) counts qualifying inclusions over {WINDOW:,} blocks. At its reported threshold of 0.0192, an independent binomial inversion accepts {LIMIT} inclusions and rejects {LIMIT + 1}. With {LIMIT} inclusions, the one-sided 95% upper confidence limit on the per-block inclusion probability is {gate['upper_inclusion_percent_at_28']}%.

This interval assumes independent discoveries and a stable inclusion probability. Suppose only miners running old template software can include the canary. Its inclusion probability then equals their hash share multiplied by their conditional probability of including a qualifying canary. A 1% share with full pickup and a 5% share with one-fifth pickup give the same count distribution. If independent evidence establishes pickup of at least one fifth throughout the window under this model, the corresponding upper confidence limit on old-template hash share is {gate['upper_old_hash_percent_if_pickup_at_least_one_fifth']}%. The fixture supplies no empirical pickup floor. Parent validation after activation remains a separate deployment question.

For two-phase migration, Turn 141 verified three timely carriers and one late carrier on one active regtest chain. Its carriers were 165 vB each. The displayed timely inclusion proofs were 183 bytes and the late proof was 151 bytes. In the formal replay, the wallet can receive two timely approvals of key A and a late opening of key B while a timely approval of B remains unopened. Supplying that timely opening changes the wallet's result from one eligible key to two. The model assumes authenticated openings and active-chain inclusion. It proves no owner's identity from a receipt count.

Both proposals remain under review. The Hourglass deployment veto remains open.
'''


def render_and_record(section):
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    newline = '\r\n' if b'\r\n' in original else '\n'
    addition = section.replace('\n', newline).encode('utf-8')
    if MARKER in source:
        require(source.count(MARKER) == 1 and addition in original, 'existing archival entry differs')
        updated = original
    else:
        updated = original + (newline * 2).encode() + addition
    # Keep relative includes and fonts rooted at the same locations as the draft.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.coverage-', suffix='.typ', delete=False) as stream:
        candidate = Path(stream.name)
    try:
        candidate.write_bytes(updated)
        with tempfile.TemporaryDirectory() as directory:
            pdf = Path(directory) / 'archive-check.pdf'
            executable = shutil.which('typst')
            if executable:
                subprocess.run([executable, 'compile', '--root', str(ROOT), str(candidate), str(pdf)], check=True)
            else:
                import typst
                typst.compile(str(candidate), output=str(pdf), root=str(ROOT))
            require(pdf.read_bytes().startswith(b'%PDF-'), 'archival render has no PDF header')
        require(DRAFT.read_bytes() == original, 'archival draft changed during render')
        if updated != original:
            shutil.copymode(DRAFT, candidate)
            os.replace(candidate, DRAFT)
        return sha(updated)
    finally:
        if candidate.exists():
            candidate.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    gate = gate_replay()
    receipt = {'r10_independent_cutoff_replay': gate, 'canary_z3': canary_checks(),
               'migration_z3': migration_checks(), 'z3_version': z3.get_version_string(),
               'source_sha256': sha(Path(__file__).read_bytes())}
    verify_public()
    receipt['public_v01_sha256'] = PUBLIC_HASH
    if args.archive:
        receipt['rendered_archive_sha256'] = render_and_record(archive_section(gate))
    print(json.dumps(receipt, indent=2, sort_keys=True))
    print('PASS R10 cutoff replay, conditional pickup bound, migration opening scope and public digest')


if __name__ == '__main__':
    main()
