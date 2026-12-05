"""Audit the interpretation of the SIT-BIP-0401 R8 daily count."""
import argparse
import hashlib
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
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_HASH = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
R8 = 'specs/drafts/sit_bip_0401_r8_residual_bound.py'
MIGRATION = 'implementation/formal/migration_destination_binding_z3.py'
DISCOVERIES = 144
SHARE = Fraction(1, 20)
MARKER = '// release-hourglass-r8-daily-count-v1'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def replay(path):
    run = subprocess.run([sys.executable, str(ROOT / path)], cwd=ROOT, capture_output=True, text=True, timeout=120)
    require(run.returncode == 0, f'{path} failed\n{run.stderr[-2000:]}\n{run.stdout[-2000:]}')
    decoder = json.JSONDecoder()
    for line, fragment in enumerate(run.stdout.splitlines(keepends=True)):
        if fragment.lstrip().startswith(('{', '[')):
            try:
                record, _ = decoder.raw_decode(''.join(run.stdout.splitlines(keepends=True)[line:]).lstrip())
                return record
            except json.JSONDecodeError:
                continue
    raise RuntimeError(f'{path} produced no readable JSON receipt')


def repository_controls():
    r8 = replay(R8)['z3']
    expected = {
        'mean_depth_above_10_9_at_95pct_lockin': 'unsat',
        'r7_rejected_over_cap_spend_is_standard_on_core28': 'sat',
        'restrict_core28_standard_spend_without_invalid_old_block': 'unsat',
        'restrict_nonstandard_spend_without_invalid_old_block': 'sat',
    }
    require(all(r8.get(key) == value for key, value in expected.items()), 'Turn 130 solver results changed')
    rows = replay(MIGRATION)
    controls = {(r['bind_every_spend'], r['query']): r['result'] for r in rows}
    for bind in (False, True):
        require(controls.get((bind, 'committed_destination')) == 'sat', 'Committed destination failed')
        require(controls.get((bind, 'different_destination')) == ('unsat' if bind else 'sat'), 'Migration binding result changed')
    return {'r8_queries': len(expected), 'migration_controls': len(controls)}


def count_proofs(n, first_above_mean):
    good, old_valid, old_invalid = z3.Ints('enforcing_valid old_valid old_incompatible')
    base = [good >= 0, old_valid >= 0, old_invalid >= 0, good + old_valid + old_invalid == n]
    old = old_valid + old_invalid
    solver = z3.Solver()
    solver.add(*base)
    require(solver.check(old_invalid > old) == z3.unsat, 'Old-miner discoveries must bound incompatible blocks')
    require(solver.check(old == first_above_mean, old_invalid == first_above_mean) == z3.sat, 'Expected an above-mean count in the saturation model')
    return {'incompatible_exceeds_old_count': 'unsat', 'first_integer_above_mean_at_saturation': 'sat'}


def distribution(n, share):
    # Integer mass numerators keep every comparison, including percentile boundaries, exact.
    a, d = share.numerator, share.denominator
    b = d - a
    masses = [math.comb(n, k) * a**k * b**(n-k) for k in range(n + 1)]
    by_step = [1]
    for _ in range(n):
        following = [0] * (len(by_step) + 1)
        for count, mass in enumerate(by_step):
            following[count] += b * mass
            following[count + 1] += a * mass
        by_step = following
    total = d**n
    require(by_step == masses and sum(masses) == total, 'Independent count recurrences disagree')
    mean = Fraction(sum(k * mass for k, mass in enumerate(masses)), total)
    require(mean == n * share, 'Expected count mismatch')
    first = math.floor(mean) + 1
    tail = Fraction(sum(masses[first:]), total)
    require(0 < tail < 1, 'Above-mean event must have positive probability')
    quantiles = {}
    for percent in (95, 99):
        cutoff = Fraction(percent, 100) * total
        cumulative = 0
        for k, mass in enumerate(masses):
            cumulative += mass
            if cumulative >= cutoff:
                require(cumulative - mass < cutoff, 'Nonminimal percentile')
                quantiles[str(percent)] = k
                break
    return mean, first, tail, quantiles


def archival_note(mean, first, tail, quantiles):
    return '\n'.join([
        MARKER,
        '== Hourglass R8 daily block counts',
        f'Turn 130 assumes a 5% non-enforcing hash share. At an average of 144 candidate discoveries per day, its upper bound on the expected incompatible count is {float(mean):.1f} blocks per day. Individual days can exceed that figure.',
        '',
        f'Conditional on exactly {DISCOVERIES} independent discoveries at that fixed share, the chance that old miners find at least {first} blocks is {100 * float(tail):.4f}%. The 95th percentile is {quantiles["95"]} old-miner blocks and the 99th is {quantiles["99"]}. Each percentile is the smallest count whose cumulative probability reaches the stated level.',
        '',
        'These probabilities bound incompatible discoveries from above. Equality requires every old-miner discovery to be incompatible. The calculation takes non-enforcing hash share as an input. Applying it to calendar days also requires a model of how many discoveries occur each day. Turn 130 treats the depth of a reorganization separately.',
    ])


def verify_archive(note, record):
    original = DRAFT.read_bytes()
    current = original.decode('utf-8')
    newline = '\r\n' if '\r\n' in current else '\n'
    entry = note.replace('\n', newline)
    if MARKER in current:
        require(current.count(MARKER) == 1 and entry in current, 'Existing archival entry differs')
        candidate = original
    else:
        candidate = original + (newline * 2 + entry + newline).encode('utf-8')
    # Keep relative Typst imports identical and replace the draft only after successful compilation.
    with tempfile.TemporaryDirectory(prefix='r8-render-') as output:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as source:
            source.write(candidate)
            path = Path(source.name)
        try:
            pdf = Path(output) / 'draft.pdf'
            if shutil.which('typst'):
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(pdf)], check=True, timeout=120)
            else:
                import typst
                pdf.write_bytes(typst.compile(str(path), root=str(ROOT)))
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Archival render failed')
            if record and candidate != original:
                require(DRAFT.read_bytes() == original, 'Draft changed during render. Rerun against the latest text.')
                shutil.copymode(DRAFT, path)
                os.replace(path, DRAFT)
            if record:
                require(DRAFT.read_bytes() == candidate, 'Archived source differs from rendered source')
        finally:
            path.unlink(missing_ok=True)
    return {'source_sha256': hashlib.sha256(candidate).hexdigest(), 'entry_in_draft': entry in DRAFT.read_text(encoding='utf-8').replace('\n', newline)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true', help='Record the checked entry in the archival draft')
    args = parser.parse_args()
    require(hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_HASH, 'Public v0.1 digest mismatch')
    controls = repository_controls()
    mean, first, tail, quantiles = distribution(DISCOVERIES, SHARE)
    proofs = count_proofs(DISCOVERIES, first)
    archive = verify_archive(archival_note(mean, first, tail, quantiles), args.record)
    print(json.dumps({'z3': z3.get_version_string(), 'repository_replays': controls, 'count_proofs': proofs, 'conditional_discoveries': DISCOVERIES, 'non_enforcing_share': str(SHARE), 'expected_old_count': str(mean), 'tail_threshold_inclusive': first, 'old_count_tail_exact': str(tail), 'old_count_tail_percent': round(100 * float(tail), 6), 'old_count_percentiles': quantiles, 'public_v01_sha256': PUBLIC_HASH, 'archive': archive}, indent=2))
    print('PASS R8 and migration replays, exact conditional counts, public digest and archival render')


if __name__ == '__main__':
    main()
