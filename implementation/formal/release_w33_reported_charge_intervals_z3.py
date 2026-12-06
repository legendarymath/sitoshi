"""Check the integer charges implied by the published W3.3 timing summaries.

Run without flags for verification only. --archive also builds the candidate
Typst draft and installs its source after all checks pass. The timing inputs are
transcribed from the Core pod reports. This program does not take CPU samples.
"""
import argparse
import hashlib
import json
import os
import shutil
import stat
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASE = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
PUBLIC_SHA = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
BLOCK_WU = 4_000_000
REFERENCE_CHECKS = 496
OLD_CHARGE = 6721
W33_CHARGE = 7859
PRINT_UNIT = Fraction(1, 100_000)
# Turn, reference for the reported maximum, printed upper bound, reported charge.
ROWS = (
    (1906, '16 cycled', '1.00437', 6750),
    (1906, '595 distinct', '1.00390', 6747),
    (1907, 'worst across both references', '1.01662', 6833),
)
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
    'release_sr1h_scalar_range_prefix_deficits_z3.py': '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
}
MARKER = '// release-w33-reported-charge-intervals-v1'
NOTE = '''// release-w33-reported-charge-intervals-v1
== SLH-DSA verifier work on the Core pod

Turn 1906 timed a working set of 595 distinct SLH-DSA signatures. Eight pinned replays of 20 rounds gave a worst upper bound of 1.00437 against the 16-signature reference and 1.00390 against the distinct-signature reference. Under the W3.3 normalization, those values require 6,750 and 6,747 WU per check, respectively. The 595 records describe the timing experiment. Their signature fields alone exceed the block weight limit.

Turn 1907 tested 508 distinct signatures across 13 layouts in eight pinned replays of 28 rounds. Its largest upper bound was 1.01662, for interleaved Schnorr and distinct SLH-DSA checks scored against the 16-signature reference. That bound requires 6,833 WU per SLH-DSA check. At the old charge of 6,721 WU the panel scored 1.01653 against a limit of 1. At the W3.3 charge of 7,859 WU it scored 0.86934.

The integer-charge check allows each published upper bound to vary by one unit in its last printed decimal place. Throughout each interval, Z3 recovers the same minimum integer charge. The timing evidence covers warm native signature verification on one server. End-to-end block validation and consumer-hardware timings remain separate measurements. At Turn 1909 the council recorded three approvals and an open Red-Team veto.
'''


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check_public_release():
    manifest = RELEASE.with_name('SHA256SUMS.txt').read_text(encoding='utf-8-sig')
    entries = [line.split() for line in manifest.splitlines()]
    listed = [p[0].lower() for p in entries if len(p) == 2 and Path(p[1].lstrip('*')).name == RELEASE.name]
    if listed != [PUBLIC_SHA] or sha(RELEASE.read_bytes()) != PUBLIC_SHA:
        raise ValueError('v0.9 PDF or its manifest entry differs from the archived digest')


def ceil_fraction(value):
    return -(-value.numerator // value.denominator)


def rational(value):
    return z3.RealVal(f'{value.numerator}/{value.denominator}')


def check_row(turn, reference, printed, expected):
    center = Fraction(printed)
    low, high = center - PRINT_UNIT, center + PRINT_UNIT
    # A charge C passes when (B / (1.2 * 496 * C)) * U <= 1.
    scale = Fraction(5 * BLOCK_WU, 6 * REFERENCE_CHECKS)
    bounds = [ceil_fraction(scale * endpoint) for endpoint in (low, high)]
    if bounds != [expected, expected] or not OLD_CHARGE < expected <= W33_CHARGE:
        raise ValueError(f'charge boundary changed for {turn}, {reference}: {bounds}')

    upper = z3.Real('upper')
    charge = z3.Int('charge')
    passes = 5 * BLOCK_WU * upper <= 6 * REFERENCE_CHECKS * charge
    solver = z3.Solver()
    solver.add(upper >= rational(low), upper <= rational(high), charge >= 1)
    if solver.check() != z3.sat:
        raise ValueError('empty rounding interval or charge domain')
    solver.add(z3.Xor(passes, charge >= expected))
    if solver.check() != z3.unsat:
        raise ValueError(f'Z3 did not establish the integer boundary for {turn}, {reference}')
    return {'turn': turn, 'reference': reference, 'printed_upper': printed,
            'upper_interval': [str(low), str(high)], 'minimum_charge_wu': expected,
            'old_charge_shortfall_wu': expected - OLD_CHARGE,
            'w33_margin_wu': W33_CHARGE - expected, 'counterexample': 'unsat'}


def replay_formal_checks():
    # Earlier release wrappers may build or annotate drafts. Replay against a
    # private copy so the active draft can only change through install_note().
    results = {}
    with tempfile.TemporaryDirectory(prefix='sitoshi-formal-') as folder:
        work = Path(folder)
        for name in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT / name, work / name, ignore=shutil.ignore_patterns('__pycache__', 'target'))
        for name, expected in REPLAYS.items():
            script = work / 'implementation/formal' / name
            if sha(script.read_bytes()) != expected:
                raise ValueError(f'formal source differs from Turn 1904: {name}')
            run = subprocess.run([sys.executable, str(script)], cwd=work, capture_output=True, timeout=60)
            output = run.stdout.decode('utf-8', errors='replace')
            if run.returncode or 'PASS' not in output.upper():
                detail = (run.stdout + run.stderr)[-1800:].decode('utf-8', errors='replace')
                raise RuntimeError(f'{name} did not report a passing replay: {detail}')
            results[name] = {'source_sha256': expected, 'stdout_sha256': sha(run.stdout)}
    return results


def install_note():
    original = DRAFT.read_bytes()
    note = NOTE.encode('utf-8')
    count = original.count(MARKER.encode('ascii'))
    if count and (count != 1 or note not in original):
        raise ValueError('existing archival section differs from the verified text')
    candidate = original if count else original + b'\n\n' + note
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        source = Path(handle.name)
    try:
        source.write_bytes(candidate)
        with tempfile.TemporaryDirectory(prefix='sitoshi-w33-build-') as folder:
            pdf = Path(folder) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)], cwd=ROOT, check=True, timeout=90)
            with pdf.open('rb') as stream:
                if stream.read(5) != b'%PDF-':
                    raise ValueError('draft build produced no PDF header')
        check_public_release()
        if DRAFT.read_bytes() != original:
            raise RuntimeError('archival draft changed during compilation')
        if not count:
            source.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(source, DRAFT)
        return sha(candidate)
    finally:
        source.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    check_public_release()
    rows = [check_row(*row) for row in ROWS]
    replays = replay_formal_checks()
    report = {'status': 'PASS', 'inputs': 'published Turn 1906 and 1907 upper bounds',
              'z3_version': z3.get_version_string(), 'charge_checks': rows,
              'formal_replays': replays, 'public_v09_sha256': PUBLIC_SHA}
    if args.archive:
        report['draft_sha256'] = install_note()
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
