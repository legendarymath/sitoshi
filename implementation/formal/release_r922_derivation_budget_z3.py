"""Audit the R9.22 derivation budget using the paired ratios printed at Turn 1833.

Run without arguments for a read-only evidence replay. --record-draft also
compiles a staged archival update and installs the Typst source after success.
All times in the calculation are expressed in same-host stock checks. No host
timing enters a consensus rule.
"""
import argparse
import hashlib
import json
import os
from fractions import Fraction
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
PUBLIC_SHA = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': (
        '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
        'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': (
        '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
        '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33'),
}
# Median of the paired ratios printed by the Core pod. Dividing the two
# independently reported time medians would discard the trial pairing.
PAIRED = {
    'shared_branch': (0, '1.8224484446316387'),
    'claims_1': (1, '4.749890074809914'),
    'claims_23': (23, '70.77810937215725'),
    'claims_255': (255, '765.2268015434563'),
}
BLOCK_WU = 4_000_000
STOCK_CHECKS = 1024
CHECKS_PER_WU = Fraction(6 * STOCK_CHECKS, 5 * BLOCK_WU)
CLAIM_RAW = 239
CLAIM_SURCHARGE = 1425
BRANCH_CHARGE = 1664
CARRIER_23 = 1_320_469
SECTION = '= Recovery verification under the same-core ML-DSA reference'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def replay():
    records = {}
    for name, (source_hash, output_hash) in REPLAYS.items():
        path = FORMAL / name
        if sha(path.read_bytes()) != source_hash:
            raise ValueError(f'Archived source digest differs for {name}')
        run = subprocess.run([sys.executable, str(path)], cwd=ROOT, stdout=subprocess.PIPE,
                             check=True, timeout=180)
        if sha(run.stdout) != output_hash:
            raise ValueError(f'Archived stdout digest differs for {name}')
        records[name] = {'source_sha256': source_hash, 'stdout_sha256': output_hash}
    return records


def rational(f):
    return z3.RealVal(f'{f.numerator}/{f.denominator}')


def exclude(label, *constraints):
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(*constraints)
    result = solver.check()
    if result != z3.unsat:
        raise ValueError(f'{label} expected unsat, got {result}')


def ceil_fraction(value):
    return -(-value.numerator // value.denominator)


def prove_panel():
    rows = {}
    density = rational(CHECKS_PER_WU)
    for name, (claims, printed) in PAIRED.items():
        # Enclose the printed median to one millionth of a check. This is a
        # rounding interval for a statistic, not an interval for the trials.
        unit = 1_000_000
        lower = Fraction((Fraction(printed) * unit).__floor__(), unit)
        upper = lower + Fraction(1, unit)
        q = z3.Real('paired_checks_' + name)
        observation = [q >= rational(lower), q <= rational(upper)]
        required = ceil_fraction(upper / CHECKS_PER_WU)
        assigned = BRANCH_CHARGE + claims * (CLAIM_RAW + CLAIM_SURCHARGE)
        exclude(name + ' sufficient integer weight', *observation, q > required * density)
        exclude(name + ' minimum integer weight', *observation, q <= (required - 1) * density)
        exclude(name + ' derivation allocation alone', *observation, q <= assigned * density)
        rows[name] = {'claims': claims, 'reported_median_stock_checks': printed,
                      'derivation_allocation_wu': assigned, 'median_equivalent_wu': required}
        if claims == 23:
            # Spend the whole carrier's work allowance once. The 239 raw WU
            # per claim and the frozen surcharges are already in CARRIER_23.
            if CARRIER_23 != 1_280_000 + assigned + 533:
                raise ValueError('The carrier accounting does not reconcile with Turn 1831')
            remaining = (1000 * (CARRIER_23 * CHECKS_PER_WU - upper)).__floor__()
            if remaining <= 0:
                raise ValueError('Expected a positive residual for the standard carrier')
            rest = z3.Real('remaining_stock_checks')
            exclude('23-claim residual covers the printed median', *observation,
                    rest >= 0, rest <= rational(Fraction(remaining, 1000)),
                    q + rest > CARRIER_23 * density)
            exclude('next millicheck exceeds the budget', *observation,
                    q + rational(Fraction(remaining + 1, 1000)) <= CARRIER_23 * density)
            rows[name]['whole_carrier_wu'] = CARRIER_23
            rows[name]['remaining_millichecks_at_median'] = remaining
    return rows


def make_section(rows):
    residual = rows['claims_23']['remaining_millichecks_at_median']
    lines = [SECTION, '',
             'SIT-BIP-0501 R9.22 fixes the claim surcharge at 1,425 WU and the shared BIP-32 branch step at 1,664 WU per envelope. Fixed integers remove the host-dependent validity decision identified in SR1-F52. Red-Team clearance is pending.', '',
             'Turn 1833 timed public derivation and output checks against 1,024 independently keyed stock ML-DSA-44 payments on the same core. Each row below uses the published median of ten paired ratios. At the 1.2 times ML-DSA block-work allowance, one WU buys 1.2 times 1,024 divided by 4,000,000 stock checks. Equivalent weight rounds up to whole WU.', '',
             '#table(columns: 3, [Public derivation workload], [Allocated WU], [Median-equivalent WU],']
    for row in rows.values():
        n = row['claims']
        label = 'Shared branch alone' if n == 0 else f'Branch and {n} ' + ('claim' if n == 1 else 'claims')
        lines.append(f"  [{label}], [{row['derivation_allocation_wu']:,}], [{row['median_equivalent_wu']:,}],")
    lines.extend([')', '',
                  'The allocation includes the shared step and each claim’s 239 raw WU plus its surcharge. The 255-claim row measures derivation work outside the standard 23-claim carrier class.', '',
                  f'The whole 23-claim carrier pays 1,320,469 WU. After its measured median derivation work, the ML-DSA reference leaves {residual // 1000}.{residual % 1000:03d} stock checks for all remaining work, rounded down to a thousandth. An end-to-end receiver measurement must include proof parsing, authentication and the output checks in the same trial. This one-host median leaves worst-case CPU and consumer-host coverage open. The W1 reference across all algorithms requires its own same-host measurements.', '',
                  'For the adopted SLH-DSA-SHA2-128s baseline, Turn 1827 reconstructed four stock payment roots with a 64-byte signature input buffer and 123 refills per 7,856-byte signature. Turn 1834 independently reconstructed four fresh roots and counted 2,124, 2,154, 2,139 and 2,199 SHA-256 compressions. Turn 1832 reported a 7,528-byte live signing-thread stack watermark and 248 bytes of caller state in the displayed Linux samples. Device heap, total signer RAM and physical leakage remain unmeasured by those samples.'])
    return '\n'.join(lines) + '\n'


def record_draft(section):
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    if SECTION in source:
        if source.count(SECTION) != 1 or section not in source.replace('\r\n', '\n'):
            raise ValueError('Existing archival section differs from verified text')
        return {'action': 'already recorded', 'sha256': sha(original)}
    candidate = original + ('\n\n' + section).encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        staged = Path(f.name)
    try:
        staged.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as directory:
            preview = Path(directory) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(preview)],
                           cwd=ROOT, check=True, timeout=180)
            with preview.open('rb') as f:
                if f.read(5) != b'%PDF-':
                    raise ValueError('Typst preview has no PDF header')
        shutil.copymode(DRAFT, staged)
        if DRAFT.read_bytes() != original:
            raise ValueError('Archival source changed while compiling the preview')
        os.replace(staged, DRAFT)
        return {'action': 'recorded in draft', 'sha256': sha(candidate)}
    finally:
        staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record-draft', action='store_true')
    args = parser.parse_args()
    if sha(PUBLIC.read_bytes()) != PUBLIC_SHA:
        raise ValueError('Published v0.9 digest differs from the archived record')
    replays = replay()
    rows = prove_panel()
    archive = record_draft(make_section(rows)) if args.record_draft else None
    print(json.dumps({'status': 'PASS', 'vote': 'WORKING', 'public_v09_sha256': PUBLIC_SHA,
                      'z3_version': z3.get_version_string(), 'archival_edit': archive,
                      'repository_replays': replays, 'derivation_panel': rows,
                      'timing_source': 'Turn 1833 published paired medians on the Core pod',
                      'fresh_timing_trials': 0}, sort_keys=True))


if __name__ == '__main__':
    main()
