"""Reconcile the Turn 2047 timing ratios with the SIT-BIP-0002 check charges."""
import argparse
import hashlib
import json
import os
from fractions import Fraction
from pathlib import Path
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
DATASET = ROOT / 'benchmarks/pq_mixed_verify_schedule.json'
DATASET_SHA = '562fa01f1a59d473d9289e3b81391eda137388bf4ef263f41039383e9f8d9f8a'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.1.pdf'
PUBLIC_SHA = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'
REPLAY = ROOT / 'implementation/formal/release_fe1_r654_band_top_allowance_z3.py'
REPLAY_SHA = '929d2a747026aa9d59f4ec6b945c09f7f85d623b51d9d4676340a202ca5c270f'
# Decimal strings printed by the Core pod. They are median paired ratios.
# The proof treats the printed digits exactly. No timing precision is inferred.
PANELS = [
    (1, 'alternating', '1.00703037558648', 18),
    (1, 'shuffled', '1.0053115114549585', 18),
    (8, 'alternating', '1.0059220995411517', 18),
    (8, 'shuffled', '1.0053035120828584', 16),
]
BLOCK_WU = 4_000_000
CHECK_WU = 512 * (1468 + 3256)
ALLOWANCE = Fraction(6 * CHECK_WU, 5 * BLOCK_WU)
TITLE = '= Mixed Falcon and ML-DSA verification on one core'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def check_digest(path, expected):
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    require(actual == expected, f'{path.name} SHA-256 expected {expected}, got {actual}')
    return actual


def replay_formal_results():
    check_digest(REPLAY, REPLAY_SHA)
    run = subprocess.run([sys.executable, '-B', str(REPLAY)], cwd=ROOT,
                         text=True, capture_output=True, timeout=150)
    require(run.returncode == 0, (run.stdout + run.stderr)[-2400:])
    receipts = []
    for line in run.stdout.splitlines():
        try:
            obj = json.loads(line)
        except ValueError:
            continue
        if isinstance(obj, dict) and 'formal_replays' in obj:
            receipts.append(obj)
    require(len(receipts) == 1 and receipts[0].get('status') == 'PASS',
            'Expected one passing formal replay receipt')
    rows = receipts[0]['formal_replays']
    ml = rows['mldsa44']
    require((ml['payments'], ml['transactions'], ml['wire_B'], ml['raw_WU'],
             ml['scenario_WU'], ml['70_or_more_payments']) ==
            (69, 39, 49995, 68553, 3947753, 'unsat'), 'ML-DSA scenario changed')
    sr = rows['sit_bip_0501']
    require((sr['status'], sr['extra_r1cs_rows'], sr['support_disagreement']) ==
            ('PASS', 36, 'unsat'), 'SIT-BIP-0501 support check changed')
    return rows


def rational(x):
    return z3.RealVal(f'{x.numerator}/{x.denominator}')


def calibration(keys, schedule, printed_ratio, rounds_above):
    ratio = Fraction(printed_ratio)
    threshold = ALLOWANCE / ratio
    grouped, ordered = z3.Reals('grouped ordered')
    solver = z3.Solver()
    solver.add(grouped > 0, ordered == rational(ratio) * grouped)
    cap, limit = rational(ALLOWANCE), rational(threshold)
    checks = {}

    def test(name, expected, *conditions):
        solver.push()
        solver.add(*conditions)
        result = solver.check()
        solver.pop()
        require(result == expected, f'{schedule}/{keys} {name} returned {result}')
        checks[name] = str(result)

    test('threshold_disagreement', z3.unsat,
         z3.Xor(grouped <= limit, ordered <= cap))
    test('equality_attainable', z3.sat, grouped == limit, ordered == cap)
    test('same_ratio_below_allowance', z3.sat, grouped <= cap, ordered < cap)
    test('same_ratio_above_allowance', z3.sat, grouped <= cap, ordered > cap)
    return {'checks_per_key': keys, 'schedule': schedule, 'paired_median': printed_ratio,
            'rounds_above_one': rounds_above, 'rounds': 18,
            'largest_grouped_time_in_honest_block_units': str(threshold),
            'minimum_grouped_headroom_percent_of_check_allowance':
                float(100 * (1 - threshold / ALLOWANCE)), 'z3': checks}


def archive_text(rows):
    lines = [TITLE, '',
             'Turn 2047 timed 512 stock Falcon checks and 512 ML-DSA-44 checks on one pinned CPU. Each order used the same signed payments within a key panel. The table gives the median of 18 paired time ratios against grouped verification and the count of rounds in which the tested order took longer.', '',
             '#table(columns: 4, [Checks per key], [Order], [Median ratio], [Rounds slower],']
    for row in rows:
        lines.append('  [{}], [{}], [{:.6f}], [{} of 18],'.format(
            row['checks_per_key'], row['schedule'], float(Fraction(row['paired_median'])),
            row['rounds_above_one']))
    lines.extend([')', '',
        f'At 1,468 WU per Falcon check and 3,256 WU per ML-DSA check, the signature checks account for {CHECK_WU:,} WU. Proportional allocation of the 1.2× block-work budget assigns those checks {float(ALLOWANCE):.7f} honest-block equivalents. Transaction overhead and FE-1 key reconstruction are outside this calculation.', '',
        'For a pair with time ratio q, grouped time can use at most 1/q of that allocation for the other order to fit. At the displayed alternating medians, the required headroom is {:.4f}% with fresh keys and {:.4f}% with eight checks per key. Z3 verified both threshold equalities. Absolute calibration requires a matched honest-block CPU denominator. Individual rounds can differ from the median.'.format(rows[0]['minimum_grouped_headroom_percent_of_check_allowance'], rows[2]['minimum_grouped_headroom_percent_of_check_allowance']), '',
        'FE-1 sign-off history through Turn 2055. Turn 2050 released the G3 conformance gate at 1,625 WU. Turn 2048 cleared the G2 grinding gate at 1,636 WU. The R6.8 decision at 1,636 WU requires G2 and the R6.6 port gate to release in the same run. Turn 2054 timed out before returning that receipt. Turn 2055 used the G3 price for its five conditional weight calculations.', '',
        'Timing provenance: Turn 2047 Core pod output and its SHA-256-pinned dataset. The absolute thresholds are arithmetic results. The complete-verifier SHAKE experiments at Turns 2052 and 2053 ended before timing.', ''])
    return '\n'.join(lines)


def archive(section):
    original = DRAFT.read_bytes()
    existing = original.decode('utf-8')
    if TITLE in existing:
        require(existing.count(TITLE) == 1 and section in existing,
                'Existing archive section differs from verified text')
        return 'already archived'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as temp:
        pdf = Path(temp) / 'draft.pdf'
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
            candidate = Path(out.name)
        try:
            candidate.write_bytes(original.rstrip(b'\r\n') + b'\n\n' + section.encode('utf-8'))
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)],
                           cwd=ROOT, check=True, timeout=120)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Draft compile produced no PDF')
            candidate.chmod(DRAFT.stat().st_mode & 0o777)
            require(DRAFT.read_bytes() == original, 'Archival draft changed during compilation')
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'compiled and archived'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    check_digest(PUBLIC, PUBLIC_SHA)
    check_digest(DATASET, DATASET_SHA)
    dataset = json.loads(DATASET.read_bytes())
    require(isinstance(dataset, (dict, list)) and dataset, 'Empty timing dataset')
    replays = replay_formal_results()
    rows = [calibration(*panel) for panel in PANELS]
    disposition = archive(archive_text(rows)) if args.archive else 'check only'
    print(json.dumps({'status': 'PASS', 'dataset_sha256': DATASET_SHA,
                      'timing_source': 'paired summaries printed at Turn 2047',
                      'timing_rerun': False, 'check_wu': CHECK_WU,
                      'proportional_allowance': str(ALLOWANCE), 'panels': rows,
                      'formal_replays': replays, 'formal_replay_sha256': REPLAY_SHA,
                      'public_v1_1_sha256': PUBLIC_SHA, 'draft': disposition,
                      'z3_version': z3.get_version_string()}, sort_keys=True))


if __name__ == '__main__':
    main()
