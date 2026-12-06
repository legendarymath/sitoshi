"""Replay the archived work proof and check SR-1 plus loaded signature verification."""
import argparse
import hashlib
import json
import os
from fractions import Fraction as F
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.1.pdf'
PUBLIC_HASH = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'
WEIGHT = 4_000_000
LIMIT = F(6, 5)
CARRIER_WEIGHT = 2_563_861
CARRIER_WORK = F(768, 1000)
HONEST = {'Falcon': 2306, 'ML': 1024, 'SLH': 496}
HEADING = '= SR-1 with signature verification under sibling-thread load (Turn 2112)'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def multiplier(k):
    return 1 + F(21, 20) * (k - 1)


def price(scheme, k):
    value = WEIGHT * multiplier(k) / (LIMIT * HONEST[scheme])
    return -(-value.numerator // value.denominator)


def printed_prices():
    # Printed k values, their decimal precision, and independently printed prices.
    # The SLH value in the Python gate came from its archived M2 sample.
    rows = {
        'native_0': {'ML': ('1.0943183', 3578), 'SLH': ('1.1689751', 7913)},
        'native_1': {'ML': ('1.0929075', 3573), 'SLH': ('1.1693139', 7916)},
        'python_gate': {'ML': ('1.171849', 3843), 'SLH': ('1.177911', 7976)},
    }
    result = {}
    for panel, schemes in rows.items():
        result[panel] = {}
        for scheme, (digits, expected) in schemes.items():
            k = F(digits)
            half_unit = F(1, 2 * 10 ** len(digits.split('.')[1]))
            endpoints = [price(scheme, k + offset) for offset in (-half_unit, half_unit)]
            require(endpoints == [expected, expected], f'{panel} {scheme} prices {endpoints}')
            result[panel][scheme] = expected
    return result


def replay_2110():
    source = ROOT / 'implementation/formal/release_m5_baseline_and_loaded_work_z3.py'
    run = subprocess.run([sys.executable, str(source)], cwd=ROOT, capture_output=True, text=True, timeout=300)
    require(run.returncode == 0, (run.stdout + run.stderr)[-3000:])
    for line in run.stdout.splitlines():
        try:
            record = json.loads(line)
        except ValueError:
            continue
        if isinstance(record, dict) and 'integer_peak_exact' in record:
            require(record.get('status') == 'PASS', 'Turn 2110 did not pass')
            require(F(record['baseline_ceiling_exact']) == F(WEIGHT, 1471 * HONEST['Falcon']), 'baseline ceiling drift')
            peak = (WEIGHT // 3834) * multiplier(F('1.169245')) / HONEST['ML']
            require(F(record['integer_peak_exact']) == peak, 'archived loaded peak drift')
            return {'baseline_ceiling': record['baseline_ceiling_exact'], 'loaded_ml_peak': str(peak)}
    raise ValueError('Turn 2110 proof receipt missing')


def rational(value):
    return z3.RealVal(str(value))


def check_fill(charges, rates, carriers):
    # Real counts relax integer counts and omit transaction overhead. A maximum
    # reached in this relaxation certifies an upper bound for integer counts.
    counts = {s: z3.Real(f'count_{s}') for s in rates}
    paid = sum(charges[s] * counts[s] for s in counts) + carriers * CARRIER_WEIGHT
    work = sum(rational(rates[s]) * counts[s] for s in counts) + rational(carriers * CARRIER_WORK)
    density = {s: rates[s] / charges[s] for s in rates}
    binding = max(density, key=density.get)
    ceiling = carriers * CARRIER_WORK + (WEIGHT - carriers * CARRIER_WEIGHT) * density[binding]
    solver = z3.Solver()
    solver.add(paid <= WEIGHT, *(count >= 0 for count in counts.values()))
    for condition, expected, label in [(work > rational(ceiling), z3.unsat, 'upper bound'), (work == rational(ceiling), z3.sat, 'tightness'), (work > rational(LIMIT), z3.unsat, '1.2 limit')]:
        solver.push()
        solver.add(condition)
        actual = solver.check()
        solver.pop()
        require(actual == expected, f'{carriers} carrier, {label}: {actual}')
    return {'binding_fill': binding, 'ceiling_exact': str(ceiling), 'ceiling_rounded': f'{float(ceiling):.9f}', 'above_ceiling': 'unsat', 'at_ceiling_relaxed': 'sat', 'above_1_2': 'unsat'}


def archive(section):
    original = DRAFT.read_text(encoding='utf-8')
    if HEADING in original:
        require(original.count(HEADING) == 1 and section in original, 'archived result differs')
        return 'already present'
    with tempfile.NamedTemporaryFile('w', dir=DRAFT.parent, suffix='.typ', encoding='utf-8', delete=False) as tmp:
        candidate = Path(tmp.name)
    try:
        candidate.write_bytes(DRAFT.read_bytes() + ('\n\n' + section + '\n').encode('utf-8'))
        with tempfile.TemporaryDirectory() as folder:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(folder) / 'draft.pdf')], cwd=ROOT, check=True, timeout=300)
        require(DRAFT.read_text(encoding='utf-8') == original, 'draft changed during compile')
        shutil.copymode(DRAFT, candidate)
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'appended after private compile'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_HASH, 'v1.1 SHA-256 mismatch')
    old = replay_2110()
    prices = printed_prices()
    charges = {'Falcon': 1471, **prices['python_gate']}
    # Take the upper end of each Python-gate rounding interval for the work proof.
    rates = {'Falcon': F(1, HONEST['Falcon'])}
    for scheme, k in [('ML', '1.171849'), ('SLH', '1.177911')]:
        rates[scheme] = multiplier(F(k) + F(1, 2_000_000)) / HONEST[scheme]
    fills = [check_fill(charges, rates, n) for n in (0, 1)]
    require(2 * CARRIER_WEIGHT > WEIGHT, 'carrier multiplicity changed')
    section = '\n\n'.join([HEADING,
        'Red-Team’s Turn 2112 gate priced ML-DSA-44 at 3,578 and 3,573 WU in two native runs and 3,843 WU in the Python run. The latter crosses the frozen 3,834 WU charge. The corresponding SLH-DSA prices were 7,913, 7,916 and 7,976 WU. The Python gate retained an archived SLH slowdown. Each integer price holds across the rounding interval of the printed measurement.',
        f"Using 3,843 WU for ML-DSA, 7,976 WU for SLH-DSA and 1,471 WU for padded Falcon gives a modeled work ceiling of {fills[0]['ceiling_rounded']} for a signature-only fill. Reserving 0.768 work and at least 2,563,861 WU for one SR-1 carrier gives {fills[1]['ceiling_rounded']}. The highest loaded work per remaining WU comes from {fills[1]['binding_fill']}. Z3 excluded work above 1.2 in both cases.",
        'These bounds allow fractional check counts, use Falcon as the timing reference and apply the council’s 1.05 margin to the measured relative slowdowns. The carrier reservation is an assumption. Joint carrier timing, FE-1 contention and community-report provenance remain open in this check. The Turn 2112 measurement reopened ML pricing, and the Red-Team veto remains on record.'
    ])
    status = archive(section) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'turn_2110_replay': old, 'turn_2112_repriced_wu': prices, 'candidate_charges_wu': charges, 'no_carrier': fills[0], 'one_sr1_carrier': fills[1], 'fresh_cpu_timings': False, 'draft': status, 'public_v1_1_sha256': PUBLIC_HASH}, sort_keys=True))


if __name__ == '__main__':
    main()
