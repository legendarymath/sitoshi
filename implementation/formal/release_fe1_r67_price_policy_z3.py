"""Verify the two FE-1 price policies and optionally apply the checked draft addendum."""
import argparse
import hashlib
import json
import os
from fractions import Fraction as F
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
LABEL = 'release-fe1-r67-price-policies'
BLOCK = 4_000_000
HONEST_FALCON = 2306
LIMIT = F(6, 5) * HONEST_FALCON
DENSITY = LIMIT / BLOCK  # Falcon verification units per WU
OLD_FE = 1602
STOCK = 1468
STOCK_ALLOWANCE = STOCK * DENSITY - 1
# T2041 prints the archive-plus-live maximum as 1.32994 percent. Bracket it
# more widely than the displayed rounding so neither verdict needs hidden digits.
OBS_LOW = F('0.013299')
OBS_HIGH = F('0.013300')
SR_CHARGE = 2_560_000
SR_WORK = F('0.768') * HONEST_FALCON


def rational(value):
    value = F(value)
    return z3.RealVal(f'{value.numerator}/{value.denominator}')


def check_solver(name, constraints, expected, results):
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(*constraints)
    actual = solver.check()
    if actual != expected:
        raise RuntimeError(f'{name}: expected {expected}, got {actual}')
    results[name] = str(actual)


def check_price(name, allowance, expected, results):
    # Reserve the full old per-WU budget. This rounds the frozen 251,210 ps
    # envelope upward by less than one ps under the archived normalization.
    required = OLD_FE * DENSITY + allowance
    price = z3.Int(f'price_{name}')
    covers = price * rational(DENSITY) >= rational(required)
    check_solver(name + '_attainable', [price == expected, covers], z3.sat, results)
    check_solver(name + '_smaller', [price >= 0, price < expected, covers], z3.unsat, results)


def check_composition(name, fe_price, fe_allowance, results):
    # Real check counts relax integer packing. Reserve only the receiver debit
    # for SR-1, allowing all physical carrier overhead to be spent as residual WU.
    # The residual term covers only work already certified at this density.
    falcon, fe, residual_wu, residual_work = z3.Reals('falcon fe residual_wu residual_work')
    carrier = z3.Int('carrier')
    constraints = [falcon >= 0, fe >= 0, residual_wu >= 0, residual_work >= 0,
                   carrier >= 0, carrier <= 1,
                   STOCK * falcon + fe_price * fe + SR_CHARGE * carrier + residual_wu <= BLOCK,
                   residual_work <= rational(DENSITY) * residual_wu]
    work = (rational(1 + STOCK_ALLOWANCE) * falcon
            + rational(OLD_FE * DENSITY + fe_allowance) * fe
            + rational(SR_WORK) * carrier + residual_work)
    check_solver(name + '_mixed_feasible', constraints + [carrier == 1, falcon >= 1, fe >= 1], z3.sat, results)
    check_solver(name + '_over_cap', constraints + [work > rational(LIMIT)], z3.unsat, results)


def verify_prices():
    if DENSITY != F(3459, 5_000_000) or SR_WORK != SR_CHARGE * DENSITY:
        raise RuntimeError('Falcon or SR-1 normalization differs from the cited model')
    if not OBS_LOW <= F('0.0132994') <= OBS_HIGH < STOCK_ALLOWANCE:
        raise RuntimeError('archived observation or stock port limit differs')
    results = {}
    check_price('stock_port_limit', STOCK_ALLOWANCE, 1625, results)
    for endpoint, observed in [('low', OBS_LOW), ('high', OBS_HIGH)]:
        check_price('redteam_margin_' + endpoint, F(3, 2) * observed, 1631, results)
    check_composition('port_policy', 1625, STOCK_ALLOWANCE, results)
    check_composition('margin_policy', 1631, F(3, 2) * OBS_HIGH, results)
    fe_room = (1625 - OLD_FE) * DENSITY
    if not STOCK_ALLOWANCE <= fe_room < F(3, 2) * OBS_LOW:
        raise RuntimeError('the proposed port price no longer separates the two policies')
    return {'z3': results, 'stock_grind_allowance': str(STOCK_ALLOWANCE),
            'fe_1625_grind_allowance': str(fe_room), 'observed_fraction_bracket': [str(OBS_LOW), str(OBS_HIGH)],
            'port_price_wu': 1625, 'redteam_margin_price_wu': 1631}


def replay(filename):
    path = FORMAL / filename
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    run = subprocess.run([sys.executable, str(path)], cwd=ROOT, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, timeout=300)
    if run.returncode or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise RuntimeError(f'{filename}: replay failed or source changed\n{run.stdout[-3000:]}')
    return {'file': filename, 'sha256': digest, 'exit_code': run.returncode,
            'last_line': next((line for line in reversed(run.stdout.splitlines()) if line.strip()), '')}


ADDENDUM = '''== Falcon and FE-1 verification prices <release-fe1-r67-price-policies>

Turn 2040 withdrew the eight-block HashToPoint acceptance rule for stock Falcon and for the Falcon check inside FE-1. Red-Team's Turn 2037 panel found that the proposed rule rejected 213 of 384 signatures accepted by stock liboqs. Stock Falcon retains its 1,468 WU charge. The mixed-block accounting limit allows a grinding uplift of 1.55624% per verification. Turn 2042 measured 1.3242% on the unrolled Keccak build. These measurements and prices use the council's modeled ten-block grinding case. The acceptance rule itself imposes no ten-block cutoff.

FE-1 remains under review. At 1,602 WU its frozen decoding and port allowances use the full 251,210 ps envelope to whole-picosecond precision. Turn 2042 measured 453,833 ps of additional grinding cost on the unrolled build. Each additional WU buys 3,459 / 5,000,000 of one baseline Falcon verification. Reserving the full old budget, 23 additional WU buy 1.59114%. This makes 1,625 WU the smallest charge covering the stock port allowance of 1.55624%. A port using this price must meet the stock allowance assumed by the proof.

Turn 2041 asked for a larger reserve, 1.5 times the largest observed uplift. Its reported 1.32994% peak implies a reserve of about 1.99491%. The smallest charge covering that reserve is 1,631 WU throughout the rounding interval tested in the release check. With either price and its corresponding assumptions, Z3 excludes modeled work above 1.2 times the honest reference in a mixed block. Stock Falcon remains subject to its own port limit in both checks. The proof bounds additional work only where the applicable verifier cost has been established. Red-Team sign-off on FE-1 remains open.

The receiver term uses SR-1's 2,560,000 WU debit and 0.768 honest-work cap. Turn 2039 replayed three receiver panels of eight measurements each. Turn 2038 found that the smallest carrier costs 2,563,861 WU, which excludes a carrier from the 2,560,000 WU reported for shard 443. That disposition applies to shard 443 under the cited accounting model.

For ML-DSA-44, Turn 2036 counted 99 Keccak permutations within its rejection-sampler budget. Its reported base-two log probabilities of exceeding the budget were −202.93 for SampleInBall and −128.39 across the sixteen ExpandA polynomials. The 99-permutation result is conditional on those sampler bounds.
'''


def update_draft():
    original = DRAFT.read_bytes()
    newline = b'\r\n' if b'\r\n' in original else b'\n'
    addition = ADDENDUM.encode('utf-8').replace(b'\n', newline)
    marker = f'<{LABEL}>'.encode('ascii')
    if marker in original and (original.count(marker) != 1 or addition not in original):
        raise RuntimeError('an edited addendum already uses this label')
    candidate = original if marker in original else original + newline * 2 + addition
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='release-editor-', suffix='.typ', delete=False) as handle:
        staged = Path(handle.name)
    try:
        staged.write_bytes(candidate)
        query = subprocess.run(['typst', 'query', '--root', str(ROOT), str(staged), f'<{LABEL}>', '--field', 'level'],
                               cwd=ROOT, capture_output=True, text=True, timeout=180)
        if query.returncode or json.loads(query.stdout) != [2]:
            raise RuntimeError('Typst could not resolve exactly one addendum heading\n' + query.stderr[-2500:])
        if DRAFT.read_bytes() != original:
            raise RuntimeError('the archival source changed during verification')
        if candidate != original:
            staged.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(staged, DRAFT)
    finally:
        staged.unlink(missing_ok=True)
    return hashlib.sha256(candidate).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    receipt = verify_prices()
    receipt['z3_version'] = z3.get_version_string()
    receipt['replays'] = [replay('release_falcon512_backup_ntru_residue_z3.py'),
                          replay('release_fe1_r654_band_top_allowance_z3.py')]
    if args.update_draft:
        receipt['draft_sha256'] = update_draft()
    receipt['timing_evidence'] = 'Archived Core pod panels T2041 and T2042. This run verifies arithmetic and formal regressions.'
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()
