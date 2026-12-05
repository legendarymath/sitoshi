"""Certify conditional confirmation depths for one prespecified Hourglass observation window."""
import argparse
import hashlib
import json
import math
import os
from fractions import Fraction as F
from functools import lru_cache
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
WINDOW = 2016
ALPHA = F(1, 40)
MARGIN = F(1, 20)
TARGET = F(1, 1000)
BLOCKS = 365 * 144
SCALE = 10**6
BEGIN = '// BEGIN release_hourglass_confirmation_margin_z3'
END = '// END release_hourglass_confirmation_margin_z3'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_public():
    require(digest(PUBLIC) == PUBLIC_HASH, 'public v0.1 digest mismatch')
    lines = (PUBLIC.parent / 'SHA256SUMS.txt').read_text().splitlines()
    def matches(line):
        fields = line.split(maxsplit=1)
        return (len(fields) == 2 and fields[0].lower() == PUBLIC_HASH and
                Path(fields[1].lstrip('*')).name == PUBLIC.name)
    require(any(matches(line) for line in lines), 'public v0.1 manifest entry missing')


def replay_migration(work):
    # Give the existing external-proposal verifier its usual layout and private output directory.
    for name in ('implementation', 'benchmarks', 'specs'):
        shutil.copytree(ROOT / name, work / name)
    path = Path('implementation/formal/migration_destination_binding_z3.py')
    subprocess.run([sys.executable, str(path)], cwd=work, check=True, timeout=180)
    return digest(work / path)


def prove(name, assumptions, failure):
    solver = z3.SolverFor('QF_NRA')
    solver.set(timeout=15000)
    solver.add(*assumptions, failure)
    result = solver.check()
    require(result == z3.unsat, f'{name}: {result}')
    return str(result)


def order_checks():
    old, observed, upper, pickup, extension = z3.Reals('old observed upper pickup extension')
    a, b, c, d = z3.Reals('a b c d')
    margin = z3.RealVal('1/20')
    return {
        'origin_and_extension_envelope': prove('observation envelope', [
            old >= 0, pickup > 0, pickup <= 1, old * pickup <= observed,
            observed <= upper, extension >= 0, extension <= old + margin,
        ], z3.Or(old * pickup > upper, extension * pickup > upper + pickup * margin)),
        'race_factor_order': prove('race factor', [0 <= a, a <= b, 2*b <= 1],
                                   a*(1-a) > b*(1-b)),
        'nonnegative_product_order': prove('product order', [0 <= a, a <= b, 0 <= c, c <= d],
                                          a*c > b*d),
    }


def zero_count_upper():
    # Invert P(K=0 | p) = (1-p)^WINDOW, rounding the upper endpoint outwards.
    low, high = 0, SCALE
    def passes(units):
        return ALPHA.denominator * (SCALE-units)**WINDOW <= ALPHA.numerator * SCALE**WINDOW
    while high-low > 1:
        middle = (low+high)//2
        if passes(middle):
            high = middle
        else:
            low = middle
    require(passes(high) and not passes(low), 'zero-count bracket failed')
    return F(high, SCALE)


def race_probability(depth, share):
    # The initiating block already supplies confirmation one. A tie retains the first-seen branch.
    m = depth - 1
    total = F(0)
    for j in range(m+1):
        n = m-1+j
        paths = math.comb(n, j) - (math.comb(n, j-2) if j >= 2 else 0)
        require(paths >= 0, 'negative ballot coefficient')
        # Each term is a product of nonnegative monotone factors for share <= 1/2.
        total += paths * (share*(1-share))**j * share**(m-j)
    return total


def race_dp(depth, share):
    @lru_cache(None)
    def reach(confirmations, lead):
        if lead < 0:
            return F(0)
        if confirmations == depth:
            return F(1)
        return (share*reach(confirmations+1, lead+1) +
                (1-share)*reach(confirmations, lead-1))
    return reach(1, 1)


def check_published():
    reference = race_dp(6, F(1, 20))
    require(reference == race_probability(6, F(1, 20)), 'Turn 130 DP disagreement')
    require(abs(reference-F('0.00003409361308593747')) < F(1, 10**17), 'Turn 130 receipt disagreement')
    conditional = race_dp(6, F(3, 100))
    require(conditional == race_probability(6, F(3, 100)), 'Turn 151 DP disagreement')
    # Replay the published annualization here. The new certificate below uses a union bound.
    annual = -math.expm1(BLOCKS * 0.01 * math.log1p(-float(conditional)))
    require(abs(annual-0.0015037607636216846) < 2e-12, 'Turn 151 receipt disagreement')
    return {'turn130_probability_exact': str(reference), 'turn151_annual': annual}


def certificate(upper, pickup):
    old = upper / pickup
    extension = old + MARGIN
    require(0 < old <= extension <= F(1, 2), 'fixture outside monotonicity domain')
    risks = {}
    for depth in range(2, 65):
        conditional = race_probability(depth, extension)
        require(conditional == race_dp(depth, extension), f'DP disagrees at depth {depth}')
        # Sum the per-block origin-and-depth probabilities. Dependence between races is allowed.
        risks[depth] = BLOCKS * old * conditional
        if risks[depth] <= TARGET:
            require(depth > 6 and risks[depth-1] > TARGET, 'expected six-confirmation boundary missing')
            return {'pickup': str(pickup), 'old_upper': str(old), 'extension_upper': str(extension),
                    'first_passing_depth': depth, 'six_bound': str(risks[6]),
                    'prior_bound': str(risks[depth-1]), 'passing_bound': str(risks[depth])}
    raise ValueError('no passing depth in search range')


def archive_entry(rows, upper):
    lines = [BEGIN, '= Hourglass confirmation depth under a published mining margin', '',
             'SIT-BIP-0401 remains under review. Turn 148 gave two Bitcoin Core 28 miners the same parent and mempool. The miner with a 1 sat/vB floor included the canary. The miner with a 10 sat/vB floor included only the higher-fee control. Turn 151 also records that a miner can extend an unchecked parent while including transactions. Its two-count gate therefore leaves an extension assumption open.', '',
             f'The table uses a hypothetical, prespecified window with zero canary inclusions in {WINDOW:,} eligible blocks. Independent trials with stationary inclusion probability give a one-sided 97.5% upper limit of {float(upper)*100:.4f}% after outward rounding. Each row assumes the stated minimum pickup probability among non-enforcing miners and adds five percentage points to the resulting upper bound on their hashrate to cover additional unchecked extension. Both assumptions must hold for the population whose risk is being estimated.', '',
             '#table(columns: 4, [Minimum pickup], [Confirmation depth], [Annual bound at preceding depth], [Annual bound at stated depth],']
    for row in rows:
        pct = 100*F(row['pickup'])
        lines.append(f"  [{float(pct):.0f}%], [{row['first_passing_depth']}], [{float(F(row['prior_bound'])):.6g}], [{float(F(row['passing_bound'])):.6g}],")
    lines += [')', '', 'Depth includes the originating block. The table shows the first depth whose upper bound meets 0.001 per year under the first-seen race model, constant shares, zero propagation delay, and 52,560 block opportunities. The calculation sums per-block probabilities. Exceeding the budget with this upper bound leaves the smaller depth uncertified. The confidence level applies to one fixed observation window. Canary pickup and the five-point extension allowance require separate evidence. The council retains the deployment veto.', '',
              'For ML-DSA-44, Turn 147 independently expanded three public test seeds. Python and liboqs agreed on all 1,312 public-key bytes and 2,560 expanded secret-key bytes per fixture. The recovered keys produced 2,420-byte signatures. All three changed-digest checks and all six different-key checks rejected. This completes the seed-expansion comparison for those fixtures. Target-device signing and wallet derivation before the ML-DSA seed remain under review.', END]
    return '\n'.join(lines)


def verify_archive(entry, update):
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    require(source.count(BEGIN) == source.count(END) <= 1, 'ambiguous archive markers')
    if BEGIN in source:
        left, tail = source.split(BEGIN, 1)
        require(END in tail, 'reversed archive markers')
        candidate = left + entry + tail.split(END, 1)[1]
    else:
        candidate = source.rstrip('\r\n') + '\n\n' + entry + '\n'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as scratch:
        pdf = Path(scratch) / 'proof.pdf'
        # A sibling source preserves the draft's relative includes.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
            temp = Path(stream.name)
        try:
            temp.write_bytes(candidate.encode('utf-8'))
            if shutil.which('typst'):
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp), str(pdf)], check=True)
            else:
                import typst
                typst.compile(str(temp), output=str(pdf), root=str(ROOT))
            require(pdf.read_bytes().startswith(b'%PDF-'), 'archival render missing')
            check_public()
            require(DRAFT.read_bytes() == original, 'draft changed during render')
            if update and temp.read_bytes() != original:
                os.chmod(temp, DRAFT.stat().st_mode & 0o777)
                os.replace(temp, DRAFT)
            return hashlib.sha256(candidate.encode('utf-8')).hexdigest()
        finally:
            if temp.exists():
                temp.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-archive', action='store_true')
    args = parser.parse_args()
    check_public()
    with tempfile.TemporaryDirectory() as directory:
        migration = replay_migration(Path(directory))
    proofs = order_checks()
    replay = check_published()
    upper = zero_count_upper()
    rows = [certificate(upper, pickup) for pickup in (F(1), F(1, 5))]
    source = verify_archive(archive_entry(rows, upper), args.update_archive)
    print(json.dumps({'migration_verifier_sha256': migration, 'z3_version': z3.get_version_string(),
                      'order_checks': proofs, 'published_replays': replay, 'inclusion_upper': str(upper),
                      'certificates': rows, 'archive_candidate_sha256': source,
                      'archive_matches_candidate': digest(DRAFT) == source,
                      'public_v01_sha256': PUBLIC_HASH}, indent=2))
    print('PASS migration binding replay, conditional confirmation bounds, archival render and public digest')


if __name__ == '__main__':
    main()
