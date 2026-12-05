"""Reproduce the two Hourglass cutoffs and bound how often they change wallet advice."""
import argparse
from fractions import Fraction
import hashlib
import json
from math import comb
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
WINDOW = 2016
IDENTITY = 'implementation/formal/release_hourglass_r18_table_identity_z3.py'
MIGRATION = 'implementation/formal/migration_destination_binding_z3.py'
R19 = 'specs/drafts/sit_bip_0401_r19_count_all_paid_bid.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
BEGIN = '// BEGIN Turn 209 Hourglass table comparison'
END = '// END Turn 209 Hourglass table comparison'


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay(root, rel, marker):
    proc = subprocess.run([sys.executable, rel], cwd=root, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True, timeout=600)
    check(proc.returncode == 0 and marker in proc.stdout,
          f'{rel} did not reproduce its receipt\n{proc.stdout[-3000:]}')
    return proc.stdout


def json_field(output, name):
    pos = re.search(re.escape(json.dumps(name)) + r'\s*:\s*', output)
    check(pos is not None, f'Missing receipt field {name}')
    return json.JSONDecoder().raw_decode(output[pos.end():])[0]


def read_tables(work):
    # Historical scripts may write benchmark receipts or render a draft during replay.
    for directory in ('implementation', 'specs', 'benchmarks'):
        shutil.copytree(ROOT / directory, work / directory)
    identity = replay(work, IDENTITY, 'PASS external migration replay, Hourglass table replays')
    migration = json_field(identity, MIGRATION)
    check(migration['exit_code'] == 0 and migration['source_sha256'] == digest(work / MIGRATION),
          'External migration proof did not match the source replayed')
    audited = json_field(identity, 'turn197')
    reconstructed = json_field(identity, 'turn205')
    r19 = replay(work, R19, 'PASS SIT-BIP-0401 R19:')
    match = re.search(r'PASS SIT-BIP-0401 R19: kmax=(\d+) Z0/Z80=(\d+)/(\d+)', r19)
    check(match is not None, 'Missing R19 table receipt')
    cap, zero, eighty = map(int, match.groups())
    current = [zero, eighty, cap]
    check(audited == [8, 13, 588] and current == reconstructed == [8, 12, 604],
          f'Historical table fingerprints changed: {audited}, {reconstructed}, {current}')
    return audited, current, {rel: digest(work / rel) for rel in (IDENTITY, MIGRATION, R19)}


def prove_advice_band(audited_cap, current_cap):
    count = z3.Int('window_omissions')
    audited_numeric = count <= audited_cap
    current_numeric = count <= current_cap
    band = z3.And(count >= audited_cap + 1, count <= current_cap)
    solver = z3.Solver()
    solver.add(count >= 0, count <= WINDOW)
    solver.add(z3.Xor(z3.Xor(audited_numeric, current_numeric), band))
    check(solver.check() == z3.unsat, 'Advice disagreement outside the reported band')
    return audited_cap + 1, current_cap


def percent_interval(lower, upper):
    # Outward rounding in millionths of one percentage point.
    scale = 100_000_000
    left = lower.numerator * scale // lower.denominator
    right = -((-upper.numerator * scale) // upper.denominator)
    def format_endpoint(value):
        return f'{value // 1_000_000}.{value % 1_000_000:06d}'
    return [format_endpoint(left), format_endpoint(right)]


def characterize_band(first, last):
    terms = [(k, comb(WINDOW, k)) for k in range(first, last + 1)]

    def mass(success, failure, denominator):
        numerator = sum(c * success**k * failure**(WINDOW-k) for k, c in terms)
        return Fraction(numerator, denominator**WINDOW)

    # The derivative of the sum of binomial masses telescopes. Its surviving
    # Bernstein coefficients are +N at first-1 and -N at last.
    derivative = {}
    for k, coefficient in terms:
        derivative[k-1] = derivative.get(k-1, 0) + k * coefficient
        derivative[k] = derivative.get(k, 0) - (WINDOW-k) * coefficient
    left = comb(WINDOW-1, first-1)
    right = comb(WINDOW-1, last)
    check({k: v for k, v in derivative.items() if v} ==
          {first-1: WINDOW*left, last: -WINDOW*right}, 'Derivative failed to telescope')

    # On (0,1), the derivative has the sign of left*(1-p)^width-right*p^width.
    # This expression strictly decreases through zero. Both endpoint masses are zero.
    width = last - first + 1
    scale = 10**12
    lo, hi = 0, scale
    def slope_sign_at(x):
        return left * (scale-x)**width - right * x**width
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if slope_sign_at(mid) >= 0:
            lo = mid
        else:
            hi = mid
    check(slope_sign_at(lo) >= 0 >= slope_sign_at(hi), 'Maximum escaped its bracket')
    lower = mass(lo, scale-lo, scale)
    # Bound each nonnegative term throughout the bracket by increasing both factors.
    upper = mass(hi, scale-lo, scale)
    at_thirty = mass(3, 7, 10)
    check(0 < at_thirty <= upper < 1 and lower <= upper and upper-lower < Fraction(1, 10**8),
          'Invalid probability enclosure')
    return {'omission_rate_at_max_percent': percent_interval(Fraction(lo, scale), Fraction(hi, scale)),
            'maximum_window_probability_percent': percent_interval(lower, upper),
            'window_probability_at_30_percent': percent_interval(at_thirty, at_thirty)}


def archive_section(audited, current, band, results):
    peak = ' to '.join(results['maximum_window_probability_percent'])
    rate = ' to '.join(results['omission_rate_at_max_percent'])
    fixed = ' to '.join(results['window_probability_at_30_percent'])
    return '\n'.join([BEGIN, '= Hourglass wallet advice after Turn 209', '',
        'R19 counts every block lacking the canary in a 2,016-block window. An unreadable block counts as an omission. Paid-fee evidence informs the sponsor. Turn 203 closed the earlier feerate-pinning finding and retained a veto over selective evidence. Turn 209 tested the revised counting rule. Council sign-off stood at 0/5.', '',
        f'The table audited in Turn 197 gives depth {audited[1]} at 80 omissions and ends at {audited[2]}. The executable R19 table gives depth {current[1]} there and ends at {current[2]}. For counts {band[0]} through {band[1]} inclusive, R19 supplies a numeric depth and the audited table advises full validation. A wallet specification needs to identify which table governs.', '',
        f'For one window with independent omissions at a constant rate of 30%, the probability of landing in that interval is {fixed}%. Across all constant rates, the maximum probability lies between {peak}%, at an omission rate between {rate}%. These outward-rounded bounds measure how often the kind of advice differs. They exclude differences in numeric depth below the cutoffs. Correlated blocks and changes in the omission rate require a separate model.', '',
        'Turn 209 reported median depth 19 and modeled annual loss 0.000046305692333796085 at a 10% miner share and a 0.5% honest omission rate. Its sponsor fee model was illustrative. Turn 206 observed the same 111-vB payment paying 500 satoshis in both blocks of its comparison. Its in-block parent determined whether it qualified as standalone fee evidence.', '',
        'For commit-reveal migration, Turn 199 observed different winning keys on two branches. Turn 201 authenticated individual openings with receipts of 4,327 bytes at the deadline and 4,391 bytes after it. Turn 207 confirmed the same signed payload in two carrier designs. The inline-prefix reveal used 4,321 WU versus 5,845 WU, saving 381 vB in that paired fixture. Establishing the winning registration still requires evidence about earlier eligible registrations and their openings.', END])


def render_archive(section, work, update):
    original = DRAFT.read_bytes()
    body = original.decode('utf-8')
    check(body.count(BEGIN) == body.count(END) and body.count(BEGIN) <= 1, 'Ambiguous archive markers')
    if BEGIN in body:
        start = body.index(BEGIN)
        stop = body.index(END, start) + len(END)
        body = body[:start] + section + body[stop:]
    else:
        body = body + '\n\n' + section + '\n'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        candidate = Path(handle.name)
    try:
        candidate.write_bytes(body.encode('utf-8'))
        pdf = work / 'archival-check.pdf'
        if shutil.which('typst'):
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], check=True)
        else:
            import typst
            pdf.write_bytes(typst.compile(str(candidate), root=str(ROOT)))
        check(pdf.read_bytes().startswith(b'%PDF-'), 'Typst produced no PDF')
        check(digest(PUBLIC) == PUBLIC_SHA, 'Public v0.1 checksum changed')
        check(PUBLIC_SHA in (PUBLIC.parent / 'SHA256SUMS.txt').read_text(), 'Manifest checksum mismatch')
        candidate_hash = digest(candidate)
        check(DRAFT.read_bytes() == original, 'Draft changed during verification')
        if update and candidate.read_bytes() != original:
            shutil.copymode(DRAFT, candidate)
            os.replace(candidate, DRAFT)
        return candidate_hash
    finally:
        candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as name:
        work = Path(name)
        audited, current, sources = read_tables(work)
        band = prove_advice_band(audited[2], current[2])
        results = characterize_band(*band)
        section = archive_section(audited, current, band, results)
        draft_hash = render_archive(section, work, args.update_draft)
    print(json.dumps({'window_blocks': WINDOW, 'inclusive_band': band, 'turn197': audited,
                      'turn209': current, 'independent_omission_model': results,
                      'source_sha256': sources, 'rendered_typst_source_sha256': draft_hash,
                      'public_v01_sha256': PUBLIC_SHA, 'draft_update_requested': args.update_draft,
                      'z3': z3.get_version_string()}, sort_keys=True))
    print('PASS external migration proof, R19 replay, advice interval, exact probability bounds and archival render')


if __name__ == '__main__':
    main()
