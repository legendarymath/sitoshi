"""Reconcile SR1-F13 with the Turn 1243 release calculation on the Core pod."""
import argparse
import hashlib
import json
import os
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
F13 = 'implementation/redteam/sit_bip_0501_sr1_f13_masked_rate_audit.py'
SLH = 'implementation/formal/release_slh128s_complete_fors_floor_z3.py'
ARCHIVE = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
MARKER = '// release-sr1-f13-exact-joint-budget'
TARGET = 1024  # One unit is 2^-234. The council target is 2^-224.
FIRST_ORDER = 256  # Conditional allowance from Turn 1243, in the same units.


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def replay(relative_path):
    path = ROOT / relative_path
    source = path.read_bytes()
    if relative_path == SLH:
        require(sha(source) == 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186', 'SLH replay source differs from Turn 1243')
    cmd = [sys.executable, str(path)]
    if b'--selftest' in source:
        cmd.append('--selftest')
    process = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=140)
    require(process.returncode == 0, relative_path + '\n' + process.stdout[-3000:])
    if relative_path == F13:
        line = next((s for s in process.stdout.splitlines() if s.startswith('PASS: R7.4 rate')), '')
        for fact in ('9/64', 'D=36864', '262144', 'q=159', 'q=145', '113684 B', '173848 B', '225768 B'):
            require(fact in line, 'F13 replay did not reproduce ' + fact + '\n' + process.stdout[-1800:])
    return {'source_sha256': sha(source), 'exit': process.returncode}


def solve(expected, *constraints):
    solver = z3.Solver()
    solver.set(timeout=5000)
    solver.add(*constraints)
    actual = solver.check()
    require(actual == expected, 'expected ' + str(expected) + ', got ' + str(actual))
    return str(actual)


def query_units(q, g):
    # sqrt(36864/262144) = 3/8. Represent the R5 term in units of 2^-234.
    return (3 ** q) << 234, (8 ** q) << g


def fits(q, g, reserved):
    numerator, denominator = query_units(q, g)
    return numerator + reserved * denominator <= TARGET * denominator


def profile(g, expected_minimum):
    q = next(n for n in range(257) if fits(n, g, FIRST_ORDER))
    require(q == expected_minimum and not fits(q - 1, g, 0), 'query boundary changed')
    numerator, denominator = query_units(q, g)
    remaining = TARGET - FIRST_ORDER - (numerator + denominator - 1) // denominator
    # first and other are real error bounds, so the UNSAT check covers fractional units too.
    first, other = z3.Reals('first other')
    cost = numerator + (first + other) * denominator
    limit = TARGET * denominator
    safe = solve(z3.unsat, first >= 0, first <= FIRST_ORDER, other >= 0, other <= remaining, cost > limit)
    tight = solve(z3.sat, first == FIRST_ORDER, other == remaining + 1, cost > limit)
    prev_num, prev_den = query_units(q - 1, g)
    predecessor = solve(z3.unsat, first >= 0, prev_num + first * prev_den <= TARGET * prev_den)
    return {'queries': q, 'grinding_bits': g, 'remaining_whole_units': remaining, 'over_budget_within_allowances': safe, 'one_extra_unit_can_exceed_target': tight, 'predecessor_fits_even_with_zero_reserve': predecessor}


def archive_text(plain, ground):
    return f'''{MARKER}
== SR-1 correction to the Turn 1243 release calculation

Turn 1244 reproduced a tested degree bound of 36,864 on 262,144 evaluation points for the hiding profile. The R5 Johnson query term is therefore $(3/8)^q 2^(-g)$, where $q$ counts queries and $g$ counts verified grinding bits. This supersedes the Turn 1243 profiles calculated at rate 1/8. The 137-query profile with 20 grinding bits and the 136-query profile with 21 grinding bits both miss the target on the query term alone.

In units of $2^(-234)$, the council target is 1,024. Conditional on the Turn 1243 allowance of 256 units for first-order batching and folding errors, {plain['queries']} queries without grinding leave {plain['remaining_whole_units']} whole units for all other errors combined. With an enforced 20-bit nonce check, {ground['queries']} queries leave {ground['remaining_whole_units']} whole units. In each case one fewer query already exceeds the target before adding other errors. These margins use the council's R5 accounting convention. The complete protocol still needs bounds for its other errors.

The SR1-F13 replay reproduced 113,684 serialized bytes for the 150-query base-field Booleanity proof. Its 145-query octic estimate is an upper bound of 173,848 bytes including the eight-byte nonce. The measured R7.4 wire carries no grinding nonce. The complete private seed-to-payment proof and its carrier remain under review. The SR-1 veto remains open.
'''


def update_archive(section):
    original = ARCHIVE.read_bytes()
    newline = '\r\n' if b'\r\n' in original else '\n'
    addition = section.replace('\n', newline).encode('utf-8')
    if MARKER.encode() in original:
        require(original.count(MARKER.encode()) == 1 and addition in original, 'existing correction differs')
        return 'verified existing correction'
    candidate = original + (newline * 2).encode() + addition
    with tempfile.NamedTemporaryFile(dir=ARCHIVE.parent, suffix='.typ', delete=False) as draft:
        temp_path = Path(draft.name)
    try:
        temp_path.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as folder:
            preview = Path(folder) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp_path), str(preview)], cwd=ROOT, check=True, timeout=90)
            require(preview.read_bytes().startswith(b'%PDF-'), 'preview missing PDF header')
        require(ARCHIVE.read_bytes() == original, 'archival draft changed during preview')
        temp_path.chmod(stat.S_IMODE(ARCHIVE.stat().st_mode))
        os.replace(temp_path, ARCHIVE)
    finally:
        if temp_path.exists():
            temp_path.unlink()
    return 'appended after Typst preview'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    digest = sha(PUBLIC.read_bytes())
    sums = (PUBLIC.parent / 'SHA256SUMS.txt').read_text().splitlines()
    require(digest == PUBLIC_SHA and any(digest in line and PUBLIC.name in line for line in sums), 'public v0.7 checksum mismatch')
    replays = {path: replay(path) for path in (SLH, F13)}
    require(36864 * 64 == 262144 * 9, 'rate identity')
    # A positive term strictly decreases each time another query multiplies it by 3/8.
    term = z3.Real('term')
    monotone = solve(z3.unsat, term > 0, 3 * term >= 8 * term)
    superseded = [(150, 0), (136, 20), (137, 20), (136, 21)]
    require(all(not fits(q, g, 0) for q, g in superseded), 'superseded profile unexpectedly fits')
    require(not fits(145, 0, 0), 'ground profile received nonce credit without a nonce')
    plain, ground = profile(0, 159), profile(20, 145)
    result = {'status': 'PASS', 'rate': '9/64', 'unit': '2^-234', 'conditional_first_order_units': FIRST_ORDER, 'target_units': TARGET, 'profiles': [plain, ground], 'nondecreasing_positive_query_term': monotone, 'repository_replays': replays, 'public_v07_sha256': digest, 'z3_version': z3.get_version_string()}
    if args.archive:
        result['archive'] = update_archive(archive_text(plain, ground))
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
