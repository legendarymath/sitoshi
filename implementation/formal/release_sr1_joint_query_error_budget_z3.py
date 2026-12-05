"""Account for the R5 query term and a conditional F11 allowance in common units."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
SLH = 'implementation/formal/release_slh128s_complete_fors_floor_z3.py'
SLH_SHA = 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186'
F12 = 'implementation/redteam/sit_bip_0501_sr1_f12_query_profile_conformance_audit.py'
TARGET_BITS = 224
UNITS = 1024
# Conditional envelope for the combined first-order terms. Turn 1234 reports
# about 226.7 bits for its octic calculation. No hash or wiring term is in it.
FIRST_ORDER_UNITS = UNITS // 4
MARKER = '== SR-1 query and first-order error budget'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fits(queries, grind, remaining_units=0):
    """Compare bounds by squaring nonnegative integers. No logarithmic rounding."""
    available = UNITS - FIRST_ORDER_UNITS - remaining_units
    if available < 0:
        return False
    # At blowup 8, query error is 2^(-(3*q/2 + g)).
    return (UNITS * UNITS << (2 * TARGET_BITS)) <= (available * available << (3 * queries + 2 * grind))


def profile(queries, grind):
    accepted = fits(queries, grind)
    slack = None
    if accepted:
        lo, hi = 0, UNITS - FIRST_ORDER_UNITS
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if fits(queries, grind, mid):
                lo = mid
            else:
                hi = mid - 1
        slack = lo
        require(fits(queries, grind, slack) and not fits(queries, grind, slack + 1), 'slack rounding')
    return {'queries': queries, 'grinding_bits': grind, 'two_terms_fit': accepted,
            'remaining_target_units_floor': slack}


def check_solver(label, expected, *constraints):
    solver = z3.Solver()
    solver.add(*constraints)
    result = solver.check()
    require(result == expected, f'{label}: {result}')
    return str(result)


def formal():
    # All attainable squared query costs are powers of two. Find the first
    # exponent allowed by the rational budget. Larger exponents always fit.
    left = UNITS * UNITS << (2 * TARGET_BITS)
    available_sq = (UNITS - FIRST_ORDER_UNITS) ** 2
    threshold = 0
    while (available_sq << threshold) < left:
        threshold += 1
    require((available_sq << (threshold - 1)) < left <= (available_sq << threshold), 'dyadic boundary')
    q, g = z3.Ints('query_count grinding_bits')
    joint = 3 * q + 2 * g >= threshold
    domain = z3.And(q >= 1, g >= 0)
    results = {}
    for grind, minimum in [(0, 150), (20, 137), (21, 136)]:
        results[f'g{grind}_below_q{minimum}'] = check_solver('lower query count', z3.unsat, domain, joint, g == grind, q < minimum)
        results[f'g{grind}_at_q{minimum}'] = check_solver('minimum query count', z3.sat, domain, joint, g == grind, q == minimum)
    results['q136_below_g21'] = check_solver('lower grinding cost', z3.unsat, domain, joint, q == 136, g < 21)
    results['old_query_boundary_exhausts_target'] = check_solver('exact query boundary', z3.sat, q == 136, g == 20, 3*q + 2*g == 2*TARGET_BITS, z3.Not(joint))
    cases = 0
    for queries in range(1, 257):
        for grind in range(33):
            require(fits(queries, grind) == (3 * queries + 2 * grind >= threshold), 'integer and exponent models disagree')
            cases += 1
    profiles = [profile(qn, gn) for qn, gn in [(68, 0), (136, 20), (137, 20), (136, 21), (149, 0), (150, 0)]]
    require([p['remaining_target_units_floor'] for p in profiles] == [None, None, 405, 256, None, 256], 'budget regression')
    return {'minimum_doubled_query_exponent': threshold, 'exact_comparisons': cases,
            'target_units': UNITS, 'conditional_first_order_units': FIRST_ORDER_UNITS,
            'profiles': profiles, 'z3_results': results, 'z3_version': z3.get_version_string()}


def replay(rel_path):
    process = subprocess.run([sys.executable, '-B', rel_path], cwd=ROOT, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True, timeout=300)
    if process.returncode:
        raise RuntimeError(f'{rel_path} exited {process.returncode}\n{process.stdout[-3000:]}')
    return process.stdout


def replays():
    require(sha(PUBLIC) == PUBLIC_SHA, 'public v0.7 checksum mismatch')
    require(sha(ROOT / SLH) == SLH_SHA, 'external SLH replay source differs from Turn 1240')
    replay(SLH)
    output = replay(F12)
    lines = [line for line in output.splitlines() if line.startswith('PASS:') and 'measured base' in line]
    require(len(lines) == 1, 'missing F12 measurement summary')
    line = lines[0].replace(',', '')
    require(re.search(r'q=68 reproduces\s+63588\s+B', line), 'F12 calibration differs')
    sizes = re.search(r'measured base\s+(\d+)\s*B\s*/\s*(\d+)\s*B', line)
    require(sizes is not None, 'missing F12 base wire sizes')
    observed = sorted(map(int, sizes.groups()))
    require(observed == [106124, 113684], 'F12 alternative profile sizes differ')
    return {'external_slh': {'source_sha256': SLH_SHA, 'selftest_exit': 0},
            'sr1_f12': {'source_sha256': sha(ROOT / F12), 'q68_wire_bytes': 63588,
                        'alternative_base_wire_sizes_sorted': observed, 'selftest_exit': 0},
            'public_v07_sha256': PUBLIC_SHA}


def archive(report):
    by_profile = {(p['queries'], p['grinding_bits']): p['remaining_target_units_floor'] for p in report['profiles']}
    section = '\n\n' + MARKER + '\n\n' + (
        'At blowup 8, the R5 query bound charges a factor of two to the power of minus (1.5 times the query count plus the grinding bits). With 136 queries and 20 grinding bits this term alone equals the full 224-bit error budget. Adding any positive error allowance takes the sum above the target. This accounting result leaves the actual soundness of a complete recovery proof open.\n\n'
        'For the octic profile, reserve one quarter of the target for the combined batching and folding terms. This calculation assumes those terms together are at most two to the power of minus 226, rounding the Turn 1234 estimate of 226.7 bits conservatively. Under that assumption, '
        f'137 queries with 20 grinding bits leave at least {by_profile[137, 20]}/1024 of the target. '
        f'136 queries with 21 grinding bits and 150 queries without grinding each leave {by_profile[150, 0]}/1024. '
        'The profiles that count grinding require the transcript-bound R5 nonce and its verification rule. R7.4 omits that nonce. No proof size or verifier timing has been measured here for either revised grinding profile.\n\n'
        'The release check reproduced the Turn 1239 base-field calibration at 63,588 bytes and the two alternative base-field wires at 106,124 and 113,684 bytes. The remaining error allowance must cover any further terms in a complete security argument. Payment binding, the private HMAC relation and complete carrier weight remain open. The council retains SR-1 under review.\n')
    old = DRAFT.read_bytes()
    addition = section.encode('utf-8')
    if MARKER.encode() in old:
        require(addition in old, 'existing archival entry differs')
        return 'matching entry already present'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        preview = Path(f.name)
    try:
        preview.write_bytes(old + addition)
        with tempfile.TemporaryDirectory() as directory:
            pdf = Path(directory) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(preview), str(pdf)], cwd=ROOT, check=True, timeout=240)
            with pdf.open('rb') as stream:
                require(stream.read(5) == b'%PDF-', 'Typst preview missing PDF header')
        require(DRAFT.read_bytes() == old, 'draft changed during preview')
        os.chmod(preview, stat.S_IMODE(DRAFT.stat().st_mode))
        os.replace(preview, DRAFT)
        return 'appended after Typst preview'
    finally:
        preview.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    report = formal()
    report['repository_replays'] = replays()
    report['scope'] = 'Conditional union bound at blowup 8. The first-order envelope and R5 grinding model are inputs. Complete protocol security, wire size and grinding time remain unmeasured here.'
    if args.archive:
        report['archive'] = archive(report)
    report['status'] = 'PASS'
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
