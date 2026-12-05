"""Certify fixed FE-1 prices against an integer block-capacity model.

Each price is a lower bound on charged input weight. Discarding all other
weight enlarges the set of counts. CPU ratios must be upper bounds for
both paths on the same platform, expressed in stock Falcon verify units.
The model budgets the two Falcon paths only. No timing enters validation.
"""
import argparse
import hashlib
import json
import os
from fractions import Fraction
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
CAP, HONEST, DISCLOSE, REFERENCE = 4_000_000, 2306, 1483, 1446
ALLOWANCE = Fraction(6 * HONEST, 5)
REPLAYS = {
    'release_slh128s_complete_fors_floor_z3.py': 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186',
    'release_fe1_reference_prefix_induction_z3.py': 'd04ea8f681fd715aca99c8e1dc15fe19e25fa5be7b926154b6bbdc32dbd8ba98',
}
FORS = {'16': 50768, '64': 191312, '256': 753488, '1024': 3002192}
MARK = '// FE1-FIXED-TARIFF-CAPACITY-V1'


def require(test, message):
    if not test:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay(name, expected):
    script = FORMAL / name
    require(digest(script) == expected, f'Replay source changed: {name}')
    proc = subprocess.run([sys.executable, str(script)], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=240)
    require(proc.returncode == 0, f'{name}: {proc.stderr[-1500:]} {proc.stdout[-500:]}')
    decoder = json.JSONDecoder()
    report = None
    for pos, char in enumerate(proc.stdout):
        if char != '{':
            continue
        try:
            candidate, end = decoder.raw_decode(proc.stdout, pos)
        except ValueError:
            continue
        if isinstance(candidate, dict) and candidate.get('status') == 'PASS':
            report = candidate
            break
    require(report is not None, f'Missing PASS report: {name}')
    if name.startswith('release_slh'):
        require(report.get('relaxed_floor_bytes') == FORS, 'Published FORS floors differ')
    return {'sha256': expected, 'status': 'PASS'}


def upper_hull(points):
    hull = []
    for x, y in points:
        while len(hull) >= 2:
            a, b = hull[-2]
            c, d = hull[-1]
            if (c - a) * (y - b) < (d - b) * (x - a):
                break
            hull.pop()
        hull.append((x, y))
    return hull


def expect_unsat(solver, condition):
    solver.push()
    solver.add(condition)
    result = solver.check()
    solver.pop()
    require(result == z3.unsat, f'Capacity proof returned {result}')


def certificate():
    points = [(d, (CAP - DISCLOSE * d) // REFERENCE) for d in range(CAP // DISCLOSE + 1)]
    hull = upper_hull(points)
    nd, nr = z3.Ints('disclosures references')
    solver = z3.SolverFor('QF_LIA')
    solver.set(timeout=20000)
    solver.add(nd >= 0, nr >= 0, DISCLOSE * nd + REFERENCE * nr <= CAP)
    require(hull[0] == points[0] and hull[-1] == points[-1], 'Incomplete count range')
    expect_unsat(solver, nd > hull[-1][0])
    for x, y in hull:
        require(x >= 0 and y >= 0 and DISCLOSE*x + REFERENCE*y <= CAP, 'Infeasible vertex')
    for (x, y), (u, v) in zip(hull, hull[1:]):
        # A count above this line would invalidate an edge of the certificate.
        expect_unsat(solver, (u-x)*(nr-y) > (v-y)*(nd-x))

    # Section through the two-dimensional envelope at reference ratio 1.
    require(hull[0][1] <= ALLOWANCE, 'References alone exhaust the allowance')
    boundary, tight = min(((ALLOWANCE-r)/d, (d, r)) for d, r in hull if d)
    brute = min((ALLOWANCE-r)/d for d, r in points if d)
    require(brute == boundary, 'Hull and full count enumeration disagree')
    p, q = boundary.numerator, boundary.denominator
    expect_unsat(solver, 5*(p*nd + q*nr) > 6*HONEST*q)
    td, tr = tight
    require(td > 0 and td*boundary + tr == ALLOWANCE, 'Missing equality witness')
    # At a positive disclosure count the same witness exceeds the allowance
    # for every strictly larger disclosure ratio with reference ratio fixed.
    return {'upper_hull_counts': hull, 'z3_edges_proved': len(hull)-1,
            'reference_ratio_for_section': 1, 'max_disclosure_ratio': str(boundary),
            'binding_counts': tight, 'binding_charged_wu': td*DISCLOSE + tr*REFERENCE,
            'budget_in_stock_verifications': str(ALLOWANCE)}


def archive_section(result):
    d, r = result['binding_counts']
    pairs = ', '.join(f'({x}, {y})' for x, y in result['upper_hull_counts'])
    return (f'{MARK}\n== Falcon FE-1 fixed charges and verification capacity\n\n'
            'Turn 1155 established that a charge derived from local CPU timing can give '
            'different validators different block-validity decisions. B7 remains open. '
            'The release model assigns fixed floors of 1,483 WU per disclosure and '
            '1,446 WU per reference. It gives the two paths the full 4,000,000 WU. '
            'Transaction and block overhead can only reduce the available weight.\n\n'
            'Let each path have a measured or otherwise justified upper bound on its CPU '
            'cost, in units of one stock Falcon verification on the same machine. For each '
            'pair below, multiply the disclosure count by its CPU bound and the reference '
            'count by its CPU bound. Every sum must be at most 13,836/5. The pairs are '
            'the vertices of the integer count envelope. Z3 checked every upper edge.\n\n'
            f'Disclosure and reference counts, respectively: {pairs}.\n\n'
            f'With the reference cost fixed at one stock verification, the largest covered '
            f'disclosure ratio is exactly {result["max_disclosure_ratio"]}. Equality occurs '
            f'at {d} disclosures and {r} references in the weight model. These counts '
            'establish a boundary for the model. A serialized block has additional weight. '
            'Deployment still needs platform evidence for both paths and accounting for '
            'other block work. Host timing is an input to tariff review only.\n\n'
            'Turn 1141 mined a 2,592-WU fixture. Turn 1151 tested a fresh 2,586-WU '
            'fixture whose reserved tapleaf version failed mempool preflight at all three '
            'nodes. FE-1-aware peer relay remains unverified.\n')


def update_draft(section):
    original = DRAFT.read_bytes()
    block = section.encode('utf-8')
    if MARK.encode() in original:
        require(original.count(MARK.encode()) == 1 and block in original, 'Archive section differs')
        return 'already current'
    candidate = original + b'\n\n' + block
    with tempfile.TemporaryDirectory() as build:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as src:
            stage = Path(src.name)
        try:
            stage.write_bytes(candidate)
            output = Path(build) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage), str(output)],
                           cwd=ROOT, check=True, timeout=180)
            require(output.read_bytes().startswith(b'%PDF-'), 'Missing Typst preview')
            require(DRAFT.read_bytes() == original, 'Archival draft changed during verification')
            os.chmod(stage, stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(stage, DRAFT)
        finally:
            stage.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    require(digest(PDF) == PUBLIC_HASH, 'Public v0.7 digest mismatch')
    result = certificate()
    replays = {name: replay(name, sha) for name, sha in REPLAYS.items()}
    report = {'status': 'PASS', 'capacity': result, 'formal_replays': replays,
              'reproduced_slh_fors_floor_bytes': FORS, 'public_v07_sha256': PUBLIC_HASH,
              'z3_version': z3.get_version_string(), 'source_sha256': digest(Path(__file__)),
              'scope': 'Fixed prices, integer counts, additive upper bounds on Falcon work. Hardware bounds and other block work require separate evidence.'}
    report['draft'] = update_draft(archive_section(result)) if args.update_draft else 'check only'
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
