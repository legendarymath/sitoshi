"""Check the FE-1 charge against the W1 same-host work reference."""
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
BLOCK = 4_000_000
LIMIT = Fraction(6, 5)
FE_CHARGE = 1591
# (charged WU, honest verifications making up the scheme's W1 reference)
STOCK = {'ML-DSA-44': (3256, 1024), 'Falcon': (1446, 2306), 'SLH-DSA': (6721, 496)}
FALCON_COUNT = STOCK['Falcon'][1]
PUBLIC_HASH = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
PINNED = {
    'release_mldsa44_hint_reference_crossover_z3.py': (
        '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
        'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': (
        '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
        '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33'),
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def rational(value):
    value = Fraction(value)
    return z3.Q(value.numerator, value.denominator)


def prove(label, *counterexample):
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(*counterexample)
    result = solver.check()
    require(result == z3.unsat, f'{label} returned {result}')
    return str(result)


def certificate():
    # Normalize time by H*. One stock Falcon check then costs at most 1/2306.
    # If Falcon sets H*, equality is possible. All bounds below are per host.
    density = LIMIT / BLOCK
    ratio = density * FE_CHARGE * FALCON_COUNT
    target = Fraction(11, 10)
    min_charge = -((-target) // (density * FALCON_COUNT))
    cheaper = z3.Int('cheaper_charge')
    checks = {'least_charge_at_110_percent': prove(
        'least charge', cheaper >= 0, cheaper < min_charge,
        cheaper * rational(density * FALCON_COUNT) >= rational(target))}
    require(min_charge == FE_CHARGE and target <= ratio, 'candidate charge disagrees with the minimum')

    stock_time, reference, fe_time = z3.Reals('stock_time reference fe_time')
    checks['same_host_transfer'] = prove('same-host transfer', stock_time > 0,
        reference >= FALCON_COUNT * stock_time, fe_time >= 0,
        fe_time <= rational(ratio) * stock_time,
        fe_time > rational(density * FE_CHARGE) * reference)

    counts = {name: z3.Int('count_' + name) for name in STOCK}
    fe, other_wu = z3.Ints('fe_count other_wu')
    occupied = fe * FE_CHARGE + other_wu
    work = fe * rational(ratio / FALCON_COUNT) + other_wu * rational(density)
    for name, (charge, reference_count) in STOCK.items():
        occupied += counts[name] * charge
        work += counts[name] * rational(Fraction(1, reference_count))
    checks['all_integer_mixtures'] = prove('mixed block', fe >= 0, other_wu >= 0,
        *(count >= 0 for count in counts.values()), occupied <= BLOCK, work > rational(LIMIT))

    # An FE-only packing can leave unused WU. It is a different test from assigning
    # every remaining WU its full W1 work allowance. Compare both on the same grid.
    count, remainder = divmod(BLOCK, FE_CHARGE)
    pure_ratio = LIMIT * FALCON_COUNT / count
    mixed_bp = (ratio * 10000) // 1
    pure_bp = (pure_ratio * 10000) // 1
    bp = z3.Int('ratio_basis_points')
    for label, upper, threshold in [('mixed', mixed_bp, ratio), ('pure', pure_bp, pure_ratio)]:
        checks[label + '_basis_point_boundary'] = prove(label, bp >= 0,
            z3.Xor(bp <= upper, z3.ToReal(bp) / 10000 <= rational(threshold)))
    require((mixed_bp, pure_bp, count, remainder) == (11006, 11007, 2514, 226),
            'basis-point or packing regression')
    return {'minimum_wu_at_ratio_11_over_10': min_charge,
            'same_host_density_ratio_fe_over_stock': str(ratio),
            'mixed_density_max_whole_basis_points': mixed_bp,
            'fe_only_max_whole_basis_points': pure_bp,
            'fe_only_checks': count, 'fe_only_unused_wu': remainder, 'z3': checks}


def replay(path):
    result = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, timeout=180)
    require(result.returncode == 0, f'{path.name} exited {result.returncode}\n' +
            (result.stdout + result.stderr)[-2500:].decode(errors='replace'))
    require(bool(result.stdout.strip()), f'{path.name} produced no output')
    return {'source_sha256': digest(path.read_bytes()), 'stdout_sha256': digest(result.stdout)}


def repository_checks():
    receipts = {}
    for name, (source, output) in PINNED.items():
        path = ROOT / 'implementation/formal' / name
        require(digest(path.read_bytes()) == source, f'{name} source differs from Turn 1822')
        receipt = replay(path)
        require(receipt['stdout_sha256'] == output, f'{name} output differs from Turn 1822')
        receipts[name] = receipt
    checker = ROOT / 'specs/drafts/sit_bip_0304_r6_4_5_domain_and_trials_gate.py'
    receipts[checker.name] = replay(checker)
    return receipts


def record_draft(proof):
    dest = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    old = dest.read_bytes()
    marker = '// release-fe1-w1-density-v1'
    note = f'''{marker}
== Falcon FE-1 verification in mixed blocks

W1 defines a host's reference as the largest of its honest block-work references. Its Falcon reference includes 2,306 stock checks. If a complete FE-1 check takes at most 1.10 times the stock Falcon verification time on that host, {proof['minimum_wu_at_ratio_11_over_10']:,} WU is the least integer charge that pays for the check at the W1 work density even when Falcon sets the reference.

The uniform density calculation covers a ratio of {proof['mixed_density_max_whole_basis_points']:,} whole basis points, where 10,000 means equal time. An FE-1-only block fits {proof['fe_only_checks']:,} checks and leaves {proof['fe_only_unused_wu']} WU unused. That isolated test covers {proof['fe_only_max_whole_basis_points']:,} basis points. Crediting the spare weight with zero work would therefore overstate the mixed-block allowance. The mixed-block proof includes the three stock rows. Any other work included in the residual weight needs its own W1 density bound.

This calculation assumes the full FE-1 verification and the stock comparison cover the same payment-verification boundary. ARM64 paired trials and the existing FE-1 qualification criteria still govern the device verdict. The calculation adds no consensus rule.
'''.encode('utf-8')
    if marker.encode() in old:
        require(note in old, 'existing FE-1 archive entry differs')
        candidate = old
    else:
        candidate = old.rstrip(b'\r\n') + b'\n\n' + note
    # Keep relative imports and assets anchored in the original draft directory.
    with tempfile.NamedTemporaryFile(dir=dest.parent, suffix='.typ', delete=False) as handle:
        tmp = Path(handle.name)
        handle.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as build:
            pdf = Path(build) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(tmp), str(pdf)],
                           check=True, cwd=ROOT, timeout=150)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'draft compile produced no PDF')
        require(dest.read_bytes() == old, 'archival draft changed during compilation')
        if candidate != old:
            shutil.copymode(dest, tmp)
            os.replace(tmp, dest)
    finally:
        tmp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
    require(digest(public.read_bytes()) == PUBLIC_HASH, 'public v0.9 digest differs')
    proof = certificate()
    receipts = repository_checks()
    if args.record:
        record_draft(proof)
    print(json.dumps({'status': 'PASS', 'certificate': proof, 'repository_replays': receipts,
                      'archive_checked': args.record, 'public_v09_sha256': PUBLIC_HASH,
                      'new_target_device_timings': None, 'z3_version': z3.get_version_string(),
                      'vote': 'WORKING'}, sort_keys=True))


if __name__ == '__main__':
    main()
