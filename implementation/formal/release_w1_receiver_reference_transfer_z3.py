"""Check the reference-block assumption shared by W1 and the SR-1H timing panel."""
import argparse
from fractions import Fraction as F
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
BLOCK = 4_000_000
DEBIT = 1_280_000
TARGET = F(6, 5)
# W1 classes: charged WU per check, honest checks per scheme-specific block.
CLASSES = {'ML-DSA-44': (3256, 1024), 'Falcon-512': (1446, 2306),
           'SLH-DSA-SHA2-128s': (6721, 496)}
PUBLIC_SHA = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': (
        '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
        'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': (
        '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
        '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33')}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def q(x):
    x = F(x)
    return z3.RealVal(f'{x.numerator}/{x.denominator}')


def prove(name, assumptions, violation):
    solver = z3.Solver()
    solver.set(timeout=30000)
    solver.add(*assumptions, violation)
    result = solver.check()
    require(result == z3.unsat, f'{name}: expected unsat, got {result}')
    return str(result)


def certificate():
    capacity = BLOCK // DEBIT
    residual = F(BLOCK - capacity * DEBIT, BLOCK)
    # The earlier panel's ordinary remainder costs one P per full block.
    limit_over_p = (TARGET - residual) / capacity
    # W1 permits the ordinary remainder to cost up to 6/5 H* per full block.
    limit_over_h = TARGET * F(DEBIT, BLOCK)
    crossover = limit_over_p / limit_over_h
    require((capacity, limit_over_p, limit_over_h, crossover) ==
            (3, F(29, 75), F(48, 125), F(145, 144)), 'reference constants differ')

    checks = {}
    # Set P = 1. H* is then the host's dimensionless ratio H*/P.
    h = z3.Real('honest_block_over_p')
    checks['transfer_iff'] = prove('reference crossover', [h >= 1],
        (q(limit_over_p) <= q(limit_over_h) * h) != (h >= q(crossover)))

    # For the mixed-block proof set H* = 1. A stock check costs at most
    # 1 / honest_count because H* is at least that scheme's own anchor.
    counts = [z3.Int(f'count_{i}') for i in range(len(CLASSES))]
    ordinary_wu = z3.Int('other_ordinary_wu')
    charged = ordinary_wu
    work = ordinary_wu * q(TARGET / BLOCK)
    for count, (name, (charge, honest_count)) in zip(counts, CLASSES.items()):
        checks[name] = prove(name, [], q(F(1, honest_count)) > q(TARGET * charge / BLOCK))
        charged += count * charge
        work += count * q(F(1, honest_count))
    for envelopes in range(capacity + 1):
        conditions = [ordinary_wu >= 0, charged + envelopes * DEBIT <= BLOCK]
        conditions.extend(count >= 0 for count in counts)
        checks[f'mixed_block_{envelopes}'] = prove(f'mix {envelopes}', conditions,
            work + envelopes * q(limit_over_h) > q(TARGET))

    # Sharpness concerns only the declared density allowance. It does not
    # assume there is a measured transaction attaining that density.
    receiver = z3.Real('receiver_over_h')
    remainder_work = TARGET * F(BLOCK - DEBIT, BLOCK)
    checks['density_boundary'] = prove('one envelope and full-density remainder',
        [receiver >= 0], (receiver + q(remainder_work) <= q(TARGET)) !=
        (receiver <= q(limit_over_h)))
    return {'old_limit_over_P': str(limit_over_p), 'density_limit_over_Hstar': str(limit_over_h),
            'transfer_floor_Hstar_over_P': str(crossover), 'solver_checks': checks}


def replay():
    result = {}
    for name, (expected_source, expected_output) in REPLAYS.items():
        path = Path(__file__).with_name(name)
        source = digest(path.read_bytes())
        require(source == expected_source, f'{name}: source differs from Turn 1813')
        child = subprocess.run([sys.executable, str(path)], cwd=ROOT, stdout=subprocess.PIPE,
                               check=True, timeout=120)
        output = digest(child.stdout)
        require(output == expected_output, f'{name}: stdout differs from Turn 1813')
        result[name] = {'source_sha256': source, 'stdout_sha256': output}
    return result


MARK = '// release-w1-receiver-reference-transfer'
SECTION = '''

// release-w1-receiver-reference-transfer
= Which reference block pays for recovery verification?

The proposed SR-1H debit charges at least 1,280,000 WU per envelope. Three envelopes leave 160,000 WU of a 4,000,000 WU block. Turn 1813 assigned ordinary work in that remainder the average density of the reference block, whose verification time is P. At that density, three complete receivers can each use 29/75 of P while total work stays within 1.2 times P.

W1 uses the largest of four same-host reference times: P and the honest ML-DSA-44, Falcon-512 and SLH-DSA-SHA2-128s block times. Call that maximum H-star. If ordinary work can consume 1.2 times H-star per full block, each recovery envelope has a sufficient allowance of 48/125 of H-star. The earlier ceiling of 29/75 of P fits this allowance exactly when H-star divided by P is at least 145/144. Below that crossover, a measured receiver can still qualify by meeting the allowance directly. The boundary is exact for the stated ordinary-work density model. Whether transactions attain that density is a separate measurement.

The release check covers every integer mixture of the three W1 signature classes at 3,256, 1,446 and 6,721 WU per check, together with zero through three envelopes. The receiver allowance must cover the complete validation path at each admitted claim count on the same host as the reference measurements. Turn 1811 measured 54.62 ms for streamed column reconstruction on one core. Turn 1813 supplied synthetic claim-count fixtures and reported no hardware panel. SR1-F50 remains open.
'''


def archive():
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    body = original.decode('utf-8')
    if MARK in body:
        require(body.count(MARK) == 1 and SECTION.strip() in body, 'archival section differs')
        return 'already recorded'
    with tempfile.TemporaryDirectory(dir=draft.parent) as directory:
        # Compile a sibling of the draft so relative Typst includes resolve identically.
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as f:
            candidate = Path(f.name)
        try:
            candidate.write_bytes(original + SECTION.encode('utf-8'))
            shutil.copymode(draft, candidate)
            pdf = Path(directory) / 'draft-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)],
                           cwd=ROOT, check=True, timeout=180)
            require(pdf.is_file() and pdf.stat().st_size > 0, 'empty draft compile')
            require(draft.read_bytes() == original, 'draft changed during compile')
            os.replace(candidate, draft)
        finally:
            candidate.unlink(missing_ok=True)
    return 'recorded after draft compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
    public_hash = digest(public.read_bytes())
    require(public_hash == PUBLIC_SHA, 'public v0.9 digest mismatch')
    proof = certificate()
    replays = replay()
    archived = archive() if args.archive else 'read-only verification'
    print(json.dumps({'status': 'PASS', 'certificate': proof, 'repository_replays': replays,
                      'public_v09_sha256': public_hash, 'archive': archived,
                      'z3_version': z3.get_version_string(), 'vote': 'WORKING',
                      'scope': 'Conditional W1 accounting. No new hardware timing.'}, sort_keys=True))


if __name__ == '__main__':
    main()
