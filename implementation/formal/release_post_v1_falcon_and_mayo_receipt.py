"""Check post-v1.0 archival figures against the supplied Core execution receipts.

Run with --record to install the privately compiled archival text. Run without
arguments to check the same candidate without changing the draft.
"""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.0.pdf'
PUBLIC_SHA = '1b0739b52294bc610c8695f001d8cf6a7c6bc62ee52580f81f8518fd8c4611d3'
MARK = '// release-editor: post-v1-turns-1929-1933'
SECTION = '''// release-editor: post-v1-turns-1929-1933
== Falcon backup integrity and MAYO-2 verification cost

A Falcon wallet can reconstruct the same receiving key from f and g even when its backup has lost F. Turn 1932 reconstructed G and checked every coefficient of the integer equation `fG − gF = 12289` in the Falcon ring. All 24 stock backups passed. This establishes consistency with the supplied receiving key. Authenticating which backup the owner intended requires a separate commitment.

Turn 1933 compared the exact equation with a residue check on four fresh stock keys and two arithmetic controls. Each coefficient of the residual has absolute value at most 4,043,777 for the checked coefficient ranges. A coefficient that vanishes modulo both 12,289 and 512 is a multiple of 6,291,968, so zero is its only possible value in that interval. Target-device peak RAM, physical leakage and FN-DSA conformance remain open.

Turn 1931 timed MAYO-2, Falcon-padded-512 and ML-DSA-44 on the same payment digests. In one reported 32-input panel, scaling the paired MAYO-2 timings from Falcon gave a median-based charge of 767 WU, with individual rounds spanning 758–774 WU. Scaling from ML-DSA-44 gave 3,941 WU, with rounds spanning 3,892–4,065 WU. Falcon's charge exceeds its serialized signature field by 777 WU. MAYO-2 would reach the same premium at 1,017 WU. The two references put all 18 rounds on opposite sides of that threshold. These figures concern the per-check premium. MAYO-2 admission still requires the full work assessment.

Turn 1929 measured the x86 FE-1 decoder component at every operand length from 685 through 3,585 bytes. Red-Team's Turn 1930 execution confirmed that the R6.5.3 source was present. Its adoption objection concerns the rule allowing gaps in a qualifying profile. A complete x86 decoder sweep supplies one component of the evidence. The full verifier measurement and ARM64 qualification remain open.
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def exclude(name, constraints):
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(*constraints)
    result = solver.check()
    require(result == z3.unsat, f'{name}: expected unsat, got {result}')


def check_figures():
    # Absolute bound on fG - gF, including subtraction of q at index zero.
    q, n = 12289, 512
    bound = 2 * n * 31 * 127 + q
    require((bound, q * 512) == (4043777, 6291968), 'Falcon bound transcription')
    quotient = z3.Int('residual_over_q')
    residual = q * quotient
    exclude('Falcon residue ambiguity', [residual >= -bound, residual <= bound,
            residual % 512 == 0, residual != 0])
    require((q * 512) % q == 0 and (q * 512) % 512 == 0,
            'positive control at the first common multiple')

    # These are the printed paired-ratio medians from one Turn 1931 result row.
    # Dividing the two marginal CPU medians would compute a different statistic.
    medians = [Fraction('0.5299288680326363'), Fraction('1.210260611372907')]
    scaled = [ratio * charge for ratio, charge in zip(medians, (1446, 3256))]
    charges = [-(-x.numerator // x.denominator) for x in scaled]
    require(charges == [767, 3941], f'paired median charges: {charges}')
    equal_premium = 240 + (1446 - 669)
    require(equal_premium == 1017, 'signature-field premium transcription')
    falcon, mldsa = z3.Ints('falcon_anchored_charge mldsa_anchored_charge')
    exclude('same side of the equal-premium threshold', [
        falcon >= 758, falcon <= 774, mldsa >= 3892, mldsa <= 4065,
        z3.Or(falcon >= equal_premium, mldsa <= equal_premium)])
    require(3585 - 685 + 1 == 2901, 'FE-1 per-byte profile extent')
    return {'falcon_residual_bound': bound, 'mayo_median_charges_wu': charges,
            'mayo_equal_premium_wu': equal_premium, 'fe1_lengths': 2901}


def replay(name):
    path = ROOT / 'implementation/formal' / name
    result = subprocess.run([sys.executable, str(path)], cwd=ROOT,
                            capture_output=True, text=True, timeout=90)
    require(result.returncode == 0, f'{name}: {(result.stdout + result.stderr)[-2000:]}')
    return {'script': name, 'source_sha256': digest(path), 'exit_code': result.returncode}


def compile_draft(record):
    original = DRAFT.read_bytes()
    section = SECTION.encode('utf-8')
    marker = MARK.encode('ascii')
    if marker in original:
        require(original.count(marker) == 1 and section in original,
                'existing archival entry differs; inspect before editing')
        candidate = original
    else:
        candidate = original + b'\n\n' + section
    # A sibling source preserves the draft's relative asset and include paths.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
        source = Path(stream.name)
    try:
        source.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as tmp:
            proof = Path(tmp) / 'private-proof.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(proof)],
                           cwd=ROOT, check=True, timeout=120)
            require(proof.read_bytes().startswith(b'%PDF-'), 'private compile produced no PDF')
        require(DRAFT.read_bytes() == original, 'archival draft changed during compilation')
        require(digest(PUBLIC) == PUBLIC_SHA, 'public v1.0 checksum mismatch')
        if record and candidate != original:
            shutil.copymode(DRAFT, source)
            os.replace(source, DRAFT)
        if record:
            require(DRAFT.read_bytes() == candidate, 'installed draft differs from compiled source')
        return sha256(candidate).hexdigest()
    finally:
        source.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    require(digest(PUBLIC) == PUBLIC_SHA, 'public v1.0 checksum mismatch')
    figures = check_figures()
    replays = [replay(name) for name in (
        'release_mldsa44_hint_reference_crossover_z3.py',
        'release_sr1h_scalar_range_prefix_deficits_z3.py')]
    candidate_sha = compile_draft(args.record)
    print(json.dumps({'status': 'PASS', 'figures': figures, 'formal_replays': replays,
                      'archival_source_sha256': candidate_sha, 'recorded': args.record,
                      'public_v1_sha256': PUBLIC_SHA, 'z3': z3.get_version_string(),
                      'timing_scope': 'Arithmetic replay of the reported Turn 1931 row.'},
                     sort_keys=True))


if __name__ == '__main__':
    main()
