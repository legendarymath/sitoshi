"""Check the v1.2 fee example and the scope of the matched-load work bound."""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
FREEZE = ROOT / 'specs/drafts/sit_bip_0002_r6_5_f_v12_charge_freeze.py'
BEGIN = '// BEGIN release-v12-key-reference-and-work-scope'
END = '// END release-v12-key-reference-and-work-scope'
PRICES = {'Falcon': 1471, 'ML-DSA': 3907, 'SLH-DSA': 28105}
BLOCK = 4_000_000
HONEST = 2306


def require(condition, message):
    if not condition:
        raise ValueError(message)


def public_digest():
    pdf = RELEASES / 'Sitoshi-PQ-BTC-v1.1.pdf'
    manifest = (RELEASES / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig')
    entries = [line for line in manifest.splitlines() if pdf.name in line]
    require(len(entries) == 1, 'Expected one v1.1 manifest entry')
    hashes = re.findall(r'(?i)\b[0-9a-f]{64}\b', entries[0])
    actual = hashlib.sha256(pdf.read_bytes()).hexdigest()
    require(len(hashes) == 1 and hashes[0].lower() == actual, 'Public v1.1 digest mismatch')
    require(actual.startswith('095d62f49f1b'), 'Unexpected v1.1 release identity')
    return actual


def replay_freeze():
    run = subprocess.run([sys.executable, str(FREEZE)], cwd=ROOT, capture_output=True,
                         text=True, timeout=90)
    if run.returncode:
        raise RuntimeError((run.stdout + '\n' + run.stderr)[-3000:])
    require(any(line.rstrip().endswith('| failed []') for line in run.stdout.splitlines()),
            'Missing successful R6.5.F receipt')


def decide(solver, expected, description):
    solver.set(timeout=10000)
    result = solver.check()
    require(result == expected, f'{description}: expected {expected}, got {result}')


def key_reference():
    message = hashlib.sha256(b'Sitoshi v1.2 release accounting fixture').digest()
    with oqs.Signature('ML-DSA-44') as signer:
        key = signer.generate_keypair()
        signature = signer.sign(message)
        require(signer.verify(message, signature, key), 'Fresh ML-DSA payment digest failed')
    require((len(key), len(signature)) == (1312, 2420), 'Unexpected ML-DSA-44 sizes')
    require(253 <= len(key) <= 65535, 'Fixture requires a three-byte CompactSize')
    serialized_key = b'\xfd' + len(key).to_bytes(2, 'little') + key
    # The reference input total is the archived Turn 2104 fixture input. The
    # serialized public key is measured afresh. Both witness item counts fit one byte.
    reference = 2658
    disclosure = reference + len(serialized_key)
    require(disclosure == 3973, 'Disclosure weight differs from Turn 2104')
    savings = {}
    for floor, expected in ((3256, 717), (3834, 139), (PRICES['ML-DSA'], 66)):
        savings[floor] = max(disclosure, floor) - max(reference, floor)
        require(savings[floor] == expected, f'Charged saving changed at {floor} WU')
    # Prove the full fee-difference curve at every nonnegative integer floor.
    floor = z3.Int('per_check_floor')
    actual = z3.If(disclosure >= floor, disclosure, floor) - z3.If(reference >= floor, reference, floor)
    curve = z3.If(floor <= reference, len(serialized_key), z3.If(floor < disclosure, disclosure - floor, 0))
    solver = z3.Solver()
    solver.add(floor >= 0, actual != curve)
    decide(solver, z3.unsat, 'Key-reference saving at arbitrary floor')
    return len(serialized_key), savings


def matched_work():
    # Work is measured in Falcon checks under the matched reference load.
    # Each row's aggregate work is conditional on its measured density <= 1.
    # FE-1 and SR-1 have no row in the underlying three-scheme timing panel.
    counts = [z3.Int(f'checks_{i}') for i in range(len(PRICES))]
    work = [z3.Real(f'falcon_units_{i}') for i in range(len(PRICES))]
    solver = z3.Solver()
    charged = []
    for price, count, units in zip(PRICES.values(), counts, work):
        charged.append(price * count)
        solver.add(count >= 0, units >= 0, PRICES['Falcon'] * units <= price * count)
    solver.add(z3.Sum(charged) <= BLOCK)
    solver.push()
    solver.add(*(count == 1 for count in counts), *(units == 1 for units in work))
    decide(solver, z3.sat, 'Positive three-scheme fixture')
    solver.pop()
    solver.add(PRICES['Falcon'] * z3.Sum(work) > BLOCK)
    decide(solver, z3.unsat, 'Work above the conditional mixed-block ceiling')
    ceiling = Fraction(BLOCK, PRICES['Falcon'] * HONEST)
    require(ceiling < Fraction(6, 5), 'Conditional ceiling exceeds the council cap')
    return ceiling


def archive_note(wire, savings, ceiling):
    return f'''{BEGIN}
== ML-DSA key reuse and the v1.2 verification prices

Turn 2104 measured a 3,973 WU ML-DSA-44 disclosure input and a 2,658 WU reference input. Omitting the 1,312-byte public key and its three-byte length saves {wire:,} relay bytes. Applying the larger of the input weight and the per-check price gives charged savings of {savings[3256]} WU at 3,256 WU, {savings[3834]} WU at 3,834 WU, and {savings[3907]} WU at the frozen 3,907 WU price. These figures apply to the Turn 2104 input layout with the same payment and signature size.

Turn 2127 froze the verification prices at 1,471 WU for padded Falcon, 1,641 WU for FE-1, 3,907 WU for ML-DSA-44 and 28,105 WU for SLH-DSA-128s. Turn 2129 divided sibling-loaded work by an idle Falcon baseline. Turn 2137 found that all 24 reported exceedances fell within the 1.2× cap when Falcon was timed under matched load.

For the Falcon, ML-DSA and SLH-DSA rows, assume that each row uses at most one matched-load Falcon check of CPU work per 1,471 charged WU. At 4,000,000 WU, division by the 2,306-check honest reference gives a mixed-block upper bound of {float(ceiling):.6f}×. Turn 2136 measured the supporting densities on four physical cores of one host. Applying the bound to other processors requires new measurements. FE-1 and SR-1 require their own work evidence.
{END}
'''


def verify_draft(note, apply):
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    newline = '\r\n' if b'\r\n' in original else '\n'
    section = note.replace('\n', newline).encode('utf-8')
    if BEGIN in text or END in text:
        require(text.count(BEGIN) == text.count(END) == 1 and section in original,
                'Existing archival section differs; preserve it for editorial review')
        candidate = original
    else:
        candidate = original + (newline * 2).encode() + section
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='release_v12_', suffix='.typ', delete=False) as tmp:
        source = Path(tmp.name)
    try:
        source.write_bytes(candidate)
        source.chmod(DRAFT.stat().st_mode & 0o777)
        with tempfile.TemporaryDirectory() as out:
            pdf = Path(out) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)],
                           cwd=ROOT, check=True, timeout=90)
            require(pdf.stat().st_size > 0, 'Empty archival proof copy')
        if candidate == original:
            return 'already present'
        if not apply:
            return 'preview compiled'
        require(DRAFT.read_bytes() == original, 'Archival draft changed during verification')
        os.replace(source, DRAFT)
        return 'updated'
    finally:
        source.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    digest = public_digest()
    replay_freeze()
    wire, savings = key_reference()
    ceiling = matched_work()
    state = verify_draft(archive_note(wire, savings, ceiling), args.update_draft)
    print(json.dumps({'status': 'PASS', 'public_v1_1_sha256': digest, 'R65F_replay': 'PASS',
                      'reference_weight_source': 'Turn 2104', 'omitted_witness_bytes': wire,
                      'charged_saving_WU_by_floor': savings, 'fee_curve_counterexample': 'unsat',
                      'matched_mixture_counterexample': 'unsat', 'conditional_ceiling': str(ceiling),
                      'timing_evidence': 'archived Turns 2136 and 2137', 'archive': state}, sort_keys=True))


if __name__ == '__main__':
    main()
