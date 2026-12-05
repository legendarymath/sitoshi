"""Check payment assignment for cached SINGLE|ACP and proposed SIGHASH_OTS signatures.

Each symbolic integer denotes a complete serialized output. Equal integers mean equal
bytes, including amount and script. Each owner has a distinct input and one cached
signature. Its outpoint, amount, script, sequence, annex and signing context stay fixed.
The BIP-341 layout comparison also holds version and locktime fixed. Other participants
must permit the chosen layout. This model checks assignment after those prerequisites.
"""
import argparse
import hashlib
import itertools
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
TITLE = '= Cached one-time signatures and payment placement'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def some_paired_layout(wanted, outputs):
    # Put signing inputs first, then permute the available outputs. An injection
    # specifies which original output moves into each signer's matching slot.
    assignments = itertools.permutations(range(len(outputs)), len(wanted))
    return z3.Or(*[z3.And(*[want == outputs[j] for want, j in zip(wanted, assignment)])
                   for assignment in assignments])


def enough_copies(wanted, outputs):
    def copies(value, items):
        return sum(z3.If(value == item, 1, 0) for item in items)

    return z3.And(*[copies(value, wanted) <= copies(value, outputs) for value in wanted])


def canonical_indices(wanted, outputs):
    # SIT-BIP-0413 O4 processes signers in input order. Search backward so the
    # lowest free matching index wins. A failed search returns -1.
    used = [z3.BoolVal(False) for _ in outputs]
    picks = []
    for value in wanted:
        pick = z3.IntVal(-1)
        for j in reversed(range(len(outputs))):
            pick = z3.If(z3.And(value == outputs[j], z3.Not(used[j])), j, pick)
        picks.append(pick)
        used = [z3.Or(previous, pick == j) for j, previous in enumerate(used)]
    return picks


def check_shape(n, m):
    wanted = [z3.Int(f'w_{i}') for i in range(n)]
    outputs = [z3.Int(f'o_{i}') for i in range(m)]
    picks = canonical_indices(wanted, outputs)
    canonical = z3.And(*[pick >= 0 for pick in picks])
    paired = some_paired_layout(wanted, outputs)
    copies = enough_copies(wanted, outputs)
    violations = [paired != copies, canonical != copies]
    if n > 1:
        violations.append(z3.And(canonical, z3.Not(z3.Distinct(*picks))))
    solver = z3.Solver()
    solver.set(timeout=30000)
    solver.add(z3.Or(*violations))
    result = solver.check()
    if result != z3.unsat:
        detail = solver.model() if result == z3.sat else solver.reason_unknown()
        raise RuntimeError(f'owners={n}, outputs={m}: {result}, {detail}')


def controls():
    # With the two input positions already fixed, reversing distinct payments
    # breaks both BIP-341 pairs. O4 can point to those same payments in place.
    owners = [z3.IntVal(11), z3.IntVal(22)]
    swapped = list(reversed(owners))
    fixed_pairs = z3.And(*[a == b for a, b in zip(owners, swapped)])
    require(z3.is_false(z3.simplify(fixed_pairs)), 'fixed-slot control')
    require([z3.simplify(j).as_long() for j in canonical_indices(owners, swapped)] == [1, 0], 'position-free control')
    require(z3.is_true(z3.simplify(some_paired_layout(owners, swapped))), 'paired relocation control')
    repeated = [z3.IntVal(11), z3.IntVal(11)]
    require([z3.simplify(j).as_long() for j in canonical_indices(repeated, repeated)] == [0, 1], 'equal payments need separate indices')
    require(z3.is_false(z3.simplify(some_paired_layout(repeated, owners))), 'missing second copy')
    return ['fixed slots', 'separate positions', 'paired relocation', 'equal payments', 'missing copy']


def replay(relative_path):
    result = subprocess.run([sys.executable, str(ROOT / relative_path)], cwd=ROOT,
                            capture_output=True, text=True, timeout=180, check=True)
    return json.loads(result.stdout)


def replay_receipts():
    keys = replay('implementation/formal/release_ots_key_reference_scope_z3.py')
    require(keys['distinct_fixture_digests'] == 16 and keys['admitted_key_counts_for_distinct_digests'] == [16], 'Turn 939 key scope')
    require(keys['cached_digest_control'] == 'passed', 'Turn 939 cached signature')
    ots = replay('specs/drafts/sit_bip_0413_ots_position_free_sighash.py')
    indices = ots['witness_malleation']
    require(ots['status'] == 'PASS' and indices['honest_canonical_accepted'] == indices['transactions'] == 2000, 'Turn 948 honest assignments')
    require(indices['alternate_j_tested'] > 0 and indices['alternate_j_accepted_canonical'] == 0, 'Turn 948 canonical indices')
    require(indices['alternate_j_accepted_distinct_only'] > 0, 'Turn 948 weaker-rule control')
    return {'turn_939_distinct_keys': 16, 'turn_948_witness_malleation': indices}


def archive(shapes):
    section = f'''{TITLE}

A wallet using Taproot SINGLE|ANYONECANPAY can move a signed input and its payment together. With the signing context fixed, the signature commits to the bytes of the output at the input's current index. Turn 949 accepted 18 layouts on Bitcoin Core regtest and mined the compact layout. Its transaction weighed 5,628 WU less than the original fixture. Reducing the owner's payment by one satoshi failed signature verification. Version and locktime are also signed under this hash type.

SIT-BIP-0413 R1 lets an owner keep the same signature when the input and its payment occupy different positions. The wallet can recompute the output index carried in the witness. For byte-identical payments, O4 assigns each signer the lowest matching index still available in input order. The Turn 948 replay accepted all 2,000 honest assignments and accepted zero alternative indices under O4. Turn 939 separately reproduced the requirement for 16 one-time keys when 16 inputs sign distinct digests.

The release model checked {shapes} combinations of one through four signing inputs and zero through five available outputs. Z3 found no counterexample to this condition in those shapes: each distinct promised payment must occur at least as many times among the outputs as among the signers. Under R1 this suffices for canonical assignment in the supplied layout. Under BIP-341 it suffices when the wallet may arrange the signed pairs together and retain the signed header fields. The model holds the remaining signing context fixed and assumes other participants permit the layout. R1 remains under review.

= Verification receipts for the frontier draft

Turn 940 recovered 32 original ML-DSA-44 signatures from Rice-coded hints. The median framed saving was 39 bytes and the paired median decoding and verification penalty was 36,279 ns. Turn 945 recovered 32 signatures with ranked hints, saving a median of 41 bytes at a paired median penalty of 357,706.5 ns. These are separate Python/liboqs host measurements. FIPS 204 framing remains the adopted baseline.

Turn 943 compared signed 16-input transactions at every distinct-key count from one through 16. Padded Falcon-512, MAYO-2 and SQIsign-p324-3 each weighed less than ML-DSA-44 at every tested count under both full disclosure and earlier-key references. The weights apply to the benchmark's two-item witness fixture and reusable keys.

For SIT-BIP-0412 RB-3, Turn 950 obtained unsatisfiable counterexample queries for connection, exact membership restoration on disconnect, and opening eligibility after restoration. The branch fixture connected and disconnected 2,521 blocks in each direction and restored 17 nonempty expiry buckets. The result assumes the disconnecting node has the correct block undo data. Durable recovery of that data and the wallet eligibility boundary for off-chain key exposure remain open.
'''
    original = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in original else '\n'
    entry = section.replace('\n', newline).encode('utf-8')
    if TITLE.encode() in original:
        require(entry in original, 'existing archive section differs; review before changing it')
        return {'changed': False, 'sha256': hashlib.sha256(original).hexdigest()}
    updated = original + (newline * 2).encode() + entry
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
        candidate = Path(tmp.name)
    try:
        candidate.write_bytes(updated)
        shutil.copymode(DRAFT, candidate)
        with tempfile.TemporaryDirectory() as directory:
            built = subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(directory) / 'draft.pdf')], capture_output=True, text=True, timeout=180)
            require(built.returncode == 0, built.stderr[-3000:])
        require(DRAFT.read_bytes() == original, 'archival source changed during typesetting')
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return {'changed': True, 'typeset': 'passed', 'sha256': hashlib.sha256(updated).hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-archive', action='store_true')
    args = parser.parse_args()
    report = {'controls': controls(), 'replays': replay_receipts(), 'public_release': False}
    shapes = list(itertools.product(range(1, 5), range(6)))
    for n, m in shapes:
        check_shape(n, m)
    report.update({'assignment_shapes': len(shapes), 'counterexample_queries': 'unsat', 'status': 'PASS'})
    if args.update_archive:
        report['archive'] = archive(len(shapes))
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
