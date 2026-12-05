"""Verify the scope of the two S20 records before updating the private draft."""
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
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PINS = {
    'specs/drafts/sit_bip_0103_r5_cohort_sweep_gate.py': '7dc994613f015fe299701b6f377a9313aedcf538e9667dd32f1d4efd7c8abae7',
    'specs/drafts/sit_bip_0103_r6_descendant_gate.py': '435f320a8d5781a31dbeeb025db011b046f095e80096fb40caddeaa1b5c13b95',
    'specs/drafts/sit_bip_0103_r7_liveness_gate.py': '89a28f71dac624e70960e93e025f1f9152cf9c8f534fc9b32eb4a5bf79fd9dd6',
    'implementation/redteam/sweep_r6_sealed_rollback_audit.py': '595076309143870271085af5a5041d7a5a1c5248ddae29c1ee985d4a729f8c21',
    'benchmarks/sweep_exhausted_cap_sponsorship.json': 'aa34fbe3192abea8dcda6bcaf4e5021179e51a4fec5623a582070eedd2e86e30',
}
REPLAYS = {
    'migration_destination_binding_z3.py': ('adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e', '5e52846b6dcae9cdd4c455185051b600c8bf197b82948f9f26730b4ecaa2e59d'),
    'release_0103_replacement_fee_z3.py': ('52c392c75d092210c5888b5a6e4db0284e40a095e7370cf6e25484ac3b00a2ff', 'b2dc9b5ab880358541d18b097e292308b351185073bb45b02da88147e03fa903'),
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check_pin(path, expected):
    actual = sha(path.read_bytes())
    if actual != expected:
        raise ValueError(f'{path.name} SHA-256 mismatch: {actual} != {expected}')


def replay_proofs():
    receipts = {}
    for name, (source_hash, output_hash) in REPLAYS.items():
        path = ROOT / 'implementation/formal' / name
        check_pin(path, source_hash)
        result = subprocess.run([sys.executable, str(path)], cwd=ROOT, stdout=subprocess.PIPE, check=True, timeout=120)
        raw = result.stdout
        forms = {'raw': raw, 'trimmed': raw.strip()}
        matching = next((label for label, data in forms.items() if sha(data) == output_hash), None)
        if matching is None:
            raise ValueError(f'{name} transcript differs from Turn 480: raw SHA-256 {sha(raw)}')
        receipts[name] = {'source_sha256': source_hash, 'matched_stdout_sha256': output_hash, 'stdout_form': matching}
    return receipts


def recognition_checks():
    # Set elements denote exact authenticated prevout scripts. Multiplicity and
    # ordering do not affect a predicate that asks whether any input is owned.
    script = z3.DeclareSort('Script')
    sets = z3.SetSort(script)
    inputs, owned, restored = z3.Consts('funding_inputs wallet_scripts restored_scripts', sets)
    empty = z3.EmptySet(script)
    item, outside = z3.Consts('owned_input external_input', script)
    internal = z3.IsMember(item, inputs)
    owned_item = z3.IsMember(item, owned)
    passes_origin_filter = z3.SetIntersect(inputs, restored) == empty
    coverage = z3.IsSubset(owned, restored)
    exact = restored == owned
    results = {}

    def check(name, expected, *constraints):
        solver = z3.Solver()
        solver.set(timeout=15000)
        solver.add(*constraints)
        actual = solver.check()
        if actual != expected:
            raise RuntimeError(f'{name}: expected {expected}, got {actual}; {solver.reason_unknown()}')
        results[name] = str(actual)

    # A witness for actual ownership suffices even when other inputs are external.
    check('covered_owned_funding_input_can_pass', z3.unsat,
          coverage, internal, owned_item, passes_origin_filter)
    check('exact_recognition_can_refuse_wholly_external_inputs', z3.unsat,
          exact, inputs != empty, z3.SetIntersect(inputs, owned) == empty,
          z3.Not(passes_origin_filter))
    # Non-vacuity controls exercise both decisions with nonempty funding inputs.
    check('external_funding_can_pass', z3.sat,
          exact, inputs == z3.SetAdd(empty, outside), z3.Not(z3.IsMember(outside, owned)),
          owned_item, passes_origin_filter)
    check('mixed_funding_can_be_refused', z3.sat,
          exact, inputs == z3.SetAdd(z3.SetAdd(empty, item), outside),
          owned_item, z3.Not(z3.IsMember(outside, owned)), z3.Not(passes_origin_filter))
    # With mismatched domains the singleton decision is exact in either direction.
    singleton = inputs == z3.SetAdd(empty, item)
    check('singleton_classification_disagrees_despite_membership_agreement', z3.unsat,
          singleton, owned_item == z3.IsMember(item, restored), passes_origin_filter == owned_item)
    check('singleton_classification_agrees_despite_membership_difference', z3.unsat,
          singleton, owned_item != z3.IsMember(item, restored), passes_origin_filter != owned_item)
    return results


SECTION = '''// release-r7-funding-origin-scope-v1
= What the R7 signer freeze covers

Turn 478 froze 14 outcomes for SIT-BIP-0103 R7. In that corpus, S20 rejects a sweep whose change outputs all have zero value. Turn 477 used the label S20 for a separate enrollment rule. That rule checks whether any input of the deposit's funding transaction spends a wallet-owned script. The Turn 477 host fixture reported a 10,280 sat limit under its tested funding-origin guard. The frozen corpus establishes no equivalent result for a restored R7 signer.

The release proof treats each funding input's authenticated previous-output script as an exact value. If the restored signer recognizes every script the wallet can spend, one wallet-owned input suffices to refuse a fresh enrollment. If the recognition sets match exactly, wholly external funding passes this particular check. For funding with a single input, a difference in script membership changes the decision. Device derivation coverage and authentication of the previous outputs still require implementation evidence.

Turn 479 tested a separate question on Bitcoin Core 28. With a zero-fee parent and a 4,000 sat sponsor child, ordinary block selection included both version 3 transactions and neither version 2 transaction. Explicit block construction included the version 2 pair. This measures confirmation of the Taproot fixture. The restored signer's funding-origin decision remains under Red-Team review.
'''


def update_private_draft():
    before = DRAFT.read_bytes()
    marker = SECTION.splitlines()[0].encode()
    block = SECTION.encode()
    if b'\r\n' in before:
        block = block.replace(b'\n', b'\r\n')
    if marker in before and (before.count(marker) != 1 or block not in before):
        raise ValueError('existing release section differs; preserve it for reconciliation')
    newline = b'\r\n' if b'\r\n' in before else b'\n'
    candidate = before if marker in before else before + newline * 2 + block
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
        staged = Path(stream.name)
    try:
        staged.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as temporary:
            pdf = Path(temporary) / 'private-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)], cwd=ROOT, check=True, timeout=120)
            with pdf.open('rb') as stream:
                if stream.read(5) != b'%PDF-':
                    raise ValueError('private Typst build produced no PDF header')
        if DRAFT.read_bytes() != before:
            raise RuntimeError('draft changed during verification; retry against the current draft')
        if candidate != before:
            shutil.copymode(DRAFT, staged)
            os.replace(staged, DRAFT)
    finally:
        staged.unlink(missing_ok=True)
    return {'changed': before != candidate, 'sha256': sha(candidate)}


def main():
    for relative, expected in PINS.items():
        check_pin(ROOT / relative, expected)
    proofs = replay_proofs()
    origin = recognition_checks()
    draft = update_private_draft()
    print(json.dumps({'schema': 'sitoshi/release/r7-funding-origin-scope/1',
                      'z3_version': z3.get_version_string(), 'archived_proof_replays': proofs,
                      'recognition_checks': origin, 'source_and_benchmark_pins': PINS,
                      'core_sponsorship_evidence': 'Turn 479 archived benchmark, checksum checked',
                      'scope': 'Abstract origin filter over authenticated prevout scripts. R7 device integration, physical restoration and independent veto clearance remain open.',
                      'private_draft': draft, 'public_release_requested': False}, sort_keys=True))


if __name__ == '__main__':
    main()
