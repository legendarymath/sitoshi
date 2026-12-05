"""Verify fee attribution for a fee-only sponsor child and archive the council evidence."""
import argparse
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
ARCHIVES = {
    'benchmarks/sweep_exhausted_cap_sponsorship.json': 'aa34fbe3192abea8dcda6bcaf4e5021179e51a4fec5623a582070eedd2e86e30',
    'benchmarks/sweep_sponsor_peer_relay.json': 'b02bbb4622c3e544106a02c21f0f1d4898984b6ee0695648bd9a90ede08a065a',
    'implementation/redteam/sweep_r7_frozen_rollback_audit.py': '8a91bc29b625ebc816307b03563ea18dbd57277050aa1403eec3ab876f315a37',
    'specs/drafts/sit_bip_0103_r7_liveness_gate.py': '89a28f71dac624e70960e93e025f1f9152cf9c8f534fc9b32eb4a5bf79fd9dd6',
}
REPLAYS = {
    'migration_destination_binding_z3.py': (
        'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e',
        '5e52846b6dcae9cdd4c455185051b600c8bf197b82948f9f26730b4ecaa2e59d'),
    'release_0103_replacement_fee_z3.py': (
        '52c392c75d092210c5888b5a6e4db0284e40a095e7370cf6e25484ac3b00a2ff',
        'b2dc9b5ab880358541d18b097e292308b351185073bb45b02da88147e03fa903'),
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require_digest(data, expected, label):
    actual = sha(data)
    if actual != expected:
        raise ValueError(f'{label}: expected {expected}, got {actual}')
    return actual


def verify_records():
    for name, expected in ARCHIVES.items():
        data = (ROOT / name).read_bytes()
        require_digest(data, expected, name)
        if name.endswith('.json'):
            json.loads(data)
    receipts = {}
    for name, (source_pin, output_pin) in REPLAYS.items():
        path = ROOT / 'implementation/formal' / name
        require_digest(path.read_bytes(), source_pin, name)
        run = subprocess.run([sys.executable, '-B', str(path)], cwd=ROOT,
                             stdout=subprocess.PIPE, check=True, timeout=180)
        receipts[name] = require_digest(run.stdout, output_pin, name + ' stdout')
    return receipts


def fee_proof():
    # Each wallet's child outputs are its own change. There are no gifts,
    # recipient payments, third owners, or unclassified inputs in this model.
    wallet, sponsor, fee = z3.Ints('wallet_inputs sponsor_inputs child_fee')
    returned, refund = z3.Ints('wallet_change sponsor_change')
    debit, parent, remaining = z3.Ints('proposed_debit wallet_parent_fee remaining')
    feasible = z3.And(wallet >= 0, sponsor >= 0, fee >= 0, fee <= wallet + sponsor)

    def balanced(wchange, schange):
        return z3.And(wchange >= 0, wchange <= wallet,
                      schange >= 0, schange <= sponsor,
                      wallet + sponsor == wchange + schange + fee)

    low = z3.If(fee > sponsor, fee - sponsor, 0)
    high = z3.If(fee < wallet, fee, wallet)
    actual = wallet - returned
    bounds = z3.And(debit >= low, debit <= high)
    recorded = {}

    def check(name, expected, *conditions):
        solver = z3.Solver()
        solver.set(timeout=10000)
        solver.add(feasible, *conditions)
        result = solver.check()
        if result != expected:
            detail = solver.model() if result == z3.sat else result
            raise AssertionError(f'{name}: expected {expected}, got {detail}')
        recorded[name] = str(result)

    check('feasible_fee_has_empty_interval', z3.unsat, low > high)
    check('balanced_child_outside_interval', z3.unsat, balanced(returned, refund),
          z3.Or(actual < low, actual > high))
    check('interval_member_has_no_constructed_change_pair', z3.unsat, bounds,
          z3.Not(balanced(wallet - debit, sponsor - (fee - debit))))
    check('upper_bound_approval_exceeds_remaining_allowance', z3.unsat,
          parent >= 0, remaining >= 0, parent + high <= remaining,
          balanced(returned, refund), parent + actual > remaining)
    check('upper_endpoint_cannot_realize_over_budget_family', z3.unsat,
          parent >= 0, remaining >= 0, parent + high > remaining,
          returned == wallet - high, refund == sponsor - (fee - high),
          z3.Not(z3.And(balanced(returned, refund), parent + actual > remaining)))
    check('full_wallet_change_leaves_sponsor_paying_wrong_fee', z3.unsat,
          balanced(returned, refund), returned == wallet, sponsor - refund != fee)
    for wallet_debit in (0, 2000, 4000):
        check(f'synthetic_4000_sat_child_wallet_pays_{wallet_debit}', z3.sat,
              wallet == 4000, sponsor == 4000, fee == 4000,
              balanced(returned, refund), actual == wallet_debit)
    return recorded


def enumerate_change():
    cases = 0
    for wallet in range(8):
        for sponsor in range(8):
            for fee in range(wallet + sponsor + 1):
                observed = {wallet - returned for returned in range(wallet + 1)
                            for refund in range(sponsor + 1)
                            if wallet + sponsor - returned - refund == fee}
                predicted = set(range(max(0, fee - sponsor), min(fee, wallet) + 1))
                if observed != predicted:
                    raise AssertionError((wallet, sponsor, fee, observed, predicted))
                cases += 1
    return cases


MARKER = '// Release evidence: sponsored sweep fee attribution, council turns 481-483'
SECTION = '''
== Sponsored confirmation and the sweep allowance

Turn 483 submitted two version 3 packages to one Bitcoin Core 28 node. A second node received both packages over its peer connection, selected both for its block template and mined both. In the first package the parent paid zero and the child paid 4,000 sat. In the control each transaction paid 2,000 sat. The origin node refused the zero-fee parent when submitted alone. These observations establish peer relay and confirmation for the tested packages.

A signer that charges a fee to a particular wallet also needs to know which inputs and returned outputs belong to it. Consider a child that pays only a fee and returns change to the two contributing wallets. Let W and S be the child input values belonging to the sweep wallet and sponsor respectively, F the child fee, and R the change returned to the sweep wallet. Assume complete ownership information and that neither wallet receives a transfer from the other. The sweep wallet contributes `W - R` sat to the child fee. If only W, S and F are known, every integer contribution from `max(0, F - S)` through `min(F, W)` is possible. Add the sweep wallet's parent fee to that contribution before comparing it with its remaining allowance. A sponsor can pay the entire child fee when the sweep wallet recovers its full child input value. The RunPod receipt checks the interval endpoints and every intermediate amount in the integer model. The peer benchmark records the package outcome separately.

== Sweep signature and restoration evidence

Turn 482 captured one public key, message and signature at the ML-DSA-44 provider call on the R7-to-0102 path. An independent host verifier checked that vector in a fresh process. The key measured 1,312 bytes and the signature measured 2,420 bytes. The capture ends at the provider call. End-to-end acceptance after restore and durable signature release remain open.

Turn 481 matched all 14 frozen R7 outcomes, then recorded 328,960 sat from one deposit against the 10,280-sat allowance after stale-state restoration. This met the freeze's reopen condition. The proposed S22 funding-origin check held the tested restoration cases to 10,280 sat in the host fixture. The veto remains open pending integration of S22 or an equivalent rule, restoration vectors that distinguish the rule, and the corresponding Bitcoin Core wallet runs. Frozen R7 S20 checks zero-value change.
'''


def archive_draft(update):
    original = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in original else '\n'
    addition = ('\n\n' + MARKER + '\n' + SECTION.strip() + '\n').replace('\n', newline).encode()
    if MARKER.encode() in original:
        if original.count(addition) != 1 or original.count(MARKER.encode()) != 1:
            raise ValueError('Existing archival section differs from verified text')
        candidate = original
    else:
        candidate = original + addition
    # Keep the temporary source beside the draft to preserve relative imports.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.fee-attribution-',
                                     suffix='.typ', delete=False) as handle:
        source = Path(handle.name)
    try:
        source.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'private-preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)],
                           cwd=ROOT, check=True, timeout=180)
            with pdf.open('rb') as rendered:
                if rendered.read(5) != b'%PDF-':
                    raise ValueError('Private draft did not render as PDF')
        if DRAFT.read_bytes() != original:
            raise RuntimeError('Draft changed during verification')
        if update and candidate != original:
            shutil.copymode(DRAFT, source)
            os.replace(source, DRAFT)
        return {'candidate_sha256': sha(candidate), 'applied': update,
                'changed': update and candidate != original}
    finally:
        source.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    replays = verify_records()
    proofs = fee_proof()
    cases = enumerate_change()
    draft = archive_draft(args.update_draft)
    print(json.dumps({'schema': 'sitoshi/release/sponsored-sweep-fee-attribution/1',
                      'source_sha256': sha(Path(__file__).read_bytes()),
                      'z3_version': z3.get_version_string(), 'solver_checks': proofs,
                      'enumerated_input_and_fee_cases': cases, 'archive_pins': ARCHIVES,
                      'replayed_stdout_sha256': replays, 'private_draft': draft,
                      'scope': 'Two owners, fee-only child, complete ownership classification, no transfers between owners. Core package evidence is checksum-reconciled from Turns 479 and 483.',
                      'public_release_requested': False}, sort_keys=True))


if __name__ == '__main__':
    main()
