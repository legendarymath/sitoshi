"""Check the evidence needed to attribute a detached approval to a mined witness."""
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

from z3 import Bool, BoolSort, Function, Int, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.5.pdf'
PUBLIC_SHA = 'a2b4eecabc563b9d50d2738589db2390c55da209c84bac4a76f4d4de0c53ec85'
MARK = '// release-editor: mined-approval-evidence-t765'
SECTION = '''// release-editor: mined-approval-evidence-t765
== What proves that the approved witness was mined?

A wallet restoring SIT-BIP-0103 funding enrollment can identify the funding body by its txid. A detached approval scoped to the exact signed transaction makes a more specific claim. To establish that claim for a particular block, verify the approval against the independently enrolled key, recover the wtxid it authenticates, and compare it with the wtxid authenticated for that transaction in that block. Record the block hash with the result. A claim about the active chain also requires checking that block's membership in the active chain at the time of review.

Turn 764 admitted a Taproot payment with either a 64-byte default signature or a 65-byte explicit ALL signature. Both encodings had the same txid. Their 94-byte stripped body gave weights of 444 and 445 WU, respectively, and virtual sizes of 111 and 112 vB. Turn 765 tested both mining orders on Core 28 and separately recorded the stripped body length and the witness identifiers. These were native Taproot payments with detached post-quantum approvals.

If authenticated block witness evidence is missing, record the mined-witness comparison as unknown. The wallet can still verify its archived approval against its saved signed transaction. In the two-witness model, the same saved transaction and approval are compatible with either mining outcome. A matching or differing wtxid from the named block settles which outcome occurred, assuming valid block evidence and collision-resistant hashes.
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def expect(constraints, expected):
    solver = Solver()
    solver.add(*constraints)
    actual = solver.check()
    require(actual == expected, f'expected {expected}, got {actual}')
    return str(actual)


def reconcile_sizes():
    # Turn 764 Core observations. The last field is the admitted virtual size.
    observed = [('DEFAULT', 64, 162, 111), ('ALL', 65, 163, 112)]
    stripped = Int('common_stripped_bytes')
    constraints = [stripped > 0]
    rows = []
    for mode, sig_bytes, total, vsize in observed:
        # Marker, flag, one-byte item count and one-byte item length.
        body = total - (4 + sig_bytes)
        weight = 3 * body + total
        require(body == 94 and (weight + 3) // 4 == vsize, f'wire reconciliation failed for {mode}')
        symbolic_weight = 3 * stripped + total
        constraints.extend([4 * (vsize - 1) < symbolic_weight, symbolic_weight <= 4 * vsize])
        rows.append(dict(mode=mode, signed_bytes=total, stripped_bytes=body, weight_wu=weight, vsize=vsize))
    # Independent route using only the two observed total sizes and rounded vsizes.
    expect([*constraints, stripped == 94], sat)
    expect([*constraints, stripped != 94], unsat)
    return rows


def check_receipt_scope():
    # One body, two distinct valid witness IDs. False and True select those IDs.
    # The approval has already verified. A block receipt, when supplied, is
    # authenticated for the named block. Neither prerequisite is proved by Z3.
    approved, cached, mined = (Bool(name) for name in ('approved', 'cached', 'mined'))
    cache_only = Function('classify_from_approval_and_cache', BoolSort(), BoolSort(), BoolSort())
    with_receipt = Function('classify_from_approval_and_block', BoolSort(), BoolSort(), BoolSort())
    cache_requirements = []
    receipt_requirements = []
    false_matches = false_misses = 0
    for approval, wallet, block in itertools.product((False, True), repeat=3):
        truth = approval == block
        cache_requirements.append(cache_only(approval, wallet) == truth)
        receipt_requirements.append(with_receipt(approval, block) == truth)
        if approval == wallet and not truth:
            false_matches += 1
        if approval != wallet and truth:
            false_misses += 1
    require((false_matches, false_misses) == (2, 2), 'cache classification controls failed')
    # For the very same cached bytes and approval, either mining result is possible.
    fixed = [approved, cached]
    return {
        'fixed_cache_mined_match': expect([*fixed, mined == approved], sat),
        'fixed_cache_mined_mismatch': expect([*fixed, mined != approved], sat),
        'perfect_cache_only_classifier_exists': expect(cache_requirements, unsat),
        'perfect_authenticated_receipt_classifier_exists': expect(receipt_requirements, sat),
        'cache_equality_false_matches': false_matches,
        'cache_equality_false_misses': false_misses,
        'modeled_states': 8,
    }


def archive():
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    if MARK in text:
        require(text.count(MARK) == 1 and SECTION in text, 'existing archival section differs')
        return 'already present'
    candidate = original + b'\n\n' + SECTION.encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.mined-approval-', suffix='.typ', delete=False) as handle:
        staged = Path(handle.name)
    try:
        staged.write_bytes(candidate)
        shutil.copymode(DRAFT, staged)
        with tempfile.TemporaryDirectory() as tmp:
            preview = Path(tmp) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(preview)], cwd=ROOT, check=True)
            require(preview.read_bytes().startswith(b'%PDF-'), 'Typst preview missing PDF header')
        require(DRAFT.read_bytes() == original, 'draft changed during preview; retry against current source')
        os.replace(staged, DRAFT)
    finally:
        staged.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    migration = ROOT / 'implementation/formal/migration_destination_binding_z3.py'
    subprocess.run([sys.executable, str(migration)], cwd=ROOT, check=True)
    sizes = reconcile_sizes()
    receipts = check_receipt_scope()
    digest = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    require(digest == PUBLIC_SHA, 'published v0.5 digest mismatch')
    draft = archive() if args.archive else 'verification only'
    print(json.dumps({'result': 'PASS', 'external_migration_replay_exit': 0, 'turn_764_wire_reconciliation': sizes, 'sit_bip_0103_and_detached_approval_model': receipts, 'public_v05_sha256': digest, 'draft': draft, 'scope': 'Core observations come from Turns 764 and 765. The model varies the cached witness independently of the mined witness. It makes no prediction about which version a Core wallet RPC returns.'}))


if __name__ == '__main__':
    main()
