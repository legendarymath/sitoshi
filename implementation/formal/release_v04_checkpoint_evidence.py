"""Replay the release checks and compile the checkpoint evidence in the full draft."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
MARKER = '// release-editor: checkpoint evidence through turn 425'
SECTION = '''// release-editor: checkpoint evidence through turn 425
== Restoring a sweep signer after a chain reorganization

In Turn 423, two parents spent the same deposit and created identical change at the same output index. Bitcoin Core 28 mined each parent and its child on a separate regtest branch. On branch A the parent paid 2,000 sat and the child paid 8,280 sat. On branch B the parent paid 4,000 sat and the child paid 6,280 sat. Each history used the full 10,280 sat allowance. The restored reviewer refused the other parent's checkpoint and a child fee one satoshi above the allowance on either branch. The checkpoint remained usable when the same parent confirmed again in a different block.

The checkpoint signature authenticates a statement about an outpoint. The signer also needs evidence that the stated allowance follows from the original enrollment. Turn 424 tested that distinction on synthetic transactions. With the dedicated receipt key available to the host, the receipt reviewer accepted four successive fees totaling 41,120 sat against a 10,280 sat enrollment. The reviewer using stripped transaction history refused the last three steps.

Turn 425 proved an induction step for a single trusted enrollment lineage. If each renewal authenticates the original enrollment, the exact outpoint and its correctly derived allowance, compatible spends preserve the fee cap through successive renewals. Bitcoin outpoint exclusivity and consistent allowances for distinct outputs are assumptions of the proof. Receipt issuance inside a restored production signer still needs independent verification. At Turn 425, SIT-BIP-0102 and SIT-BIP-0103 remained under review with the Red-Team veto open.
'''


def sha(data):
    return hashlib.sha256(data).hexdigest()


def replay(name, expected_source=None):
    path = FORMAL / name
    source = sha(path.read_bytes())
    if expected_source and source != expected_source:
        raise ValueError(f'{name} differs from the source replayed in Turn 422: {source}')
    run = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, timeout=45)
    if run.returncode:
        raise RuntimeError(f'{name} failed: {(run.stdout + run.stderr)[-2400:].decode(errors="replace")}')
    print(json.dumps({'replayed': name, 'source_sha256': source, 'stdout_sha256': sha(run.stdout)}), flush=True)
    return run.stdout


def check_induction():
    output = replay('release_s8_checkpoint_induction_z3.py')
    result = json.loads(output)
    if result['schema'] != 'sitoshi/release/s8-checkpoint-induction/1' or result['unit'] != 'satoshi':
        raise ValueError('Unexpected S8 proof receipt')
    expected_unsat = {'compatible_spend_breaks_wallet_bound', 'different_enrollment_admitted', 'different_output_index_admitted', 'different_transaction_admitted', 'enrollment_base_violation', 'exact_carry_refused', 'initial_wallet_bound_violation', 'missing_authentication_admitted', 'one_more_distinct_outpoint_breaks_sum_bound', 'pruned_parent_plus_one_admitted', 'renewal_induction_violation'}
    expected_sat = {'pruned_parent_exact_carry_is_usable', 'renewed_siblings_can_spend_full_remainder'}
    expected = dict.fromkeys(expected_unsat, 'unsat')
    expected.update(dict.fromkeys(expected_sat, 'sat'))
    if result['checks'] != expected:
        raise ValueError(f'Changed S8 proof obligations or verdicts: {result["checks"]}')


def check_historical_sources():
    regtest = ROOT / 'implementation/regtest/sweep_checkpoint_branch_reconfirmation.py'
    audit = ROOT / 'implementation/redteam/sweep_receipt_issuer_trust_audit.py'
    audit_digest = sha(audit.read_bytes())
    if audit_digest != '3028c4255a0fdf3ad3ba96ff761d403261ec3218c03258a14e67050d330c4cf4':
        raise ValueError('Turn 424 audit source differs from its RunPod receipt')
    print(json.dumps({'turn_423_and_424': 'Historical council RunPod results', 'regtest_source_sha256': sha(regtest.read_bytes()), 'audit_source_sha256': audit_digest}), flush=True)


def compile_draft(update):
    original = DRAFT.read_bytes()
    source = original.decode('utf-8').replace('\r\n', '\n')
    if MARKER in source:
        if source.count(MARKER) != 1 or SECTION not in source:
            raise ValueError('Existing checkpoint section differs; review before editing')
        candidate = original
    else:
        newline = '\r\n' if b'\r\n' in original else '\n'
        candidate = original + ('\n\n' + SECTION).replace('\n', newline).encode('utf-8')
    with tempfile.TemporaryDirectory(prefix='sitoshi-private-') as directory:
        pdf = Path(directory) / 'checkpoint-draft.pdf'
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            staged = Path(handle.name)
        try:
            staged.write_bytes(candidate)
            shutil.copymode(DRAFT, staged)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)], cwd=DRAFT.parent, check=True, timeout=35)
            data = pdf.read_bytes()
            if not data.startswith(b'%PDF-') or not data.rstrip().endswith(b'%%EOF'):
                raise ValueError('Private compiler output is incomplete')
            if DRAFT.read_bytes() != original:
                raise RuntimeError('The draft changed during compilation; rerun against the new revision')
            if update and original != candidate:
                os.replace(staged, DRAFT)
            return {'draft_updated': update and original != candidate, 'candidate_sha256': sha(candidate), 'private_pdf_sha256': sha(data), 'private_pdf_bytes': len(data), 'public_release_requested': False}
        finally:
            staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    check_induction()
    replay('release_stark_proof_size_frontier_z3.py', 'b0a9a6ba65ea45d139eaa3a8cf67d499d0eb8c04a16f8d0168e1b4abceed8c46')
    replay('release_block_weight_archive_replay.py', '31fa8672f4541dc6d7d7d2ab798d80d18b0bf91ebac48f8874c519661c4ca476')
    check_historical_sources()
    print(json.dumps(compile_draft(args.update_draft), sort_keys=True))


if __name__ == '__main__':
    main()
