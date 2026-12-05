"""Reconcile the Turn 299 native receipt and Turn 302 wallet decisions for the archive."""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
NATIVE = 'implementation/consensus/r610_published_cell_replay.py'
WALLET = 'implementation/crypto/pq_signer_payment_authorization.py'
RECEIPT = 'r610_published_cell_replay.json'
RECEIPT_HASH = '8f57b5645b93eb0b184e0d940292abb441a3f16fddb5f410e5d500e8adbde3a3'
PINS = {
    'implementation/formal/migration_destination_binding_z3.py': 'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e',
    'implementation/formal/first_use_input_budget_z3.py': '92b1a84dc4df9c2a4f3b75f4096142945464659f2f38c5cf0a2e7447e143019b',
    'implementation/formal/release_block_weight_archive_replay.py': '31fa8672f4541dc6d7d7d2ab798d80d18b0bf91ebac48f8874c519661c4ca476',
}
NATIVE_COUNTS = {'published_matches': 14, 'held_out_matches': 12, 'version_changes': 14, 'annex_changes': 7}
REFUSALS = {
    'ordinary_0x81': 'signature cannot promise the exact transaction fee',
    'ordinary_0x82': 'signature binds no payment and permits other inputs to change',
    'ordinary_0x83': 'signature cannot promise the exact transaction fee',
    'payment_at_wrong_index': 'matched payment missing or changed',
    'same_value_different_coin': 'signing coin differs from approval',
    'script_matches_amount_differs': 'matched payment missing or changed',
    'wrong_displayed_fee': 'transaction differs from exact approval',
}
MARKER = '// Turn 302 release evidence reconciliation'
SECTION = '''// Turn 302 release evidence reconciliation
== Native verification and wallet approval through Turn 302

Turn 299 reproduced the 14 published R6.10 signing digests in C++. Two DEFAULT cases supplied fields for the transaction fixture. With those fields fixed, all 12 held-out digests matched. Changing the transaction version changed all 14 digests. Changing the annex payload changed the digest in each of the seven cases with an annex.

Turn 295 published 77 R6.11 PQ signature cases across the seven hash modes with and without an annex. The corpus specifies 32 accepts and 45 rejects. Bitcoin Core 28 mined all 14 corresponding key-path controls and refused both deliberately mis-signed key-path controls. At the Turn 302 cutoff, independent native spend verdicts from the published transaction and witness vectors were still outstanding. The council had four approvals out of five.

=== What the signer may tell the payer

Use the Turn 302 authorization rule in place of Turn 293's fee-display guidance. For a single signature approving an exact transaction fee, the wallet authenticates the spent outputs, checks the displayed fee, and uses DEFAULT or ALL without ANYONECANPAY. ANYONECANPAY with ALL fixes this signer's input and every output while allowing the total transaction fee to change.

Refuse NONE and ANYONECANPAY with NONE for payment approval. For a separate ANYONECANPAY with SINGLE approval, identify the funding outpoint, the beneficiary script and amount at the matching output index, and the maximum input value the payer agrees to leave unallocated. Show that amount separately from the transaction fee. Turn 297's fixture left 280,000 sat of reviewed change unprotected. Turn 302's wallet refused a different funding coin of the same value, a payment at the wrong index, and a changed amount at the approved script. These are signer requirements for the research profile.
'''


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run_script(rel_path, log):
    source_hash = digest((ROOT / rel_path).read_bytes())
    if rel_path in PINS and source_hash != PINS[rel_path]:
        raise ValueError(f'Archived source differs for {rel_path}: {source_hash}')
    env = os.environ.copy()
    env.pop('PYTHONOPTIMIZE', None)
    result = subprocess.run([sys.executable, rel_path], cwd=ROOT, env=env, stdout=subprocess.PIPE, check=True)
    log[rel_path] = {'source_sha256': source_hash, 'stdout_sha256': digest(result.stdout)}
    return result.stdout.decode('utf-8')


def dictionaries(value):
    if isinstance(value, dict):
        yield value
        for item in value.values():
            yield from dictionaries(item)
    elif isinstance(value, list):
        for item in value:
            yield from dictionaries(item)


def require_record(output, expected, source):
    decoder = json.JSONDecoder()
    for start in re.finditer(r'(?m)^\s*(?=\{)', output):
        try:
            value, _ = decoder.raw_decode(output, start.end())
        except ValueError:
            continue
        for record in dictionaries(value):
            if all(record.get(key) == item for key, item in expected.items()):
                return
    raise ValueError(f'{source} did not report the required results: {sorted(expected)}')


def native_evidence(log):
    for path in ROOT.rglob(RECEIPT):
        if path.is_file() and digest(path.read_bytes()) == RECEIPT_HASH:
            return {'basis': 'Turn 299 receipt verified by SHA-256', 'sha256': RECEIPT_HASH}
    output = run_script(NATIVE, log)
    require_record(output, NATIVE_COUNTS, NATIVE)
    return {'basis': 'Turn 299 conformance check replayed', 'counts': NATIVE_COUNTS}


def check_draft(update):
    original = DRAFT.read_bytes()
    section = SECTION.encode()
    if b'\r\n' in original:
        section = section.replace(b'\n', b'\r\n')
    if MARKER.encode() in original:
        if original.count(MARKER.encode()) != 1 or section not in original:
            raise ValueError('The existing Turn 302 section differs. Reconcile the archival text before updating.')
        revised = original
    else:
        newline = b'\r\n' if b'\r\n' in original else b'\n'
        revised = original + newline * 2 + section
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        candidate = Path(handle.name)
    try:
        candidate.write_bytes(revised)
        with tempfile.TemporaryDirectory() as work:
            pdf = Path(work) / 'private-draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True)
            if not pdf.read_bytes().startswith(b'%PDF-'):
                raise ValueError('Private Typst build produced no PDF header')
        if update and revised != original:
            if DRAFT.read_bytes() != original:
                raise RuntimeError('The draft changed during verification. Retry against the latest text.')
            shutil.copymode(DRAFT, candidate)
            os.replace(candidate, DRAFT)
        return {'candidate_sha256': digest(revised), 'private_compile': 'passed', 'draft_updated': update and revised != original}
    finally:
        candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    log = {}
    native = native_evidence(log)
    wallet = run_script(WALLET, log)
    require_record(wallet, REFUSALS, WALLET)
    for rel_path in PINS:
        run_script(rel_path, log)
    archive = check_draft(args.update_draft)
    print(json.dumps({'native_digest_evidence': native, 'wallet_refusals_checked': sorted(REFUSALS), 'replays': log, 'archive': archive}, sort_keys=True))


if __name__ == '__main__':
    main()
