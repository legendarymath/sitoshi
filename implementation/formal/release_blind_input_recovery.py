"""Recover the exact Turn 324 inputs and record the scope of the Turn 330 audit.

Run without arguments to verify the stored fixture, two formal models and the
block-weight archive. --archive also preserves the fixture and updates the draft.
The fixture contains inputs only. This program produces no spend verdicts.
"""

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
LIVE = DRAFT.parent / 'sit_bip_0002_r615_blind_inputs.json'
EXPECTED = 'cdaeda2834c2acc6f6aa34b2ce9c820f92e8e970f1d1ea832d6bb4ca4d9f53e6'
FIXTURE = Path(__file__).resolve().parent / 'fixtures' / f'r615-{EXPECTED}.json.gz'
CHECKS = ('migration_destination_binding_z3.py', 'first_use_input_budget_z3.py',
          'release_block_weight_archive_replay.py')
FIELDS = {'row_id', 'signed_tx_hex', 'spent_outputs', 'input_index'}
MARKER = '// Release evidence: blind P2MR inputs and Turn 330 coverage'
SECTION = '''
= Independent verification of P2MR spends

Turn 324 recorded 46 accepts and 69 rejects across 115 signed spends. The producer separated the answers from the transaction inputs. Turn 332 identified the exact input file by its SHA-256. The compressed release fixture recovers that file byte for byte. Its uncompressed SHA-256 is

`cdaeda2834c2acc6f6aa34b2ce9c820f92e8e970f1d1ea832d6bb4ca4d9f53e6`.

Six of the 12 incomplete verifiers tested in Turn 330 agreed with every verdict on those 115 inputs. The omissions included the check that binds the public key to the spent leaf and the check that binds the leaf to the previous output's Merkle root. The Red-Team added 12 carrier controls, five cases from Turn 325 and two cases from a further tree. The reference matched all 134 answers. Each of the 12 incomplete verifiers missed at least one. The separate 123-case result from Turn 325 used a different corpus.

Turn 331 stopped before independent native verification because its R6.14 input bundle was missing. The 115-input fixture preserves the R6.15 evidence. The outstanding release receipt must identify the inputs used for the additional 19 cases and report independently computed native verdicts across the expanded coverage. The digest above identifies only the original 115 inputs.

== Wallet signing evidence

Turn 328 reproduced 15 deterministic ML-DSA-44 signatures and seven deterministic SLH-DSA-SHA2-128s signatures using the software providers and public NIST fixtures. Turn 327 had separately confirmed 15 and seven randomized signatures, respectively. These measurements cover the specified signing inputs and software providers. Physical-device signing qualification remains open.

Turn 329 checked the R6.13 per-outpoint signer ledger against 25 wallet decisions (13 sign and 12 refuse). Under the tested 10,000-satoshi approval, eight inputs exposed at most 10,000 satoshis with the ledger, compared with 80,000 under separate per-signature limits. At a retirement depth of six blocks the grid found no excess exposure for reorganizations of up to five blocks. The bound depends on device shares summing to the owner's budget and on the documented restore restriction. This is wallet signing policy.
'''


def sha(data):
    return hashlib.sha256(data).hexdigest()


def input_tables(value):
    if isinstance(value, list):
        if len(value) == 115 and all(isinstance(r, dict) and set(r) == FIELDS for r in value):
            yield value
    elif isinstance(value, dict):
        for child in value.values():
            yield from input_tables(child)


def verify_bytes(raw):
    if sha(raw) != EXPECTED:
        raise ValueError('Uncompressed input SHA-256 differs from the Turn 332 receipt')
    tables = list(input_tables(json.loads(raw)))
    if len(tables) != 1:
        raise ValueError('Expected one 115-row blind input table')
    return len(tables[0])


def check_archive():
    raw = gzip.decompress(FIXTURE.read_bytes())
    verify_bytes(raw)
    return raw


def preserve(raw):
    FIXTURE.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=FIXTURE.parent, delete=False) as handle:
        staged = Path(handle.name)
    try:
        staged.write_bytes(gzip.compress(raw, compresslevel=9, mtime=0))
        if gzip.decompress(staged.read_bytes()) != raw:
            raise ValueError('Compressed fixture failed byte-for-byte recovery')
        try:
            os.link(staged, FIXTURE)
        except FileExistsError:
            pass
        if check_archive() != raw:
            raise ValueError('Installed release fixture differs from the verified input')
    finally:
        staged.unlink(missing_ok=True)


def replay(name):
    script = Path(__file__).resolve().with_name(name)
    run = subprocess.run([sys.executable, str(script)], cwd=ROOT,
                         stdout=subprocess.PIPE, check=True, timeout=90)
    return {'source_sha256': sha(script.read_bytes()), 'stdout_sha256': sha(run.stdout)}


def update_draft():
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    addition = MARKER + '\n' + SECTION
    if MARKER in text and addition not in text:
        raise ValueError('Existing archival section differs. Preserve the editorial revision.')
    candidate = original if addition in text else original + ('\n' + addition).encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        source = Path(handle.name)
        handle.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as directory:
            hashes = []
            for name in ('first.pdf', 'second.pdf'):
                pdf = Path(directory) / name
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)],
                               check=True, cwd=ROOT, timeout=45,
                               env={**os.environ, 'SOURCE_DATE_EPOCH': '946684800'})
                rendered = pdf.read_bytes()
                if not rendered.startswith(b'%PDF-'):
                    raise ValueError('Private Typst output lacks a PDF header')
                hashes.append(sha(rendered))
            if hashes[0] != hashes[1]:
                raise ValueError('Private PDF digests differ')
        if DRAFT.read_bytes() != original:
            raise RuntimeError('Draft changed during verification. Rerun against the latest draft.')
        if candidate != original:
            source.chmod(DRAFT.stat().st_mode & 0o777)
            os.replace(source, DRAFT)
        return {'draft_sha256': sha(candidate), 'private_pdf_sha256': hashes[0]}
    finally:
        source.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    if FIXTURE.exists():
        raw = check_archive()
        origin = FIXTURE
    elif args.archive:
        raw = LIVE.read_bytes()
        origin = LIVE
    else:
        raise FileNotFoundError(f'Missing {FIXTURE}. Use --archive with the original inputs present.')
    count = verify_bytes(raw)
    checks = {name: replay(name) for name in CHECKS}
    receipt = {'input_source': str(origin.relative_to(ROOT)), 'rows': count,
               'uncompressed_sha256': EXPECTED, 'replayed': checks,
               'independent_native_spend_verdicts_from_this_check': 0}
    if args.archive:
        preserve(raw)
        receipt['draft'] = update_draft()
    if check_archive() != raw:
        raise ValueError('Final recovery check failed')
    receipt['recoverable_fixture'] = str(FIXTURE.relative_to(ROOT))
    receipt['compressed_bytes'] = FIXTURE.stat().st_size
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()
