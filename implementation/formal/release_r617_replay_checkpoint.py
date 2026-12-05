"""Record the Turn 343 release checkpoint and identify exact replay inputs on disk."""

import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
PUBLIC = RELEASES / 'Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
SEEDED = 'e6443d5b8e766e74adeae29e7c8c001590b703c6ade6087f54de3430cef62d09'
EXTENDED = '7add676cfe64394d1cd8c58889d16726558cd043612a29cd39a5076255372c94'
BEGIN = '// BEGIN release-editor checkpoint turn 343'
END = '// END release-editor checkpoint turn 343'

# The two Z3 programs produced these exact stdout digests on repeated Core pod runs.
# The block archive checker validates benchmark values internally. Its run report varies.
CHECKS = {
    'migration_destination_binding_z3.py': '5e52846b6dcae9cdd4c455185051b600c8bf197b82948f9f26730b4ecaa2e59d',
    'first_use_input_budget_z3.py': '8c1c2e38d63e610373693f8fbdd6a5d982d55aef11dd2bdbeb1025f46f3b357a',
    'release_block_weight_archive_replay.py': None,
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def replay():
    receipts = {}
    for name, expected in CHECKS.items():
        program = ROOT / 'implementation/formal' / name
        run = subprocess.run([sys.executable, '-B', str(program)], cwd=ROOT,
                             stdout=subprocess.PIPE, check=True)
        actual = sha(run.stdout)
        if expected is not None and actual != expected:
            raise ValueError(f'{name} stdout changed: expected {expected}, got {actual}')
        receipts[name] = {'source_sha256': sha(program.read_bytes()),
                          'stdout_sha256': actual, 'exit': run.returncode}
    return receipts


def locate_seeded_inputs():
    # Hash original JSON bytes, including whitespace. A gzip wrapper is only transport.
    roots = [DRAFT.parent, ROOT / 'benchmarks', ROOT / 'implementation/formal/fixtures']
    for folder in roots:
        for path in sorted(folder.rglob('*')):
            if not path.is_file() or not path.name.endswith(('.json', '.json.gz')):
                continue
            opener = gzip.open if path.suffix == '.gz' else open
            with opener(path, 'rb') as handle:
                digest = hashlib.file_digest(handle, 'sha256').hexdigest()
            if digest == SEEDED:
                return {'state': 'exact_bytes_found', 'path': str(path.relative_to(ROOT)),
                        'uncompressed_sha256': digest}
    return {'state': 'no_exact_json_copy_in_searched_paths', 'turn340_inputs_sha256': SEEDED,
            'generator': 'specs/drafts/sit_bip_0002_r617_seeded_gate.py'}


def print_hash(value):
    # Keep each half on its own line so the complete pin fits a narrow PDF text column.
    return '```\n' + value[:32] + '\n' + value[32:] + '\n```'


def checkpoint():
    return '\n'.join([BEGIN, '#pagebreak(weak: true)', '= Public release checkpoint at Turn 343', '',
        'The council recorded four approvals. The Benchmarker had checked 77 carrier commitments across 14 cells. The next release decision requires an independent verdict on each signed spend, derived from its transaction, spent outputs and input index.', '',
        '== Which inputs to replay', '',
        'Use the R6.17 seeded corpus for the independent native replay. Turn 340 generated it twice from seven fixture keys and obtained identical bytes. The reference accepted 49 spends and rejected 89. Changing the master seed changed all 138 inputs while preserving every verdict. A receipt therefore needs the input hash as well as the individual verdicts.', '',
        'R6.17 blind inputs, SHA-256. Read the two lines consecutively.', print_hash(SEEDED), '',
        'Turn 342 independently recovered the same 138-input pin. Four incomplete verifiers agreed with all 138 answers. The extended audit exercised signature-item length, both sides of the 128-step control-path limit, and the final leaf opcode. Its four additional cases distinguished all four implementations. The reference agreed on all 142 cases with both repository spend checkers.', '',
        'Turn 342 extended audit, reported SHA-256. Read the two lines consecutively.', print_hash(EXTENDED), '',
        'The earlier Turn 335 corpus also contained 138 spends. Its archived input hash begins `119224414fb287bb`. Turn 336 used a separate 134-case corpus whose hash begins `c5e84b63841d58ee`. Each result belongs to the bytes identified in its own receipt.', '',
        '== Decisions carried into the candidate', '',
        '- The adopted P2MR carrier requires control byte `0xc1` in this research profile and a PQ check on every spend path. SIT-BIP-0002 remains under review pending the independent spend replay.',
        '- ML-DSA-44 and SLH-DSA-SHA2-128s are adopted. Turn 337 reproduced both keys in all 25 ML-DSA and 10 SLH seed-to-key cases. The software also matched 15 ML-DSA and seven SLH signatures in each signing mode tested, randomized and deterministic. Physical-wallet qualification remains open.',
        '- CR-R4 is adopted under its enrollment, maturity, fee-reserve and relay assumptions. The frozen Hourglass R22 rule gives wallets confirmation advice with a 288-block hold.',
        '- Turn 343 proved preservation of the modeled signer exposure cap across successive signing decisions. Its device-wide conclusion assumes the enrolled devices respect their allocated shares and the modeled ledger transitions.',
        '- The measured HORS/FRI prototype produced 527,844 proof bytes for one input and 578,212 for two. The council rejected that encoding for v0.2. Projections beyond those two measurements depend on a growth assumption.',
        END, ''])


def update_draft():
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    section = checkpoint()
    if BEGIN in text or END in text:
        if text.count(BEGIN) != 1 or text.count(END) != 1:
            raise ValueError('Incomplete or duplicate Turn 343 checkpoint in draft')
        first = text.index(BEGIN)
        last = text.index(END, first) + len(END)
        candidate = text[:first] + section.rstrip('\n') + text[last:]
    else:
        candidate = text + '\n\n' + section
    encoded = candidate.encode('utf-8')
    with tempfile.TemporaryDirectory() as work:
        pdf = Path(work) / 'checkpoint.pdf'
        # Sibling source preserves relative imports and assets used by the live draft.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            staged = Path(handle.name)
        try:
            staged.write_bytes(encoded)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)],
                           cwd=ROOT, check=True)
            rendered = pdf.read_bytes()
            if not rendered.startswith(b'%PDF-'):
                raise ValueError('Typst output lacks a PDF header')
            if DRAFT.read_bytes() != original:
                raise RuntimeError('Archival source changed during private compilation; rerun on the new source')
            if encoded != original:
                os.chmod(staged, stat.S_IMODE(DRAFT.stat().st_mode))
                os.replace(staged, DRAFT)
        finally:
            staged.unlink(missing_ok=True)
    return {'changed': encoded != original, 'source_sha256': sha(encoded),
            'private_pdf_sha256': sha(rendered)}


def main():
    if shutil.which('typst') is None:
        raise RuntimeError('Typst is required for the private build')
    if sha(PUBLIC.read_bytes()) != PUBLIC_SHA:
        raise ValueError('Public v0.1 PDF does not match its recorded SHA-256')
    manifest = (RELEASES / 'SHA256SUMS.txt').read_text(encoding='utf-8')
    if not any(PUBLIC_SHA in line.lower() and PUBLIC.name in line for line in manifest.splitlines()):
        raise ValueError('Public v0.1 manifest entry is missing or changed')
    checks = replay()
    custody = locate_seeded_inputs()
    draft = update_draft()
    print(json.dumps({'repository_replay': checks, 'seeded_inputs': custody,
                      'turn342_extended_audit_pin': EXTENDED,
                      'independent_native_spend_verdicts_from_this_check': 0,
                      'draft': draft, 'public_v01_sha256': PUBLIC_SHA}, sort_keys=True))


if __name__ == '__main__':
    main()
