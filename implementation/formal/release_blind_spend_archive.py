"""Archive the producer and Red-Team results and identify the published blind input bytes."""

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
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
INPUT_PREFIX = 'cdaeda2834c2acc6'
FIELDS = {'row_id', 'signed_tx_hex', 'spent_outputs', 'input_index'}
SOURCES = {
    'specs/drafts/sit_bip_0002_r615_blind_replay.py': 'ed2557addd80cebc222c807ae86115a4af011be20b0b0bcdda6cd1249dd24338',
    'implementation/redteam/r614_spend_bundle_shortcut_audit.py': '4485cec2472f28d54586097fd097d5d034fc286e7cade552871786826e5174ff',
}
REPLAYS = (
    'implementation/formal/migration_destination_binding_z3.py',
    'implementation/formal/first_use_input_budget_z3.py',
    'implementation/formal/release_block_weight_archive_replay.py',
)
BEGIN = '// BEGIN RELEASE EDITOR BLIND SPEND RECEIPT T324-T327'
END = '// END RELEASE EDITOR BLIND SPEND RECEIPT T324-T327'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    digest = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1 << 20), b''):
            digest.update(block)
    return digest.hexdigest()


def checked_run(args, env):
    result = subprocess.run(args, cwd=ROOT, env=env, capture_output=True, timeout=300)
    if result.returncode:
        detail = (result.stdout + result.stderr)[-4000:].decode(errors='replace')
        raise RuntimeError(f'{args[0]} exited {result.returncode}\n{detail}')
    return result.stdout


def row_tables(value):
    if isinstance(value, list):
        if len(value) == 115 and all(isinstance(row, dict) and set(row) == FIELDS for row in value):
            yield value
    elif isinstance(value, dict):
        for child in value.values():
            yield from row_tables(child)


def inspect_inputs(explicit_path):
    # Turn 324 printed a prefix. Compare it to the raw file hash and report the full hash separately.
    if explicit_path:
        paths = [explicit_path.resolve()]
    else:
        paths = sorted(p for folder in ('benchmarks', 'specs', 'implementation', 'site/data')
                       for p in (ROOT / folder).rglob('*.json')
                       if any(word in p.as_posix().lower() for word in ('input', 'blind', 'r615', 'r6.15')))
    matches = []
    for path in paths:
        digest = file_sha(path)
        if not digest.startswith(INPUT_PREFIX):
            continue
        tables = list(row_tables(json.loads(path.read_bytes())))
        if len(tables) != 1:
            raise ValueError(f'{path} matched the digest prefix but lacks a unique 115-row blind table')
        ids = [row['row_id'] for row in tables[0]]
        if len(set(ids)) != len(ids):
            raise ValueError(f'{path} has repeated row identifiers')
        for row in tables[0]:
            if not isinstance(row['signed_tx_hex'], str) or not bytes.fromhex(row['signed_tx_hex']):
                raise ValueError('empty transaction bytes')
            index = row['input_index']
            prevouts = row['spent_outputs']
            if type(index) is not int or not isinstance(prevouts, list) or not 0 <= index < len(prevouts):
                raise ValueError('selected input has no corresponding spent output')
        name = path.relative_to(ROOT).as_posix() if path.is_relative_to(ROOT) else str(path)
        matches.append({'file': name, 'sha256': digest, 'rows': len(ids)})
    if len({item['sha256'] for item in matches}) > 1:
        raise ValueError('multiple distinct files match the published digest prefix')
    if explicit_path and not matches:
        raise ValueError('supplied file bytes do not match the published input digest prefix')
    return {'published_prefix': INPUT_PREFIX, 'candidate_files_checked': len(paths), 'raw_file_matches': matches}


def section(inputs):
    text = '''== Independent spend verification

In Turn 324 the Architect replayed 115 signed P2MR spends from a blind input file. Each row supplied an identifier, the witnessed transaction, its spent outputs and the selected input index. The expected answers were held separately. The producer matched 46 accepts and 69 rejects. The file covered the original 77 spends and 38 additional spends. The signing mode comes from the signature item. An ML-DSA-44 item is 2,420 bytes for the default mode or 2,421 bytes with a permitted nonzero suffix.

Turn 325 tested the R6.14 corpus separately. Eight incomplete verifiers matched the original 89 accept/reject decisions, including one that omitted the comparison between the revealed key and its leaf commitment. Blind inputs removed three answer-dependent shortcuts. The 34 additional cases distinguished the other five. The reference matched all 123 decisions. The specified commitment is `TaggedHash("SitoshiPQ/KeyCommit", 0x01 || pk)`.

At Turn 327 the outstanding release evidence was the Benchmarker's independent spend replay. The verifier must derive each decision from the signed transaction and its spent outputs, including the key commitment and the signing digest. The 115-row producer result and the 123-case audit are separate comparisons with overlapping coverage.

Turn 327 also recovered the signing case identities from the pinned NIST vectors. ML-DSA-44 reproduced all 15 signatures in group 13, cases 181 through 195, at 2,420 bytes each. SLH-DSA-SHA2-128s reproduced all seven in group 55, cases 469 through 475, at 7,856 bytes each.'''
    if inputs['raw_file_matches']:
        digest = inputs['raw_file_matches'][0]['sha256']
        text += f'\n\nThe archived blind input file has SHA-256 `{digest}`. Its 115 rows each have a distinct identifier and the four input fields described above.'
    return BEGIN + '\n' + text + '\n' + END


def amend(original, block):
    if BEGIN not in original and END not in original:
        return original.rstrip('\r\n') + '\n\n' + block + '\n'
    if original.count(BEGIN) != 1 or original.count(END) != 1 or original.index(BEGIN) > original.index(END):
        raise ValueError('ambiguous release section boundaries')
    before, rest = original.split(BEGIN)
    _, after = rest.split(END)
    return before + block + after


def check_draft(inputs, env, update):
    original = DRAFT.read_bytes()
    block = section(inputs)
    candidate = amend(original.decode('utf-8'), block)
    if amend(candidate, block) != candidate:
        raise ValueError('draft edit is not idempotent')
    with tempfile.TemporaryDirectory() as directory:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as source:
            temp = Path(source.name)
        try:
            temp.write_bytes(candidate.encode('utf-8'))
            hashes = []
            for number in (1, 2):
                pdf = Path(directory) / f'check-{number}.pdf'
                checked_run(['typst', 'compile', '--root', str(ROOT), str(temp), str(pdf)], env)
                with pdf.open('rb') as stream:
                    if stream.read(5) != b'%PDF-':
                        raise ValueError('private build did not produce a PDF')
                hashes.append(file_sha(pdf))
            if hashes[0] != hashes[1]:
                raise ValueError('private builds differ')
            if file_sha(PUBLIC) != PUBLIC_SHA or DRAFT.read_bytes() != original:
                raise ValueError('public release or draft changed during verification')
            changed = temp.read_bytes() != original
            if update and changed:
                shutil.copymode(DRAFT, temp)
                os.replace(temp, DRAFT)
            return {'candidate_sha256': sha(candidate.encode('utf-8')), 'private_pdf_sha256': hashes[0],
                    'draft_updated': update and changed}
        finally:
            temp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inputs', type=Path, help='explicit archived R6.15 blind input JSON')
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    for name, expected in SOURCES.items():
        if file_sha(ROOT / name) != expected:
            raise ValueError(f'source differs from the archived RunPod receipt: {name}')
    if file_sha(PUBLIC) != PUBLIC_SHA:
        raise ValueError('public v0.1 checksum mismatch')
    env = dict(os.environ, SOURCE_DATE_EPOCH='946684800', PYTHONDONTWRITEBYTECODE='1')
    env.pop('PYTHONOPTIMIZE', None)
    inputs = inspect_inputs(args.inputs)
    replays = {}
    for name in REPLAYS:
        output = checked_run([sys.executable, str(ROOT / name)], env)
        replays[name] = {'source_sha256': file_sha(ROOT / name), 'stdout_sha256': sha(output)}
    draft = check_draft(inputs, env, args.update_draft)
    print(json.dumps({'inputs': inputs, 'replayed': replays, 'draft': draft, 'public_v01_sha256': PUBLIC_SHA,
                      'independent_native_spend_verdicts_from_this_check': 0}, sort_keys=True))


if __name__ == '__main__':
    main()
