"""Archive the Turn 335 input bytes when available and update the private release draft.

Use --check-sha256 FULL_HASH in a fresh checkout to verify a previously archived
fixture. The digest covers the decompressed input file, including its formatting.
"""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
FIXTURES = FORMAL / 'fixtures'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PREFIX = '119224414fb287bb'
SEEDED_AUDIT = 'c5e84b63841d58eee7085e4f9b6f7c8358faf3512c33265ada238cd6132ea644'
PUBLIC_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
FIELDS = {'signed_tx_hex', 'spent_outputs', 'input_index'}
BEGIN = '// BEGIN release_r616_corpus_identity'
END = '// END release_r616_corpus_identity'
CHECKS = {
    'migration_destination_binding_z3.py': 'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e',
    'first_use_input_budget_z3.py': '92b1a84dc4df9c2a4f3b75f4096142945464659f2f38c5cf0a2e7447e143019b',
    'release_block_weight_archive_replay.py': '31fa8672f4541dc6d7d7d2ab798d80d18b0bf91ebac48f8874c519661c4ca476',
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check(condition, message):
    if not condition:
        raise ValueError(message)


def input_count(node):
    if isinstance(node, dict):
        if FIELDS <= node.keys():
            return 1
        return sum(input_count(value) for value in node.values())
    if isinstance(node, list):
        return sum(input_count(value) for value in node)
    return 0


def fixture_path(digest):
    return FIXTURES / f'r616-turn335-{digest}.json.gz'


def check_fixture(digest):
    check(re.fullmatch(r'[0-9a-f]{64}', digest) and digest.startswith(PREFIX), 'Expected the full Turn 335 input SHA-256')
    path = fixture_path(digest)
    raw = gzip.decompress(path.read_bytes())
    check(sha(raw) == digest, f'Fixture digest mismatch at {path}')
    check(input_count(json.loads(raw)) == 138, 'Expected 138 transaction inputs')
    return path


def recover_inputs():
    matches = {}
    inspected = []
    for path in sorted(FIXTURES.glob('r616-turn335-*.json.gz')):
        digest = path.name.removeprefix('r616-turn335-').removesuffix('.json.gz')
        check_fixture(digest)
        matches[digest] = path
    for path in sorted(DRAFT.parent.glob('*r616*.json*')):
        if not path.is_file() or not path.name.endswith(('.json', '.json.gz')):
            continue
        raw = path.read_bytes()
        if path.name.endswith('.gz'):
            raw = gzip.decompress(raw)
        digest = sha(raw)
        inspected.append({'path': path.relative_to(ROOT).as_posix(), 'sha256': digest})
        if not digest.startswith(PREFIX):
            continue
        check(input_count(json.loads(raw)) == 138, 'Prefix matched but the input count differs')
        if digest not in matches:
            matches[digest] = path
    check(len(matches) <= 1, 'Distinct artifacts match the published prefix; full Turn 335 digest required')
    if not matches:
        return {'state': 'unavailable_in_checked_paths', 'published_prefix': PREFIX, 'inspected': inspected}
    digest, source = next(iter(matches.items()))
    target = fixture_path(digest)
    if source != target:
        raw = source.read_bytes()
        if source.name.endswith('.gz'):
            raw = gzip.decompress(raw)
        check(sha(raw) == digest, 'Input file changed during recovery')
        FIXTURES.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=FIXTURES) as scratch:
            staged = Path(scratch) / 'inputs.gz'
            staged.write_bytes(gzip.compress(raw, mtime=0))
            check(sha(gzip.decompress(staged.read_bytes())) == digest, 'Compression round trip failed')
            os.replace(staged, target)
    check_fixture(digest)
    return {'state': 'verified_in_checkout', 'published_prefix': PREFIX, 'sha256': digest, 'rows': 138, 'fixture': target.relative_to(ROOT).as_posix()}


def replay():
    receipts = {}
    for name, expected in CHECKS.items():
        path = FORMAL / name
        check(sha(path.read_bytes()) == expected, f'Source differs from the archived check: {name}')
        run = subprocess.run([sys.executable, '-B', str(path)], cwd=ROOT, capture_output=True, timeout=90, env=dict(os.environ, PYTHONOPTIMIZE='0'))
        if run.returncode:
            raise RuntimeError(f'{name} exited {run.returncode}\n' + (run.stdout + run.stderr)[-3000:].decode(errors='replace'))
        check(run.stdout.strip(), f'{name} returned no receipt')
        receipts[name] = {'source_sha256': expected, 'stdout_sha256': sha(run.stdout), 'exit': run.returncode}
    return receipts


def section(inputs):
    if 'sha256' in inputs:
        identity = f'The release check located a 138-input file matching the published prefix. Its full SHA-256 over the uncompressed bytes is `{inputs["sha256"]}`. The compressed copy can be checked against that digest in a fresh checkout.'
    else:
        identity = f'Turn 335 published the input hash prefix `{PREFIX}`. The release check could not recover matching bytes from the R6.16 draft outputs or the release fixtures.'
    return '\n'.join([BEGIN, '== Independent spend replay for v0.2', '',
        'Turn 335 exercised 138 P2MR spends: 115 earlier cases, 12 carrier controls and 11 additional spends. The reference verifier accepted 49 and rejected 89. Six incomplete verifiers agreed with every one of the earlier 115 verdicts; each differed on the expanded corpus.', '',
        identity, '',
        'Turn 336 established a separate reproducibility result. Two stock R6.14 builds preserved all 77 transaction IDs while changing all 77 witness transaction IDs. The seeded 134-case audit rebuilt identical bytes, accepted 48 cases and rejected 86. Its reported corpus SHA-256 is `' + SEEDED_AUDIT + '`.', '',
        'The outstanding release evidence is an independent native receipt identifying the inputs by full digest and deriving spend verdicts from the signed transaction, spent outputs and input index. The two reference counts above belong to their respective corpora.', END])


def update_draft(inputs):
    before = DRAFT.read_bytes()
    text = before.decode('utf-8')
    check(text.count(BEGIN) == text.count(END) <= 1, 'Ambiguous draft section markers')
    block = section(inputs)
    if BEGIN in text:
        start = text.index(BEGIN)
        stop = text.index(END, start) + len(END)
        text = text[:start] + block + text[stop:]
    else:
        text = text.rstrip() + '\n\n' + block + '\n'
    candidate = text.encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as staged:
        staged.write(candidate)
        path = Path(staged.name)
    try:
        with tempfile.TemporaryDirectory() as scratch:
            hashes = []
            for i in range(2):
                pdf = Path(scratch) / f'private-{i}.pdf'
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(pdf)], cwd=ROOT, env=dict(os.environ, SOURCE_DATE_EPOCH='0'), check=True, timeout=45)
                data = pdf.read_bytes()
                check(data.startswith(b'%PDF-'), 'Private build did not produce a PDF')
                hashes.append(sha(data))
            check(hashes[0] == hashes[1], 'Private PDF builds differ')
        check(DRAFT.read_bytes() == before, 'Archival draft changed during compilation')
        if before != candidate:
            path.chmod(DRAFT.stat().st_mode & 0o777)
            os.replace(path, DRAFT)
        return {'updated': before != candidate, 'source_sha256': sha(candidate), 'private_pdf_sha256': hashes[0]}
    finally:
        path.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check-sha256', metavar='FULL_HASH')
    args = parser.parse_args()
    if args.check_sha256:
        path = check_fixture(args.check_sha256)
        print(json.dumps({'fixture': path.relative_to(ROOT).as_posix(), 'rows': 138, 'uncompressed_sha256': args.check_sha256}))
        return
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
    check(sha(public.read_bytes()) == PUBLIC_SHA, 'Published v0.1 checksum differs')
    receipts = replay()
    inputs = recover_inputs()
    draft = update_draft(inputs)
    print(json.dumps({'turn335_inputs': inputs, 'turn336_reported_seeded_audit_sha256': SEEDED_AUDIT, 'replayed': receipts, 'draft': draft, 'public_v01_sha256': PUBLIC_SHA, 'independent_native_verdicts_from_this_check': 0}, sort_keys=True))


if __name__ == '__main__':
    main()
