"""Reconcile the Turn 347 native receipt with the Turn 349 frozen corpus."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DRAFTS = ROOT / 'specs/drafts'
ARCHIVE = DRAFTS / 'SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
FORMAL = ROOT / 'implementation/formal'
R617 = 'e6443d5b8e766e74adeae29e7c8c001590b703c6ade6087f54de3430cef62d09'
R619 = '4b7f6b50d3aee8eb287a5d312ed0b5c091c96fbfec9bbc67c903a4e3cff4b72b'
ANS619 = '349679570bd4c71439300444b130b189aaec0733765550d49a4b6e687cc444b5'
NATIVE347 = 'baf7f898c07cfe36f356b0fb66910de0672a81adaf29089a32597d34d48899ae'
AUDIT348 = '72487f2a12c2ef60b637896ff7e3a74bb0d2368edf6b208cc4b2e5cd7240ed34'
PUBLIC01 = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
BEGIN = '// BEGIN release-r619-native-coverage'
END = '// END release-r619-native-coverage'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pinned_fixture(revision, role, digest):
    filename = f'sit_bip_0002_{revision}_gate_{role}.json'
    candidates = [DRAFTS / filename]
    for directory in (DRAFTS, ROOT / 'benchmarks', FORMAL / 'fixtures'):
        candidates.extend(sorted(directory.glob(f'*{revision}*{role}*.json*')))
    for path in dict.fromkeys(candidates):
        if path.is_file() and path.suffix in ('.json', '.gz'):
            data = path.read_bytes()
            if path.suffix == '.gz':
                data = gzip.decompress(data)
            if sha(data) == digest:
                return path.relative_to(ROOT).as_posix(), json.loads(data)
    raise ValueError(f'Missing exact {revision} {role} fixture with SHA-256 {digest}')


def complete_records(document, count):
    arrays = [document] if isinstance(document, list) else document.values()
    matches = [a for a in arrays if isinstance(a, list) and len(a) == count and all(isinstance(r, dict) for r in a)]
    if len(matches) != 1:
        raise ValueError(f'Expected one {count}-record array in pinned blind input')
    records = {}
    for row in matches[0]:
        encoded = json.dumps(row, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False).encode('utf-8')
        digest = sha(encoded)
        if digest in records:
            raise ValueError(f'Duplicate complete blind record {digest}')
        records[digest] = row
    return records


def repository_replay():
    receipt = {}
    for name in ('migration_destination_binding_z3.py', 'first_use_input_budget_z3.py', 'release_block_weight_archive_replay.py'):
        script = FORMAL / name
        run = subprocess.run([sys.executable, str(script)], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if run.returncode:
            raise RuntimeError(f'{name} failed\n' + (run.stdout + run.stderr).decode(errors='replace')[-3000:])
        receipt[name] = {'source_sha256': sha(script.read_bytes()), 'stdout_sha256': sha(run.stdout), 'exit': run.returncode}
    return receipt


def historical_receipt():
    path = ROOT / 'benchmarks/sit_bip_0002_native_replay_receipt.json'
    if not path.is_file():
        return {'turn347_source': 'published RunPod output', 'checkout_receipt': 'absent'}
    raw = path.read_bytes()
    exact = sha(raw) == NATIVE347
    return {'turn347_source': 'pinned receipt in checkout' if exact else 'published RunPod output', 'checkout_sha256': sha(raw), 'matches_turn347': exact}


def display_pin(digest):
    return ' '.join(f'`{digest[i:i + 16]}`' for i in range(0, 64, 16))


def archive_text(common, added, removed):
    return '\n'.join((BEGIN, '= Frozen spend corpus and independent replay',
        'The Turn 347 C++ verifier decided each R6.17 spend before opening the answers. It accepted 49 spends and rejected 89. All 138 verdicts matched, with zero rejection-reason mismatches. The benchmark also matched the 77 earlier R6.11 verdicts.', '',
        'Turn 349 froze the R6.19 reference corpus at 144 spends. The reference accepted 51 and rejected 93. Each of the 23 incomplete verifiers tested disagreed with the reference on at least one spend.', '',
        f'Comparing every field of each blind input record gives {common} records in both corpora, {added} only in R6.19 and {removed} only in R6.17. This comparison measures input identity. The independent native verdict count reported in Turn 347 applies to R6.17. As of Turn 350, the frozen-corpus native receipt is outstanding.', '',
        'R6.19 blind input SHA-256, in reading order: ' + display_pin(R619), '',
        'R6.19 answer SHA-256, in reading order: ' + display_pin(ANS619), '',
        'Turn 348 supplies separate rule-coverage evidence. Seven verifiers that each relaxed one rule matched all 142 earlier audit verdicts. Seven additional cases distinguished all seven. The resulting 149-case audit distinguished all 13 tested variants, including six controls.', '',
        'Turn 348 audit input SHA-256, in reading order: ' + display_pin(AUDIT348), END))


def update_archive(section):
    original = ARCHIVE.read_bytes()
    text = original.decode('utf-8')
    if BEGIN in text or END in text:
        if text.count(BEGIN) != 1 or text.count(END) != 1 or text.index(BEGIN) >= text.index(END):
            raise ValueError('Ambiguous release section in archival source')
        start, stop = text.index(BEGIN), text.index(END) + len(END)
        updated = text[:start] + section + text[stop:]
    else:
        updated = text.rstrip() + '\n\n' + section + '\n'
    candidate = None
    try:
        with tempfile.NamedTemporaryFile(dir=DRAFTS, suffix='.typ', delete=False) as stream:
            candidate = Path(stream.name)
            stream.write(updated.encode('utf-8'))
        with tempfile.TemporaryDirectory() as temp:
            pdf = Path(temp) / 'release-proof.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True)
            proof = pdf.read_bytes()
            if not proof.startswith(b'%PDF-') or b'%%EOF' not in proof[-1024:]:
                raise ValueError('Incomplete private PDF')
        if ARCHIVE.read_bytes() != original:
            raise RuntimeError('Archival source changed during compilation. Retry against the new source.')
        changed = updated.encode('utf-8') != original
        if changed:
            candidate.chmod(ARCHIVE.stat().st_mode & 0o777)
            os.replace(candidate, ARCHIVE)
        return {'changed': changed, 'source_sha256': sha(ARCHIVE.read_bytes()), 'private_pdf_sha256': sha(proof)}
    finally:
        if candidate is not None:
            candidate.unlink(missing_ok=True)


def main():
    public = RELEASES / 'Sitoshi-PQ-BTC-v0.1.pdf'
    if sha(public.read_bytes()) != PUBLIC01 or PUBLIC01 not in (RELEASES / 'SHA256SUMS.txt').read_text():
        raise ValueError('Published v0.1 PDF or checksum manifest differs from its release receipt')
    p17, doc17 = pinned_fixture('r617', 'inputs', R617)
    p19, doc19 = pinned_fixture('r619', 'inputs', R619)
    pa19, _ = pinned_fixture('r619', 'answers', ANS619)
    prior = complete_records(doc17, 138)
    frozen = complete_records(doc19, 144)
    common = prior.keys() & frozen.keys()
    added = frozen.keys() - prior.keys()
    removed = prior.keys() - frozen.keys()
    report = {'inputs': {p17: R617, p19: R619}, 'answers': {pa19: ANS619}, 'turn347_receipt_pin': NATIVE347, 'turn347_custody': historical_receipt(), 'identical_complete_records': len(common), 'only_in_r619_record_sha256': sorted(added), 'only_in_r617_record_sha256': sorted(removed), 'native_spends_executed_by_this_check': 0, 'public_v01_sha256': PUBLIC01}
    report['repository_replay'] = repository_replay()
    report['draft'] = update_archive(archive_text(len(common), len(added), len(removed)))
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
