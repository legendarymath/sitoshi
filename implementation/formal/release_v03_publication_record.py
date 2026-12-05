"""Reconcile published PDF bytes, manifest entries and reader-visible evidence."""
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
RELEASES = ROOT / 'specs/releases'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RECORDS = {
    'v0.2': 'ad9530ed54ec755652e774a51a1c9d74ef3d34350e0fecfb1ea1b27775430e10',
    'v0.3': '68fb7f283bfe5d85efb4c7e6cef1098a1c501030f34d3e9edddb1431585a70de',
}
CHECKS = (
    'specs/drafts/sit_bip_0002_v02_adoption_receipt.py',
    'implementation/formal/migration_destination_binding_z3.py',
    'implementation/formal/first_use_input_budget_z3.py',
    'implementation/formal/release_block_weight_archive_replay.py',
)
START = '// BEGIN release-editor v03 publication record'
END = '// END release-editor v03 publication record'
HEX = r'[0-9a-fA-F]{64}'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def manifest_fields(line):
    line = line.strip()
    bsd = re.fullmatch(r'SHA-?256\s*\((.+)\)\s*=\s*(' + HEX + ')', line, re.I)
    if bsd:
        return bsd[1], bsd[2].lower()
    gnu = re.fullmatch('(' + HEX + r')\s+\*?(.+)', line)
    if gnu:
        return gnu[2], gnu[1].lower()
    reversed_fields = re.fullmatch(r'(.+?)\s+(' + HEX + ')', line)
    if reversed_fields:
        return reversed_fields[1], reversed_fields[2].lower()
    return None


def manifest_status(lines, name, expected):
    entries = []
    unresolved = []
    for number, line in enumerate(lines, 1):
        fields = manifest_fields(line)
        if fields and fields[0].replace('\\', '/').rsplit('/', 1)[-1] == name:
            entries.append((number, fields[1]))
        elif name in line or expected in line.lower():
            unresolved.append(number)
    values = {checksum for _, checksum in entries}
    if values - {expected}:
        status = 'conflicting checksum'
    elif unresolved:
        status = 'unresolved entry format or filename'
    elif values == {expected}:
        status = 'matched filename and checksum'
    else:
        status = 'no matching entry'
    return {'status': status, 'parsed_entries': entries, 'unresolved_lines': unresolved}


def check_parser():
    name = 'Sitoshi-PQ-BTC-v0.2.pdf'
    sha = RECORDS['v0.2']
    for line in (sha + '  ' + name, sha + ' *specs/releases/' + name, 'SHA256 (' + name + ') = ' + sha, name + ' ' + sha):
        assert manifest_status([line], name, sha)['status'] == 'matched filename and checksum'
    assert manifest_status([sha], name, sha)['status'].startswith('unresolved')
    assert manifest_status([sha + '  other.pdf'], name, sha)['status'].startswith('unresolved')
    assert manifest_status([sha + '  ' + name, '0' * 64 + '  ' + name], name, sha)['status'] == 'conflicting checksum'
    assert manifest_status([], name, sha)['status'] == 'no matching entry'


def page_text(path):
    if shutil.which('pdftotext'):
        proc = subprocess.run(['pdftotext', '-layout', str(path), '-'], capture_output=True)
        if proc.returncode == 0 and proc.stdout.strip():
            return 'pdftotext', proc.stdout.decode('utf-8', errors='replace').split('\f')
    for module in ('pypdf', 'fitz', 'pdfminer.high_level'):
        try:
            if module == 'pypdf':
                from pypdf import PdfReader
                pages = [page.extract_text() or '' for page in PdfReader(path).pages]
            elif module == 'fitz':
                import fitz
                with fitz.open(str(path)) as doc:
                    pages = [page.get_text() for page in doc]
            else:
                from pdfminer.high_level import extract_text
                pages = extract_text(str(path)).split('\f')
            if any(page.strip() for page in pages):
                return module, pages
        except Exception as exc:
            print(f'{path.name} text reader {module}: {exc}', file=sys.stderr)
    return None, []


def coverage(path):
    reader, pages = page_text(path)
    hits = []
    for number, page in enumerate(pages, 1):
        flat = ' '.join(page.split())
        for match in re.finditer(r'\b(?:138|151)\b', flat):
            excerpt = flat[max(0, match.start()-90):match.end()+90]
            if re.search(r'native|replay|spends?|verdicts?|corpus|C\+\+|R6\.20', excerpt, re.I):
                hits.append({'page': number, 'excerpt': excerpt})
    return {'reader': reader, 'coverage_excerpts': hits}


def archive():
    raw = (RELEASES / 'SHA256SUMS.txt').read_bytes()
    encoding = 'utf-16' if raw.startswith((b'\xff\xfe', b'\xfe\xff')) else 'utf-8-sig'
    lines = raw.decode(encoding, errors='replace').splitlines()
    print('SHA256SUMS.txt physical lines:', json.dumps(lines, ensure_ascii=True), flush=True)
    results = {}
    for version, expected in RECORDS.items():
        path = RELEASES / f'Sitoshi-PQ-BTC-{version}.pdf'
        data = path.read_bytes()
        actual = digest(data)
        if actual != expected:
            raise ValueError(f'{path.name}: publication digest {expected}, read {actual}')
        results[version] = {'bytes': len(data), 'sha256': actual, 'manifest': manifest_status(lines, path.name, actual), **coverage(path)}
        print(version, json.dumps(results[version], sort_keys=True), flush=True)
    return results


def replay():
    receipt = ROOT / 'benchmarks/sit_bip_0002_v02_native_adoption.json'
    data = receipt.read_bytes()
    record = json.loads(data)
    if not isinstance(record, dict) or not record:
        raise ValueError('Expected a populated native adoption receipt')
    print('Native adoption receipt:', json.dumps(record, sort_keys=True), flush=True)
    for relative in CHECKS:
        print('Replaying', relative, flush=True)
        subprocess.run([sys.executable, str(ROOT / relative)], cwd=ROOT, check=True)
    return digest(data)


def section(records, receipt_sha):
    parts = [START, '= Publication record and v0.4 research evidence',
             'The independent C++ verifier matched the reference verdict and rejection reason on all 151 frozen R6.20 spends. It accepted 51 and rejected 100. The 138-spend replay was an earlier checkpoint. The council adopted SIT-BIP-0002 for the research specification after the full replay.',
             f'Native adoption receipt SHA-256: `{receipt_sha}`.']
    for version, row in records.items():
        pages = sorted({hit['page'] for hit in row['coverage_excerpts']})
        if pages:
            location = 'Coverage-related text occurs on PDF pages ' + ', '.join(map(str, pages)) + '. The release audit prints the surrounding words.'
        elif row['reader']:
            location = 'The text search found no coverage passage matching its search terms. Reader-visible coverage remains unconfirmed.'
        else:
            location = 'PDF text extraction was unavailable. Reader-visible coverage remains unconfirmed.'
        parts.append(f"Public {version}: {row['bytes']:,} bytes. SHA-256: `{row['sha256']}`. Checksum manifest: {row['manifest']['status']}. {location}")
    parts.extend([
        '== Wallet sweep decisions under review',
        'SIT-BIP-0102 signs the exact opening layout. In Turn 368, each tested signature accepted one layout among 26 eight-input layouts or 677 sixteen-input layouts. A restored wallet can use a parent opening only when its backup supplies a seed that reproduces the required salts. Turn 370 checked 65,536 combinations of receive sources and selected deposits. Turn 374 signed all 2,520 distinct receive-index orders for the eight-input repeated-address fixture. Choosing the order before signing reduced its weight from 5,548 to 5,416 WU. The validator rejected all five negative vectors.',
        'For SIT-BIP-0103, Turn 376 mined the freshly approved 514-vB replacement at the host ceiling of 10,280 sat. The host refused 10,281 sat before Schnorr signing. Turn 377 supports requiring an enrolled signer to reconstruct the approval from the transaction and prevouts and refuse raw digest requests. Persistent exposure accounting and physical-signer enforcement remain open.',
        '== Aggregation and hardware evidence',
        'The tested HORS/FRI prototype serialized 578,212 proof bytes for two inputs. Turn 375 explicitly mined six length-matched carriers in one block, versus 891 two-input SIT-BIP-0102 controls. Core 28 standard policy rejected the 578,933-WU carrier for `tx-size` and the 4,488-WU control for `bad-txns-nonstandard-inputs` in Turn 379. These regtest transactions used opaque witnesses. The council retains its rejection of this proof encoding.',
        'Turn 369 timed 3,500 integer-only Falcon signatures on one x86-64 core. The largest pairwise absolute Welch t statistic was 2.405, with a reported detectable shift of 2.985 microseconds. Device timing, memory qualification and sampler review remain open.', END])
    return '\n\n'.join(parts) + '\n'


def update_draft(block):
    original = DRAFT.read_bytes()
    start, end = START.encode(), END.encode()
    if original.count(start) != original.count(end) or original.count(start) > 1:
        raise ValueError('Ambiguous release-editor section in draft')
    newline = b'\r\n' if b'\r\n' in original else b'\n'
    content = block.rstrip('\n').encode().replace(b'\n', newline)
    if start in original:
        lo = original.index(start)
        hi = original.index(end, lo) + len(end)
        candidate = original[:lo] + content + original[hi:]
    else:
        candidate = original + newline * 2 + content + newline
    if candidate == original:
        return
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.release-review-', suffix='.typ', delete=False) as tmp:
        staged = Path(tmp.name)
    try:
        staged.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as out:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(out) / 'review.pdf')], cwd=ROOT, check=True)
        if DRAFT.read_bytes() != original:
            raise RuntimeError('Typst source changed during verification')
        shutil.copymode(DRAFT, staged)
        os.replace(staged, DRAFT)
    finally:
        staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    check_parser()
    records = archive()
    receipt_sha = replay()
    if args.update_draft:
        update_draft(section(records, receipt_sha))
    print(json.dumps({'publication_hashes_match': True, 'manifest_status': {v: r['manifest']['status'] for v, r in records.items()}, 'replayed': list(CHECKS), 'receipt_sha256': receipt_sha, 'draft_sha256': digest(DRAFT.read_bytes()), 'public_release_requested': False}, sort_keys=True))


if __name__ == '__main__':
    main()
