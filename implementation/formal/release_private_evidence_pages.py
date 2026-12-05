"""Verify the private archival evidence pages. Run with --apply to install the verified Typst source."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unicodedata
from urllib.parse import urlparse
from urllib.request import urlopen


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
PUBLIC = RELEASES / 'Sitoshi-PQ-BTC-v0.4.pdf'
BEGIN = '// BEGIN private release evidence through Turn 615'
END = '// END private release evidence through Turn 615'
APPENDIX = '''// BEGIN private release evidence through Turn 615
#page(header: none, footer: none, numbering: none)[
  #set text(font: "Libertinus Serif", size: 11pt, lang: "en", hyphenate: false)
  #set par(justify: false)
  #text(size: 18pt, weight: "bold")[Private release evidence through Turn 615]

  *Two-payment sweep (Turn 595)*

  Core refused 15,210 sat. Core mined 15,211 sat. The signed replacement measured 169 vB. Turn 615 reproduced the mined fee. The two earlier payments each measured 111 vB and paid 666 sat and 9,990 sat respectively.

  *Co-signed replacement (Turn 600)*

  Core refused 321,205 sat. Core first admitted 322,001 sat. The earlier transaction measured 801 vB. The wallet had recorded an 805-vB quote for it. This trial established a mempool admission threshold. Mining was observed in the separate Turn 595 trial.

  *Sweep wallet rules*

  Public v0.4 adopted SIT-BIP-0102 R5.4 and SIT-BIP-0103 R8. The proposed R5.7-g4 display uses a lower bound for the earlier signed size. Its release review remains open. The Turn 612 enrollment rewrite also remains open. Its body table counted 260 bytes where the hash instrumentation counted 520 bytes.

  *Funding lookup (Turn 613)*

  For 1,024 requested outputs, the packed reader peaked at 54,756 bytes of Python allocations. The dictionary peaked at 176,424 bytes in the same trial. These measurements cover lookup on the host. Physical signer memory and full enrollment equivalence remain open.

  *Proof size and community timing*

  The two-input STARK prototype remains rejected. Turn 458 measured a 427,789-byte XZ archive. Turn 462 measured 582,174 WU for the transaction carrying the raw proof. Each figure describes a different object. Turn 614 admitted zero of eight community timing rows and zero of six fuzz rows. Its Core-pod medians were 18.0 microseconds for ML-DSA-44, 36.3 for Falcon and 432.2 for SLH-DSA.
]
// END private release evidence through Turn 615
'''


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_public():
    manifest = (RELEASES / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig')
    rows = re.findall(r'^([0-9a-fA-F]{64})[ \t]+\*?(?:[^\r\n]*/)?' + re.escape(PUBLIC.name) + r'[ \t]*$', manifest, re.M)
    actual = digest(PUBLIC.read_bytes())
    if len(rows) != 1 or rows[0].lower() != actual or not actual.startswith('a007549d3a7e'):
        raise ValueError(f'Public v0.4 checksum mismatch or ambiguous manifest entry: {actual}, {rows}')
    return actual


def candidate(original):
    text = original.decode('utf-8')
    if BEGIN not in text and END not in text:
        return original + b'\n\n' + APPENDIX.encode('utf-8')
    if text.count(BEGIN) != 1 or text.count(END) != 1 or text.index(END) < text.index(BEGIN):
        raise ValueError('Ambiguous evidence-section boundaries in archival source')
    start = text.index(BEGIN)
    stop = text.index(END) + len(END)
    return (text[:start] + APPENDIX.rstrip('\n') + text[stop:]).encode('utf-8')


def replay_repository():
    scripts = ('release_block_weight_archive_replay.py', 'release_slh_serialized_input_ceiling_z3.py', 'release_0103_replacement_fee_z3.py')
    records = []
    for name in scripts:
        path = ROOT / 'implementation/formal' / name
        result = subprocess.run([sys.executable, '-B', str(path)], cwd=ROOT, capture_output=True, text=True, timeout=180)
        if result.returncode:
            raise RuntimeError(f'{name} exited {result.returncode}\n{result.stdout[-1500:]}\n{result.stderr[-2000:]}')
        records.append({'script': name, 'source_sha256': digest(path.read_bytes()), 'exit': result.returncode})
    return records


def compile_pdf(source, target):
    env = dict(os.environ, SOURCE_DATE_EPOCH='1704067200')
    result = subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(target)], cwd=ROOT, env=env, capture_output=True, text=True, timeout=100)
    if result.returncode:
        raise RuntimeError(f'Typst exited {result.returncode}\n{result.stderr[-3000:]}')
    data = target.read_bytes()
    if not data.startswith(b'%PDF-'):
        raise ValueError('Typst output has no PDF header')
    return digest(data)


def normalized(text):
    text = unicodedata.normalize('NFKC', text).replace('\u00ad', '')
    return ''.join(text.casefold().split())


# Keep the expected field values independent of the source that Typst compiles.
EXPECTED = (
    ('Two-payment sweep (Turn 595)', 'Core refused 15,210 sat.', 'Core mined 15,211 sat.', 'The signed replacement measured 169 vB.'),
    ('Co-signed replacement (Turn 600)', 'Core refused 321,205 sat.', 'Core first admitted 322,001 sat.', 'The earlier transaction measured 801 vB.'),
)


def check_extracted(text):
    stream = normalized(text)
    title = normalized('Private release evidence through Turn 615')
    parts = stream.split(title)
    if len(parts) != 2:
        raise ValueError(f'Extracted private evidence titles: {len(parts) - 1}')
    section = parts[1].split(normalized('Sweep wallet rules'), 1)[0]
    cursor = 0
    for row in EXPECTED:
        phrase = normalized(' '.join(row))
        found = section.find(phrase, cursor)
        if found < 0:
            raise ValueError(f'Missing compiled outcome for {row[0]}. Extracted section: {section[:700]}')
        cursor = found + len(phrase)


def check_reader_controls():
    sample = 'Private release evidence through Turn 615\n' + '\f'.join(' '.join(row) for row in EXPECTED) + '\nSweep wallet rules'
    check_extracted(sample.replace('first admitted', 'first\fadmitted'))
    for wrong in (sample.replace('mined 15,211', 'admitted 15,211'), sample.replace('first admitted 322,001', 'mined 322,001'), sample.replace('refused 15,210', 'refused 15,211')):
        try:
            check_extracted(wrong)
        except ValueError:
            continue
        raise AssertionError('PDF text check accepted an altered fee outcome')


READ_PYTHON = '''import sys
if len(sys.argv) == 3:
    sys.path.insert(0, sys.argv[2])
try:
    from pypdf import PdfReader
except ImportError:
    from PyPDF2 import PdfReader
reader = PdfReader(sys.argv[1])
sys.stdout.buffer.write(chr(12).join(page.extract_text() or '' for page in reader.pages).encode('utf-8'))
'''


def available_readers(pdf):
    if shutil.which('pdftotext'):
        yield 'Poppler', ['pdftotext', '-enc', 'UTF-8', '-raw', str(pdf), '-']
    if shutil.which('mutool'):
        yield 'MuPDF', ['mutool', 'draw', '-F', 'txt', '-o', '-', str(pdf)]
    for exe in dict.fromkeys([sys.executable, '/usr/bin/python3']):
        if Path(exe).is_file():
            yield exe, [exe, '-B', '-c', READ_PYTHON, str(pdf)]


def fetch_reader_wheel(directory):
    # The pod venv can lack pip. Load a versioned, pure-Python wheel from the private build directory.
    filename = 'pypdf-5.9.0-py3-none-any.whl'
    with urlopen('https://pypi.org/pypi/pypdf/5.9.0/json', timeout=12) as response:
        release = json.load(response)
    rows = [r for r in release['urls'] if r['filename'] == filename and not r.get('yanked')]
    if len(rows) != 1:
        raise ValueError('Pinned pypdf wheel missing from release metadata')
    row = rows[0]
    url = urlparse(row['url'])
    if url.scheme != 'https' or url.hostname != 'files.pythonhosted.org' or Path(url.path).name != filename:
        raise ValueError('Unexpected wheel URL')
    with urlopen(row['url'], timeout=15) as response:
        data = response.read(row['size'] + 1)
    actual = digest(data)
    if len(data) != row['size'] or actual != row['digests']['sha256']:
        raise ValueError('Wheel differs from the size or SHA-256 in release metadata')
    path = directory / filename
    path.write_bytes(data)
    return path, actual


def inspect_pdf(pdf, directory, allow_fetch):
    errors = []

    def try_reader(label, command):
        result = subprocess.run(command, cwd=ROOT, capture_output=True, timeout=60)
        if result.returncode:
            errors.append(f'{label}: {result.stderr.decode(errors="replace")[-240:]}')
            return False
        try:
            check_extracted(result.stdout.decode('utf-8'))
        except (ValueError, UnicodeError) as error:
            errors.append(f'{label}: {error}')
            return False
        return True

    for label, command in available_readers(pdf):
        if try_reader(label, command):
            return label
    if allow_fetch:
        try:
            wheel, sha = fetch_reader_wheel(directory)
        except (OSError, ValueError, KeyError) as error:
            errors.append(f'Pinned wheel: {error}')
        else:
            label = f'pypdf 5.9.0 wheel SHA-256 {sha}'
            if try_reader(label, [sys.executable, '-B', '-c', READ_PYTHON, str(pdf), str(wheel)]):
                return label
    raise RuntimeError('Compiled PDF evidence could not be verified. ' + ' | '.join(errors))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--apply', action='store_true')
    parser.add_argument('--allow-reader-download', action='store_true', help='Use a temporary pypdf wheel if installed readers cannot verify the PDF')
    args = parser.parse_args()
    original = DRAFT.read_bytes()
    staged_bytes = candidate(original)
    if candidate(staged_bytes) != staged_bytes:
        raise AssertionError('Archival edit is not idempotent')
    public_sha = check_public()
    check_reader_controls()
    checks = replay_repository()
    with tempfile.TemporaryDirectory(prefix='sitoshi-evidence-') as tmp:
        scratch = Path(tmp)
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='private-evidence-', suffix='.typ', delete=False) as staged:
            source = Path(staged.name)
        try:
            source.write_bytes(staged_bytes)
            first = scratch / 'first.pdf'
            second = scratch / 'second.pdf'
            sha = compile_pdf(source, first)
            if compile_pdf(source, second) != sha or first.read_bytes() != second.read_bytes():
                raise ValueError('Private PDF rebuilds differ')
            reader = inspect_pdf(first, scratch, args.allow_reader_download)
            if check_public() != public_sha or DRAFT.read_bytes() != original:
                raise RuntimeError('Public release or archival source changed during verification')
            if args.apply and staged_bytes != original:
                shutil.copymode(DRAFT, source)
                os.replace(source, DRAFT)
        finally:
            source.unlink(missing_ok=True)
    print(json.dumps({'result': 'PASS', 'applied': args.apply, 'draft_sha256': digest(staged_bytes), 'private_pdf_sha256': sha, 'public_v04_sha256': public_sha, 'reader': reader, 'fee_outcomes': EXPECTED, 'repository_replays': checks}, sort_keys=True))


if __name__ == '__main__':
    main()
