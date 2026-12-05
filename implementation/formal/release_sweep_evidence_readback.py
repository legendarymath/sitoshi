"""Verify the public evidence and private Typst build. Pass --apply to update the draft."""
import argparse
import ctypes as ct
import ctypes.util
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
from urllib.request import urlopen
from urllib.parse import urlparse

ROOT = Path(__file__).resolve().parents[2]
DRAFT = Path('specs/drafts/SIT-BIP-0001.typ')
RELEASES = Path('specs/releases')
BEGIN = '// BEGIN release-editor evidence through council turn 507'
END = '// END release-editor evidence through council turn 507'
SECTION = '''#pagebreak()
= Public release evidence and v0.4 review

Council record through turn 507. The public specification is v0.3. At this checkpoint two of five members had approved v0.4 and Red-Team held a veto.

== What v0.3 adopted

SIT-BIP-0002 R6.20 recorded 51 accepted spends and 100 rejected spends. The independent C++ verifier matched the expected disposition of every spend and the rejection reason for each refusal (turn 359). The coverage trial exercised all 15 checks and detected all 36 tested verifier variants (turn 353). These results apply to the frozen research corpus.

== What a restored sweep signer can approve

For SIT-BIP-0102, the seed restored 13 inputs and five openings into a sweep weighing 6,340 WU (turn 495). The R5.1 signer consults its approval log before signing an overlapping request. It requires the complete original input set, the payment amount and script, the change script and the output count to match. In the split fixture, the intact log held the payment to 70,000 sat and the fee to 1,000 sat. Restoring a snapshot from before approval allowed 140,000 sat in payments and 4,000 sat in fees (turn 506, vector L13).

Turn 504 tested a device display that offers fee-bump approval only when its own log identifies the payment and input set. An unfamiliar request requires fresh payment approval. Across 600 sampled restore and rollback schedules, confirmed payments stayed within the new approvals shown to the owner. Adoption of this display rule and its restore vectors remains open. A watch-only backup separately recovered the exact released ML-DSA signature in 16 trials when supplied with a trusted release hash (turn 505). That receipt identifies signature bytes. The signer still needs the approval history to recognize a bump.

For SIT-BIP-0103, frozen R8 recorded 17 signer outcomes and nine funding vectors. Turn 503 reproduced a maximum of 10,280 sat across 720 orders in the tested model. In turn 496, both Taproot wallets withheld signatures in either signing order whenever one wallet refused the funding evidence. The outstanding integration test must exercise the R8 Device8 ML-DSA signer against Bitcoin Core. The funding ownership scan covered indexes 0 through 1,023 per tested account tree.

== Aggregation and hardware scope

Core 28 measured 582,174 WU for the raw two-input STARK carrier and refused it under transaction-size policy. The empty 622 WU control passed at the same 2 sat/vB (turn 462). The council rejected the measured prototype. The lossless XZ trial separately recovered the verified proof from 427,789 bytes (turn 458).

FN-DSA-512 remains under review for physical signers. Turn 498 found zero Falcon signing calls in the 16 drafts it scanned for the frozen sweep paths. Hardware clearance for Falcon still requires qualifying board measurements of memory use, signing latency and side-channel behavior.
'''
PROOFS = (
    'migration_destination_binding_z3.py',
    'release_0103_replacement_fee_z3.py',
    'release_block_weight_archive_replay.py',
)


def run(args, cwd, timeout=90, env=None):
    proc = subprocess.run([str(arg) for arg in args], cwd=cwd, env=env, capture_output=True, timeout=timeout)
    if proc.returncode:
        detail = (proc.stderr or proc.stdout).decode('utf-8', 'replace')[-1800:]
        raise RuntimeError(f'{Path(str(args[0])).name} exited {proc.returncode}: {detail}')
    return proc.stdout.decode('utf-8', 'strict')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def public_files():
    directory = ROOT / RELEASES
    lines = (directory / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines()
    records = {}
    for version in ('v0.2', 'v0.3'):
        path = directory / f'Sitoshi-PQ-BTC-{version}.pdf'
        hashes = []
        for line in lines:
            fields = line.strip().split(maxsplit=1)
            if len(fields) == 2 and Path(fields[1].lstrip('*')).name == path.name:
                hashes.append(fields[0].lower())
        digest = sha(path.read_bytes())
        if hashes != [digest]:
            raise ValueError(f'{path.name}: expected exactly one matching SHA256SUMS entry, got {hashes}')
        records[version] = (path, digest)
    return records


def glib_reader():
    def library(name):
        path = ctypes.util.find_library(name)
        if not path:
            raise OSError(f'{name} unavailable')
        return ct.CDLL(path)

    def bind(lib, name, result, *args):
        fn = getattr(lib, name)
        fn.restype = result
        fn.argtypes = list(args)
        return fn

    poppler = library('poppler-glib')
    ptr = ct.c_void_p
    load_doc = bind(poppler, 'poppler_document_new_from_file', ptr, ct.c_char_p, ct.c_char_p, ptr)
    count = bind(poppler, 'poppler_document_get_n_pages', ct.c_int, ptr)
    get_page = bind(poppler, 'poppler_document_get_page', ptr, ptr, ct.c_int)
    get_text = bind(poppler, 'poppler_page_get_text', ptr, ptr)
    free = bind(library('glib-2.0'), 'g_free', None, ptr)
    unref = bind(library('gobject-2.0'), 'g_object_unref', None, ptr)

    def pages(path):
        doc = load_doc(path.resolve().as_uri().encode(), None, None)
        if not doc:
            raise ValueError(f'Poppler could not open {path.name}')
        result = []
        try:
            for index in range(count(doc)):
                page = get_page(doc, index)
                if not page:
                    raise ValueError(f'Unreadable page {index + 1}')
                try:
                    buf = get_text(page)
                    try:
                        result.append(ct.string_at(buf).decode() if buf else '')
                    finally:
                        free(buf)
                finally:
                    unref(page)
        finally:
            unref(doc)
        return result
    return pages


READER_CODE = '''import json, sys
if sys.argv[2]:
    sys.path.insert(0, sys.argv[2])
from pypdf import PdfReader
print(json.dumps([p.extract_text() for p in PdfReader(sys.argv[1]).pages], ensure_ascii=True))'''


def python_reader(exe, wheel=''):
    def pages(path):
        return json.loads(run([exe, '-I', '-c', READER_CODE, path, wheel], path.parent))
    return pages


def private_wheel(tmp):
    # A pure Python wheel is importable directly as a zip file. No pip, install or global change.
    version = '5.4.0'
    filename = f'pypdf-{version}-py3-none-any.whl'
    with urlopen(f'https://pypi.org/pypi/pypdf/{version}/json', timeout=8) as response:
        metadata = json.load(response)
    entries = [entry for entry in metadata['urls'] if entry['filename'] == filename]
    if len(entries) != 1:
        raise ValueError('Pinned wheel missing from release metadata')
    entry = entries[0]
    url = urlparse(entry['url'])
    if (url.scheme, url.hostname) != ('https', 'files.pythonhosted.org') or not 0 < entry['size'] < 2000000:
        raise ValueError('Unexpected wheel origin or size')
    with urlopen(entry['url'], timeout=10) as response:
        data = response.read(entry['size'] + 1)
    if len(data) != entry['size'] or sha(data) != entry['digests']['sha256']:
        raise ValueError('Wheel length or SHA-256 mismatch')
    path = tmp / filename
    path.write_bytes(data)
    return path


def normalize(text):
    return ' '.join(unicodedata.normalize('NFKC', text).replace('\u00ad', '').casefold().split())


def extract_all(paths, tmp):
    factories = []
    cli = shutil.which('pdftotext')
    if cli:
        factories.append(('pdftotext', lambda: lambda path: run([cli, '-enc', 'UTF-8', path, '-'], tmp).rstrip('\f').split('\f')))
    factories.append(('system Poppler GLib', glib_reader))
    for exe in dict.fromkeys([sys.executable, '/usr/bin/python3']):
        if Path(exe).is_file():
            factories.append((f'{exe} pypdf', lambda exe=exe: python_reader(exe)))
    factories.append(('pypdf 5.4.0 temporary wheel', lambda: python_reader(sys.executable, private_wheel(tmp))))
    failures = []
    for name, factory in factories:
        try:
            reader = factory()
            docs = {key: [normalize(p) for p in reader(path)] for key, path in paths.items()}
            if any(not any(pages) for pages in docs.values()):
                raise ValueError('A document yielded no page text')
            private = ' '.join(docs['private'])
            for phrase in ('51 accepted spends and 100 rejected spends', '140,000 sat in payments and 4,000 sat in fees', '10,280 sat across 720 orders', '582,174 wu', 'fn-dsa-512 remains under review'):
                if phrase not in private:
                    raise ValueError(f'Private PDF readback missing {phrase!r}')
            return name, docs
        except Exception as exc:
            failures.append(f'{name}: {exc}')
    raise RuntimeError('PDF text check inconclusive. ' + ' | '.join(failures))


def passage_receipt(pages):
    # Search within a page or across one page break. Keep the excerpt for editorial review.
    def count_pattern(number, term):
        return rf'(?:\b{number}\s+(?:native\s+)?{term}\b|\b{term}\s*[:=]\s*{number}\b)'
    accepts = count_pattern(51, 'accept(?:s|ed|ances)?')
    rejects = count_pattern(100, 'reject(?:s|ed|ions)?')
    pair = re.compile(rf'(?:{accepts}.{{0,200}}?{rejects}|{rejects}.{{0,200}}?{accepts})')
    for index, page in enumerate(pages):
        text = page + (' ' + pages[index + 1][:300] if index + 1 < len(pages) else '')
        for match in pair.finditer(text):
            if match.start() >= len(page):
                continue
            end = index + 1 + int(match.end() > len(page))
            return {'result': 'paired counts found', 'pages': [index + 1, end], 'excerpt': text[max(0, match.start()-90):match.end()+90]}
    return {'result': 'no paired counts matched the stated wording search in extracted page text', 'pages_searched': len(pages)}


def with_section(original):
    text = original.decode('utf-8')
    block = BEGIN + '\n' + SECTION.rstrip() + '\n' + END
    if BEGIN not in text and END not in text:
        return original + ('\n\n' + block + '\n').encode()
    if text.count(BEGIN) != 1 or text.count(END) != 1 or text.index(END) < text.index(BEGIN):
        raise ValueError('Ambiguous archival section boundaries')
    return (text[:text.index(BEGIN)] + block + text[text.index(END) + len(END):]).encode()


def apply_verified(path, original, candidate):
    if path.read_bytes() != original:
        raise RuntimeError('Draft changed during verification. Rebuild against the current draft.')
    if candidate == original:
        return 'already current'
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as handle:
        staged = Path(handle.name)
    try:
        staged.write_bytes(candidate)
        shutil.copymode(path, staged)
        os.replace(staged, path)
    finally:
        staged.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    published = public_files()
    target = ROOT / DRAFT
    original = target.read_bytes()
    candidate = with_section(original)
    with tempfile.TemporaryDirectory(prefix='sitoshi-editor-') as temp:
        tmp = Path(temp)
        stage = tmp / 'repo'
        for dirname in ('implementation', 'benchmarks', 'specs', 'site/data'):
            shutil.copytree(ROOT / dirname, stage / dirname, ignore=shutil.ignore_patterns('__pycache__'))
        (stage / DRAFT).write_bytes(candidate)
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
        env.pop('PYTHONOPTIMIZE', None)
        checks = {}
        for name in PROOFS:
            output = run([sys.executable, stage / 'implementation/formal' / name], stage, env=env)
            checks[name] = {'exit': 0, 'output_tail': output.strip()[-500:]}
            print(json.dumps({name: checks[name]}), flush=True)
        private_pdf = tmp / 'working-draft.pdf'
        run(['typst', 'compile', '--root', stage, stage / DRAFT, private_pdf], stage)
        paths = {key: item[0] for key, item in published.items()}
        engine, docs = extract_all(dict(paths, private=private_pdf), tmp)
        public = {key: dict(sha256=digest, **passage_receipt(docs[key])) for key, (_, digest) in published.items()}
        if passage_receipt(docs['private'])['result'] != 'paired counts found':
            raise ValueError('Count search failed on the private positive control')
        draft_status = apply_verified(target, original, candidate) if args.apply else 'verified private candidate'
        print(json.dumps({'reader': engine, 'public_documents': public, 'draft': draft_status, 'private_build_sha256': sha(private_pdf.read_bytes()), 'candidate_source_sha256': sha(candidate), 'checks': list(checks), 'vote': 'WORKING'}, sort_keys=True))


if __name__ == '__main__':
    main()
