"""Verify the private Falcon and R9 archive. Pass --apply to install the checked source."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import unicodedata
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.4.pdf'
PUBLIC_HASH = 'a007549d3a7e4404e0aaf2657e11b811fb5f5e9bbe91a65c0a5ee16764a8d3a4'
WHEEL = 'pypdf-5.9.0-py3-none-any.whl'
WHEEL_HASH = 'be10a4c54202f46d9daceaa8788be07aa8cd5ea8c25c529c50dd509206382c35'
PINS = {
    'sit_bip_0103_r9_s23_enroll_meter.py': 'ba1bcd0651a6ec6bbf04aa72e53be9bcd4e35d18adc4c407229aff464afaf567',
    'sit_bip_0103_v05_r9_freeze.py': 'a93701486113886febd7173c986c1e2d0eb8bb8e1773cf00d325a1dbaec49205',
}
REPLAYS = (
    'release_slh_serialized_input_ceiling_z3.py',
    'release_0103_replacement_fee_z3.py',
    'release_block_weight_archive_replay.py',
)
MARK = '// sitoshi-release-editor: falcon-r9-archive-1'
SECTION = '''
// sitoshi-release-editor: falcon-r9-archive-1
= Evidence for the private v0.5 draft

== Falcon hardware qualification

Turn 581 ran Falcon-padded-512 signing on a Linux thread configured with a 65,536-byte stack. Turn 624 refused six invalid receipts using synthetic firmware and counters. Turn 627 checked the power-analysis procedure with native liboqs signatures and synthetic current traces. It recorded zero physical power measurements. Board signing cycles, peak live RAM and leakage on the measured firmware remain open. Falcon remains under review.

== SIT-BIP-0103 enrollment work

R8 is the public v0.4 signer rule. The R9 freeze candidate limits each enrollment to 1,024 roots, 255 change scripts, 1,024 distinct parents and 4,000,000 combined bytes of distinct funding and referenced parent bodies. R9 reuses each parsed body within its map. Its byte bound counts the serialized body passed to the transaction-ID routine on both passes. It measures neither total SHA-256 input nor elapsed time.

On the honest 1,024-root layout in Turn 628, the body bytes hashed fell from 36,473,500 under R8 to 89,514 under R9. Turn 631 checked nine named layouts. All five refusals preserved sealed signer state. In 300 further enrollments, R8, Device8W and R9 agreed on the outcome, pin digest and sealed state. These trials used synthetic stripped transactions and host ML-DSA-44 keys.
'''


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def run(args, timeout=120):
    env = dict(os.environ, SOURCE_DATE_EPOCH='0', PYTHONDONTWRITEBYTECODE='1')
    p = subprocess.run(args, cwd=ROOT, env=env, capture_output=True, timeout=timeout)
    if p.returncode:
        detail = (p.stdout + p.stderr).decode('utf-8', 'replace')
        raise RuntimeError(f'{args[0]} exited {p.returncode}\n{detail[-3500:]}')
    return p.stdout


def public_receipt():
    actual = digest(PUBLIC.read_bytes())
    check(actual == PUBLIC_HASH, 'Public v0.4 PDF digest differs from the published digest')
    lines = PUBLIC.with_name('SHA256SUMS.txt').read_text().splitlines()
    check(any(actual in line.lower() and PUBLIC.name in line for line in lines), 'Missing v0.4 manifest entry')
    return actual


def pinned_reader(tmp):
    try:
        import pypdf
    except ModuleNotFoundError as exc:
        if exc.name != 'pypdf':
            raise
        # The release venv has no pip. Import the verified pure-Python wheel directly.
        with urlopen('https://pypi.org/pypi/pypdf/5.9.0/json', timeout=20) as response:
            files = json.load(response)['urls']
        item, = [f for f in files if f['filename'] == WHEEL and f['digests']['sha256'] == WHEEL_HASH]
        check(item['url'].startswith('https://files.pythonhosted.org/'), 'Unexpected wheel origin')
        with urlopen(item['url'], timeout=25) as response:
            data = response.read(4 * 1024 * 1024 + 1)
        check(digest(data) == WHEEL_HASH, 'PDF reader wheel failed SHA-256 verification')
        wheel = tmp / WHEEL
        wheel.write_bytes(data)
        sys.path.insert(0, str(wheel))
        import pypdf
        return pypdf, f'{WHEEL} sha256={WHEEL_HASH}'
    return pypdf, f'installed pypdf {pypdf.__version__}'


def compact(text):
    text = unicodedata.normalize('NFKC', text).casefold()
    return re.sub(r'[^a-z0-9]', '', text)


EVIDENCE = {
    'Turn 595 fee outcomes': ('Core refused 15,210 sat', 'Core mined 15,211 sat', '169 vB'),
    'Turn 600 fee outcomes': ('Core refused 321,205 sat', 'Core first admitted 322,001 sat', '801 vB'),
    'STARK proof, verification time and transaction weight': ('578,212', '119.968', '582,174'),
    'Falcon qualification': ('65,536-byte stack', 'six invalid receipts', 'zero physical power measurements', 'Falcon remains under review'),
    'R9 freeze': ('36,473,500 under R8 to 89,514 under R9', 'All five refusals preserved sealed signer state', 'In 300 further enrollments'),
}


def missing(text):
    normalized = compact(text)
    return {label: [s for s in phrases if compact(s) not in normalized]
            for label, phrases in EVIDENCE.items() if any(compact(s) not in normalized for s in phrases)}


def verify_pages(pdf, tmp):
    binary = shutil.which('pdftotext')
    if binary:
        for options in ([], ['-layout']):
            text = run([binary, *options, '-enc', 'UTF-8', str(pdf), '-']).decode('utf-8')
            if not missing(text):
                return 'pdftotext ' + ('layout' if options else 'reading order')
    module, reader = pinned_reader(tmp)
    pages = module.PdfReader(str(pdf)).pages
    absent = missing('\n'.join(page.extract_text() or '' for page in pages))
    check(not absent, f'Missing evidence in full private PDF: {absent}')
    return reader


def verify(apply):
    public_hash = public_receipt()
    original = DRAFT.read_bytes()
    for name, expected in PINS.items():
        check(digest(DRAFT.with_name(name).read_bytes()) == expected, f'Architect source changed: {name}')
    section = SECTION.encode()
    if MARK.encode() in original:
        check(original.count(MARK.encode()) == 1 and section in original, 'Conflicting Falcon or R9 archive text')
        updated = original
    else:
        updated = original + b'\n' + section
    replays = {}
    for name in REPLAYS:
        path = Path(__file__).with_name(name)
        run([sys.executable, '-B', str(path)])
        replays[name] = {'source_sha256': digest(path.read_bytes()), 'exit': 0}
    with tempfile.TemporaryDirectory(prefix='sitoshi-release-') as directory:
        tmp = Path(directory)
        # Relative imports and data references must resolve from the archival draft directory.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.falcon-r9-', suffix='.typ', delete=False) as f:
            candidate = Path(f.name)
        try:
            candidate.write_bytes(updated)
            outputs = [tmp / 'first.pdf', tmp / 'second.pdf']
            for pdf in outputs:
                run(['typst', 'compile', '--root', str(ROOT), '--creation-timestamp', '0', str(candidate), str(pdf)])
            first, second = (p.read_bytes() for p in outputs)
            check(first.startswith(b'%PDF-') and first == second, 'Full private PDF builds differ or are invalid')
            reader = verify_pages(outputs[0], tmp)
            check(public_receipt() == public_hash, 'Public release changed during verification')
            check(DRAFT.read_bytes() == original, 'Archival draft changed during verification; retry against the new source')
            receipt = {'result': 'PASS', 'private_pdf_sha256': digest(first), 'private_pdf_bytes': len(first),
                       'source_sha256': digest(updated), 'public_v04_sha256': public_hash, 'reader': reader,
                       'evidence_checked': list(EVIDENCE), 'architect_source_hashes': PINS, 'repository_replays': replays,
                       'installed': apply, 'draft_changed': apply and updated != original}
            if apply and updated != original:
                candidate.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
                os.replace(candidate, DRAFT)
            return receipt
        finally:
            candidate.unlink(missing_ok=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--apply', action='store_true')
    print(json.dumps(verify(parser.parse_args().apply), sort_keys=True))
