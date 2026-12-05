"""Verify the private archival correction for council Turns 636 and 638."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import urllib.request

from z3 import Ints, Or, Solver, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.4.pdf'
PUBLIC_SHA = 'a007549d3a7e4404e0aaf2657e11b811fb5f5e9bbe91a65c0a5ee16764a8d3a4'
WHEEL_SHA = 'be10a4c54202f46d9daceaa8788be07aa8cd5ea8c25c529c50dd509206382c35'
SOURCES = {
    'sit_bip_0102_r57_g4_display_freeze.py': '1482a4e7af1b8d3d143acbf8d8415ff5f6cd72d4c56fffb1187a137ccb605278',
    'sit_bip_0103_v05_r9_freeze.py': 'a93701486113886febd7173c986c1e2d0eb8bb8e1773cf00d325a1dbaec49205',
}
MARK = '// release-editor: turns 636 and 638'
TITLE = 'Sweep replacement fees and chained funding'
NOTE = (MARK + '\n#pagebreak(weak: true)\n= ' + TITLE + '''

*SIT-BIP-0102 wallet display.* Turn 600 measured an 801 vB prior transaction for which the wallet had recorded an 805 vB estimate. The wallet displayed 321,205 sat. Bitcoin Core 28 first admitted the replacement at 322,001 sat. Turn 636 reproduced that admission threshold with the R5.7-g4 display. The device records a lower bound on the prior size using only non-DEFAULT signatures it made or verified. It keeps unverified co-signer inputs in the upper bound for the proposed replacement. A log entry written before g4 counts as missing. The device may tighten a prior entry after checking the transaction ID and verifying additional signatures. The Turn 636 arithmetic checks covered 32 device views under three relay policies. Its 30,000 sampled histories contained zero underquotes. The 322,001 sat figure describes mempool admission in the Turn 600 fixture.

*SIT-BIP-0103 signer enrollment.* The Turn 631 R9 freeze preserved signer state on five refused layouts. Turn 638 tested a different layout in which one deposit transaction also serves as the parent of another deposit transaction. R9 charges the shared bytes in both maps. R8 accepted the 31-body fixture. R9 refused it at 2,033,849 distinct bytes against a nominal 4,000,000-byte allowance. On the 30-body fixture, R9 hashed 3.93 times the distinct bytes. These measurements qualify the earlier R9 hash bound, whose denominator counted bodies separately in each map.

The Red-Team S23-c implementation reused byte-identical funding bodies across roles. It accepted the 60-body fixture at 3,936,394 distinct bytes and hashed 2.00 times the distinct bytes on the 30-body fixture. This is evidence for a correction to the v0.5 candidate. Sign-off awaits a verified Architect implementation or an explicit council decision to defer R9. Public v0.4 retains SIT-BIP-0102 R5.4 and SIT-BIP-0103 R8.
''').encode('utf-8')


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run(argv, env=None):
    result = subprocess.run(argv, cwd=ROOT, env=env, capture_output=True, timeout=120)
    if result.returncode:
        detail = (result.stdout + result.stderr).decode(errors='replace')
        raise RuntimeError(f'{argv[0]} exited {result.returncode}\n{detail[-3000:]}')
    return result.stdout


def prove_accounting():
    weight, known, actual, possible = Ints('weight known actual possible')
    fee = Solver()
    fee.add(weight > 0, known >= 0, known <= actual, actual <= possible)
    lower, signed, upper = [(weight + width + 3) / 4 for width in (known, actual, possible)]
    fee.add(Or(lower > signed, signed > upper))
    require(fee.check() == unsat, 'Signed vsize falls outside the device bounds')

    funding_only, parent_only, overlap = Ints('funding_only parent_only overlap')
    bodies = Solver()
    bodies.add(funding_only >= 0, parent_only >= 0, overlap >= 0)
    distinct = funding_only + parent_only + overlap
    per_map = (funding_only + overlap) + (parent_only + overlap)
    bodies.add(Or(per_map - distinct != overlap, per_map > 2 * distinct, per_map < distinct))
    require(bodies.check() == unsat, 'Funding and parent byte accounting failed')
    return {'signed_vsize_outside_bounds': 'unsat', 'per_map_charge_identity_violation': 'unsat'}


def pdf_text(pdf, tmp):
    binary = shutil.which('pdftotext')
    if binary:
        return run([binary, '-enc', 'UTF-8', str(pdf), '-']).decode('utf-8')
    try:
        from pypdf import PdfReader
    except ImportError:
        name = 'pypdf-5.9.0-py3-none-any.whl'
        with urllib.request.urlopen('https://pypi.org/pypi/pypdf/5.9.0/json', timeout=15) as response:
            files = json.load(response)['urls']
        entry = next(item for item in files if item['filename'] == name and item['digests']['sha256'] == WHEEL_SHA)
        with urllib.request.urlopen(entry['url'], timeout=30) as response:
            data = response.read()
        require(digest(data) == WHEEL_SHA, 'PDF reader checksum mismatch')
        wheel = tmp / name
        wheel.write_bytes(data)
        sys.path.insert(0, str(wheel))
        from pypdf import PdfReader
    return '\n'.join(page.extract_text() or '' for page in PdfReader(str(pdf)).pages)


def compact(value):
    return ''.join(value.casefold().split())


def verify(apply):
    require(digest(PUBLIC.read_bytes()) == PUBLIC_SHA, 'Public v0.4 checksum mismatch')
    for filename, expected in SOURCES.items():
        require(digest((DRAFT.parent / filename).read_bytes()) == expected, f'Frozen source differs: {filename}')
    proofs = prove_accounting()
    replays = {}
    for filename in ('release_slh_serialized_input_ceiling_z3.py', 'release_block_weight_archive_replay.py'):
        script = Path(__file__).resolve().with_name(filename)
        output = run([sys.executable, str(script)])
        replays[filename] = {'exit': 0, 'source_sha256': digest(script.read_bytes()), 'stdout_sha256': digest(output)}

    original = DRAFT.read_bytes()
    if MARK.encode() in original:
        require(original.count(MARK.encode()) == 1 and NOTE in original, 'Archival correction was edited or duplicated')
        revised = original
    else:
        revised = original + b'\n\n' + NOTE
    env = dict(os.environ, SOURCE_DATE_EPOCH='1704067200')
    with tempfile.TemporaryDirectory() as tmp_name:
        tmp = Path(tmp_name)
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.release-review-', suffix='.typ', delete=False) as f:
            staged = Path(f.name)
        try:
            staged.write_bytes(revised)
            shutil.copymode(DRAFT, staged)
            first, second = tmp / 'first.pdf', tmp / 'second.pdf'
            for out in (first, second):
                run(['typst', 'compile', '--root', str(ROOT), str(staged), str(out)], env=env)
            pdf = first.read_bytes()
            require(pdf.startswith(b'%PDF-') and pdf == second.read_bytes(), 'Private PDF builds differ or are invalid')
            rendered = compact(pdf_text(first, tmp))
            title = compact(TITLE)
            require(title in rendered, 'Archival heading missing from rendered PDF')
            section = rendered.rsplit(title, 1)[-1]
            for phrase in ('321,205 sat', '322,001 sat', 'mempool admission', '2,033,849 distinct bytes', '3.93 times', '3,936,394 distinct bytes', '2.00 times', 'Public v0.4 retains'):
                require(compact(phrase) in section, f'Missing from rendered correction: {phrase}')
            require(DRAFT.read_bytes() == original, 'Private draft changed during verification')
            require(digest(PUBLIC.read_bytes()) == PUBLIC_SHA, 'Public v0.4 changed during verification')
            changed = revised != original
            receipt = {'result': 'PASS', 'z3': proofs, 'repository_replays': replays, 'prior_draft_sha256': digest(original), 'verified_draft_sha256': digest(revised), 'private_pdf_bytes': len(pdf), 'private_pdf_sha256': digest(pdf), 'public_v04_sha256': PUBLIC_SHA, 'installed_change': apply and changed}
            if apply and changed:
                os.replace(staged, DRAFT)
            return receipt
        finally:
            staged.unlink(missing_ok=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--apply', action='store_true', help='Install the verified private Typst edit')
    print(json.dumps(verify(parser.parse_args().apply), sort_keys=True))
