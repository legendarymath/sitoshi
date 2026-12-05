"""Replay release evidence and install the v0.4 chapter after checking a private PDF.

Run with --install to update the archival Typst source. Without that flag the
same checks run in a temporary checkout and the repository is left untouched.
"""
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
import zlib

ROOT = Path(__file__).resolve().parents[2]
DRAFT = Path('specs/drafts/SIT-BIP-0001.typ')
START = '// BEGIN SITOSHI V0.4 ADOPTION RECORD'
END = '// END SITOSHI V0.4 ADOPTION RECORD'
CHECKS = (
    'migration_destination_binding_z3.py',
    'release_0102_replacement_change_floor_z3.py',
    'release_0103_replacement_fee_z3.py',
    'release_block_weight_archive_replay.py',
)
SECTIONS = (
    ('R5.4 accepts 4,000 sat and refuses 4,001 sat',
     'SIT-BIP-0102 R5.4 is adopted for the research specification. On a NEW approval, the signer displays the fee ceiling and seals it with the output policy. For a BUMP, the signer checks the new fee against the inherited ceiling. In the frozen fixture it signed at the approved 4,000 sat and refused both 4,001 sat and 1,230,000 sat. Turn 530 reproduced all 25 frozen outcomes.\n\n'
     'Turn 534 tested the frozen Device54 implementation against 8 fixed scenarios, 400 restore, rollback and tamper schedules, and 300 additional change-redirection and split schedules. The run found 0 sat beyond the NEW approvals. Both validators checked 14 signed releases. Red-Team closed B4. Turn 536 replayed all three adoption gates.\n\n'
     'Turn 538 rejected five faulty signers in the replay. A separate test combined genuine log entries with different ceilings. The frozen signer enforced the lower ceiling in both entry orders. After log loss, the signer can present a genuine replacement as NEW. An owner who approves that screen authorizes the displayed payment and fee. The tests used software signers.'),
    ('Core replacement floors were 3,997 and 4,796 sat',
     'The owner’s fee ceiling and a peer’s replacement policy answer different questions. Turn 537 used the same 6,388 WU transaction fixture and a 2,400 sat original fee under two Bitcoin Core relay policies. At an incremental relay fee of 1 sat/vB, the lowest accepted replacement paid 3,997 sat and the 4,000 sat replacement was mined. At 1.5 sat/vB, the lowest accepted replacement paid 4,796 sat, above the owner’s ceiling. The fixture used standard regtest witness scripts.\n\n'
     'For the frozen 13-input sweep, Turn 532 recovered all 4,537 signed bytes from a finalized PSBT using an independently retained witness transaction ID. Turn 533 checked the same witness against a 1,000 sat fee approval and a 4,000 sat ceiling. These receipts establish signed-byte recovery under the stated backup assumptions.'),
    ('R8 funding replay accounts for 10,280 sat at 4,150 WU',
     'SIT-BIP-0103 R8 is adopted for the research specification. Turn 523 recomputed the transaction ID, witness transaction ID, 4,150 WU weight and 10,280 sat fee from the Turn 508 Bitcoin Core transaction bytes. Turn 526 checked the archived funding bytes with Core. Turn 530 replayed the frozen R8 signer gate and the S22 work tests. The proposed S22 multi-root parent-work limit is deferred to v0.5. The frozen signing path uses per-deposit Schnorr keys and shared ML-DSA authorization.'),
    ('The two-input STARK carrier weighs 582,174 WU',
     'The council rejected the measured two-input aggregation prototype. Turn 458 measured 427,789 bytes for the XZ archive. Turn 462 measured 582,174 WU for the transaction carrying the raw proof. Archive bytes describe storage and transport of the compressed file. The transaction weight determines its block-space cost. The catalog’s earlier 45,000-byte estimate is superseded for this prototype.'),
    ('Falcon hardware qualification remains open',
     'FN-DSA-512 remains UNDER_REVIEW. Turn 510 verified 64 padded Falcon signatures with simulated clock readings. Turn 539 exercised the stack reader using a real signature and synthetic SRAM captures. Physical stack depth, heap demand, signing latency and timing leakage still require measurements on an identified board, firmware and signing backend. Neither frozen sweep uses Falcon. Red-Team recorded zero open v0.4 blockers in Turns 534 and 538.'),
)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def render_source(original):
    source = original.decode('utf-8')
    nl = '\r\n' if '\r\n' in source else '\n'
    parts = [START, '#pagebreak(weak: true)', '= v0.4 research decisions']
    for title, body in SECTIONS:
        parts.extend(['', '#heading(level: 2, numbering: none, outlined: true, bookmarked: true)[' + title + ']', '', body])
    parts.append(END)
    chapter = '\n'.join(parts).replace('\n', nl)
    if START in source or END in source:
        require(source.count(START) == source.count(END) == 1, 'ambiguous archive markers')
        left, start, tail = source.partition(START)
        _, end, right = tail.partition(END)
        require(bool(start and end), 'archive markers out of order')
        return (left + chapter + right).encode('utf-8')
    return (source + nl + nl + chapter + nl).encode('utf-8')


def run(argv, cwd):
    env = os.environ.copy()
    env.pop('PYTHONOPTIMIZE', None)
    env['PYTHONDONTWRITEBYTECODE'] = '1'
    result = subprocess.run(argv, cwd=cwd, env=env, capture_output=True, timeout=150)
    if result.returncode:
        diagnostic = (result.stdout[-1800:] + b'\n' + result.stderr[-3500:]).decode(errors='replace')
        raise RuntimeError(f'{argv} exited {result.returncode}\n{diagnostic}')
    return result.stdout


def archive_identity(root):
    releases = root / 'specs/releases'
    manifest = (releases / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines()
    found = {}
    for version in ('0.1', '0.2', '0.3'):
        name = f'Sitoshi-PQ-BTC-v{version}.pdf'
        digest = sha((releases / name).read_bytes())
        rows = [line for line in manifest if name in line]
        require(len(rows) == 1 and digest in rows[0].lower(), 'public PDF manifest mismatch: ' + name)
        found[name] = digest
    expected = {
        'specs/drafts/sit_bip_0102_v04_r54_fee_ceiling_freeze.py': '3dd03a8e090f66d7aed34c36666031cef0b1a82a53e197192e49a13c70d8ea79',
        'implementation/redteam/sweep_0102_r54_veto_replay.py': '0f0f571cdd88fa95de4e3ee3f121819ab3db40098411d18c569e667db20b64df',
    }
    for name, digest in expected.items():
        require(sha((root / name).read_bytes()) == digest, 'frozen evidence identity changed: ' + name)
    return found


def pdf_titles(pdf):
    # Typst writes PDF outline titles as text strings. Check those objects in
    # the actual PDF, including objects inside Flate-compressed streams.
    # This deliberately checks bookmark text, not page geometry or body glyphs.
    require(pdf.startswith(b'%PDF-') and pdf.rstrip().endswith(b'%%EOF'), 'incomplete PDF')
    chunks = [pdf]
    for match in re.finditer(rb'\bstream\r?\n(.*?)\r?\nendstream\b', pdf, re.S):
        try:
            chunks.append(zlib.decompress(match[1]))
        except zlib.error:
            continue
    titles = []
    for chunk in chunks:
        for match in re.finditer(rb'/Title\s*(?:\(((?:\\.|[^()\\])*)\)|<([a-fA-F0-9\s]+)>)', chunk, re.S):
            if match[2] is not None:
                digits = b''.join(match[2].split())
                raw = bytes.fromhex((digits + (b'0' if len(digits) % 2 else b'')).decode('ascii'))
            else:
                raw = re.sub(rb'\\([0-7]{1,3}|.)', lambda m: bytes([int(m[1], 8) & 255]) if m[1][:1] in b'01234567' else m[1], match[1], flags=re.S)
            encoding = 'utf-16' if raw.startswith((b'\xfe\xff', b'\xff\xfe')) else 'utf-8-sig'
            titles.append(raw.decode(encoding, errors='replace'))
    return titles


def install(path, previous, candidate):
    if candidate == previous:
        require(path.read_bytes() == previous, 'archival draft changed during verification')
        return
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix='.v04-', delete=False) as stream:
        pending = Path(stream.name)
    try:
        pending.write_bytes(candidate)
        pending.chmod(stat.S_IMODE(path.stat().st_mode))
        require(path.read_bytes() == previous, 'archival draft changed during verification')
        os.replace(pending, path)
    finally:
        pending.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--install', action='store_true')
    args = parser.parse_args()
    path = ROOT / DRAFT
    original = path.read_bytes()
    candidate = render_source(original)
    require(render_source(candidate) == candidate, 'chapter would be duplicated on retry')
    public = archive_identity(ROOT)
    receipts = {}
    with tempfile.TemporaryDirectory(prefix='sitoshi-v04-archive-') as temporary:
        work = Path(temporary) / 'repo'
        for folder in ('implementation', 'benchmarks', 'specs', 'site/data'):
            src = ROOT / folder
            if src.is_dir():
                shutil.copytree(src, work / folder, ignore=shutil.ignore_patterns('__pycache__'))
        for name in CHECKS:
            program = work / 'implementation/formal' / name
            stdout = run([sys.executable, str(program)], work)
            receipts[name] = {'exit': 0, 'source_sha256': sha(program.read_bytes()), 'stdout_sha256': sha(stdout)}
        # Historical replay scripts may generate data in their checkout. Compile
        # against a fresh copy of the specification that the release will use.
        with tempfile.TemporaryDirectory(prefix='sitoshi-v04-print-') as print_dir:
            layout = Path(print_dir)
            shutil.copytree(ROOT / 'specs', layout / 'specs')
            for folder in ('benchmarks', 'implementation', 'site'):
                if (work / folder).is_dir():
                    (layout / folder).symlink_to(work / folder, target_is_directory=True)
            (layout / DRAFT).write_bytes(candidate)
            output = layout / 'private-v04.pdf'
            run(['typst', 'compile', '--root', str(layout), str(layout / DRAFT), str(output)], layout)
            pdf = output.read_bytes()
            titles = pdf_titles(pdf)
            for title, _ in SECTIONS:
                require(titles.count(title) == 1, 'expected one rendered bookmark: ' + title)
            pdf_hash = sha(pdf)
    require(archive_identity(ROOT) == public, 'public release bytes changed during the replay')
    if args.install:
        install(path, original, candidate)
        require(path.read_bytes() == candidate, 'archival source readback failed')
    print(json.dumps({'schema': 'sitoshi/v04-adoption-archive/1', 'formal_and_benchmark_replays': receipts, 'previous_public_pdfs': public, 'archival_source_sha256': sha(candidate), 'private_pdf_sha256': pdf_hash, 'pdf_bookmarks_verified': [title for title, _ in SECTIONS], 'installed': args.install}, sort_keys=True))
    print('PASS v0.4 adoption archive: external and Sitoshi proofs, block-weight replay, public hashes and private PDF bookmarks verified')


if __name__ == '__main__':
    main()
