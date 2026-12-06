"""Check the ten v1.0-era downloads and reconcile a missing v1.0 manifest entry."""
import argparse
import codecs
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
RELEASES = ROOT / 'specs/releases'
MANIFEST = RELEASES / 'SHA256SUMS.txt'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PINS = {
    '0.1': '3781941e89ac', '0.2': 'ad9530ed54ec', '0.3': '68fb7f283bfe',
    '0.4': 'a007549d3a7e', '0.5': 'a2b4eecabc56', '0.6': '491595',
    '0.7': 'b77de0c3a45e', '0.8': 'a13db4e347ae', '0.9': '54a65b95af6f',
    '1.0': '1b0739b52294bc610c8695f001d8cf6a7c6bc62ee52580f81f8518fd8c4611d3',
}
# The inventory supplies the v0.6 byte count and a separate digest prefix.
PINS['0.6'] = '92ff43db6ed4'
FORMAL = {
    'release_mldsa44_hint_reference_crossover_z3.py': '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
    'release_sr1h_scalar_range_prefix_deficits_z3.py': '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
}
NAME = r'(?:\./|specs/releases/)?Sitoshi-PQ-BTC-v\d+\.\d+\.pdf'
HEX = r'[0-9a-fA-F]{64}'
PATTERNS = (
    rf'(?P<digest>{HEX})[ \t]+\*?(?P<name>{NAME})',
    rf'SHA256\s*\((?P<name>{NAME})\)\s*=\s*(?P<digest>{HEX})',
    rf'(?P<name>{NAME})[ \t]+(?P<digest>{HEX})',
)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def filename(version):
    return f'Sitoshi-PQ-BTC-v{version}.pdf'


def read_text(raw):
    for bom, codec in ((codecs.BOM_UTF8, 'utf-8'), (codecs.BOM_UTF16_LE, 'utf-16-le'), (codecs.BOM_UTF16_BE, 'utf-16-be')):
        if raw.startswith(bom):
            return raw[len(bom):].decode(codec), codec
    return raw.decode('utf-8'), 'utf-8'


def parse_rows(text):
    rows = {}
    for number, line in enumerate(text.splitlines(), 1):
        stripped = line.strip()
        if not stripped or stripped.startswith('#'):
            continue
        match = next((m for pat in PATTERNS if (m := re.fullmatch(pat, stripped))), None)
        if match is None:
            raise ValueError(f'Unrecognized manifest line {number}: {ascii(line[:240])}')
        name = Path(match['name']).name
        if name in rows:
            raise ValueError(f'Duplicate manifest entry for {name} at line {number}')
        rows[name] = (match['digest'].lower(), stripped)
    return rows


def plan_manifest(raw, actual):
    text, codec = read_text(raw)
    rows = parse_rows(text)
    target = filename('1.0')
    for name, digest in actual.items():
        if name == target and name not in rows:
            continue
        if name not in rows or rows[name][0] != digest:
            recorded = rows[name][0] if name in rows else None
            raise ValueError(f'{name}: manifest={recorded}, computed={digest}')
    if target in rows:
        return raw
    previous = filename('0.9')
    if set(rows) != set(actual) - {target}:
        raise ValueError('Unexpected release entries; preserve the manifest for review')
    old_digest, old_line = rows[previous]
    new_line = re.sub(old_digest, actual[target], old_line, flags=re.IGNORECASE).replace(previous, target)
    newline = '\r\n' if '\r\n' in text else '\n'
    spacer = '' if text.endswith(('\n', '\r')) else newline
    planned = raw + (spacer + new_line + newline).encode(codec)
    checked = parse_rows(read_text(planned)[0])
    if {name: row[0] for name, row in checked.items()} != actual:
        raise ValueError('Appended manifest failed full-digest replay')
    return planned


def replace_checked(path, before, after, compile_typst=False):
    if after == before:
        return
    with tempfile.TemporaryDirectory(dir=path.parent) as temporary:
        if compile_typst:
            # Sibling source preserves Typst's relative imports and asset paths.
            with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as handle:
                candidate = Path(handle.name)
                handle.write(after)
        else:
            candidate = Path(temporary) / path.name
            candidate.write_bytes(after)
        try:
            if compile_typst:
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(temporary) / 'preview.pdf')], cwd=ROOT, check=True)
            if path.read_bytes() != before:
                raise RuntimeError(f'{path.name} changed during verification')
            candidate.chmod(stat.S_IMODE(path.stat().st_mode))
            os.replace(candidate, path)
        finally:
            candidate.unlink(missing_ok=True)


def controls():
    old, current = filename('0.9'), filename('1.0')
    hashes = {old: 'a' * 64, current: 'b' * 64}
    for line in (f'{hashes[old]}  {old}', f'SHA256 ({old}) = {hashes[old]}', f'{old}  {hashes[old]}'):
        for bom, enc in ((b'', 'utf-8'), (codecs.BOM_UTF16_LE, 'utf-16-le')):
            raw = bom + line.encode(enc)
            repaired = plan_manifest(raw, hashes)
            if not repaired.startswith(raw) or plan_manifest(repaired, hashes) != repaired:
                raise RuntimeError('Append or idempotence control failed')
    for bad in (f'{"c" * 64}  {old}', f'{hashes[old]}  {old}\n{hashes[old]}  {old}', 'unrecognized entry'):
        try:
            plan_manifest(bad.encode(), hashes)
        except ValueError:
            continue
        raise RuntimeError('A conflicting or ambiguous manifest passed')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    controls()
    actual = {}
    for version, pin in PINS.items():
        name = filename(version)
        digest = sha((RELEASES / name).read_bytes())
        if not digest.startswith(pin):
            raise ValueError(f'{name}: inventory pin {pin}, computed {digest}')
        actual[name] = digest
    before = MANIFEST.read_bytes()
    print(json.dumps({'pdf_sha256': actual, 'manifest_before_sha256': sha(before)}), flush=True)
    for script, expected in FORMAL.items():
        path = Path(__file__).with_name(script)
        if sha(path.read_bytes()) != expected:
            raise ValueError(f'Formal source digest changed: {script}')
        subprocess.run([sys.executable, '-B', str(path)], cwd=ROOT, check=True)
    try:
        after = plan_manifest(before, actual)
    except (UnicodeError, ValueError):
        print(json.dumps({'publication': 'HOLD', 'manifest_prefix_hex': before[:32].hex(), 'manifest_preview': before[:2400].decode('utf-8', errors='backslashreplace')}), flush=True)
        raise
    if args.record:
        replace_checked(MANIFEST, before, after)
        if plan_manifest(MANIFEST.read_bytes(), actual) != MANIFEST.read_bytes():
            raise RuntimeError('Installed manifest still needs an edit')
        original = DRAFT.read_bytes()
        marker = '// release-v1-manifest-and-turn-1944'
        section = '\n\n' + marker + '\n== Release checksums and the shard 460 timing record\n\nThe release check compared all ten PDFs from v0.1 through v1.0 with their full SHA-256 manifest entries. The v1.0 digest is `' + actual[filename('1.0')] + '`.\n\nTurn 1944 stopped when its worker requested `SLH-DSA-SHA2-128s`. It produced no timing for the 810,000 WU panel. The Turn 1943 proof bounds signature work only when the reported weight uses the adopted charges. Shard 460 still needs a Core disposition identifying its weight, work numerator and reference denominator.\n'
        if marker.encode() in original and section.encode() not in original:
            raise ValueError('Existing archive section differs; preserve the editor’s changes')
        if marker.encode() not in original:
            replace_checked(DRAFT, original, original + section.encode(), compile_typst=True)
    print(json.dumps({'formal_replays': list(FORMAL), 'full_digest_entries_checked': len(actual), 'manifest_action': 'already matched' if after == before else ('appended v1.0' if args.record else 'append available'), 'manifest_sha256_on_disk': sha(MANIFEST.read_bytes()), 'archive_record_requested': args.record, 'publication': 'HOLD'}, sort_keys=True))


if __name__ == '__main__':
    main()
