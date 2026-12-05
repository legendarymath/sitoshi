"""Check the archived release PDFs. --repair adds independently pinned missing entries."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import tempfile


ROOT = Path(__file__).resolve().parents[2]
RELEASES = ROOT / 'specs/releases'
V01 = 'Sitoshi-PQ-BTC-v0.1.pdf'
V02 = 'Sitoshi-PQ-BTC-v0.2.pdf'
V03 = 'Sitoshi-PQ-BTC-v0.3.pdf'
PINS = {
    V01: '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018',
    V03: '68fb7f283bfe5d85efb4c7e6cef1098a1c501030f34d3e9edddb1431585a70de',
}
SIZES = {V01: 56483, V02: 321829, V03: 321829}
V02_PREFIX = 'ad9530ed54ec'
RECORD = re.compile(r'([0-9a-fA-F]{64})[ \t]+\*?([^/\\\s]+)')


def entries(raw):
    result = {}
    for line in raw.decode('utf-8-sig').splitlines():
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        match = RECORD.fullmatch(line.rstrip())
        if not match:
            raise ValueError(f'unrecognized checksum record: {line!r}')
        digest, name = match.groups()
        if name in result:
            raise ValueError(f'duplicate checksum entry for {name}')
        result[name] = digest.lower()
    return result


def reconcile(raw, observed, pins):
    existing = entries(raw)
    for name, digest in observed.items():
        if name in existing and existing[name] != digest:
            raise ValueError(f'manifest disagrees with PDF bytes for {name}')
        if name in pins and pins[name] != digest:
            raise ValueError(f'archived full digest disagrees with PDF bytes for {name}')
    missing = sorted(name for name in observed if name not in existing and name in pins)
    newline = b'\r\n' if b'\r\n' in raw else b'\n'
    candidate = raw
    if missing and raw and not raw.endswith(b'\n'):
        candidate += newline
    for name in missing:
        candidate += f'{pins[name]}  {name}'.encode('ascii') + newline
    return candidate, missing


def self_test():
    original = ('\ufeff' + PINS[V01] + '  ' + V01 + '\r\n').encode()
    candidate, added = reconcile(original, PINS, PINS)
    if added != [V03] or not candidate.startswith(original) or entries(candidate) != PINS:
        raise AssertionError('missing-entry repair failed')
    if reconcile(candidate, PINS, PINS) != (candidate, []):
        raise AssertionError('a second pass changed the manifest')
    unpinned = {**PINS, V02: 'a' * 64}
    if reconcile(candidate, unpinned, PINS) != (candidate, []):
        raise AssertionError('accepted an unpinned addition')
    for damaged in (candidate + f'{PINS[V03]}  {V03}\n'.encode(), candidate.replace(PINS[V03].encode(), b'0' * 64), candidate + b'malformed entry\n'):
        try:
            reconcile(damaged, PINS, PINS)
        except ValueError:
            continue
        raise AssertionError('accepted a conflicting, duplicate or malformed record')


def archived_v02_pin():
    # These council publication records predate this repair. Never synthesize a
    # full reference hash from the PDF currently being checked or from its prefix.
    records = ('release_v02_public_milestone.py', 'release_v03_publication_record.py')
    found = {}
    pattern = re.compile(r'(?<![0-9a-f])' + V02_PREFIX + r'[0-9a-f]{52}(?![0-9a-f])', re.I)
    for name in records:
        source = Path(__file__).with_name(name)
        if source.is_file():
            for digest in pattern.findall(source.read_text(encoding='utf-8-sig')):
                found.setdefault(digest.lower(), []).append(name)
    if len(found) > 1:
        raise ValueError('publication records contain conflicting v0.2 full digests')
    return next(iter(found.items()), (None, []))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repair', action='store_true')
    args = parser.parse_args()
    self_test()
    path = RELEASES / 'SHA256SUMS.txt'
    original = path.read_bytes()
    observed = {}
    for name, size in SIZES.items():
        data = (RELEASES / name).read_bytes()
        if len(data) != size or not data.startswith(b'%PDF-'):
            raise ValueError(f'unexpected PDF size or header for {name}')
        observed[name] = hashlib.sha256(data).hexdigest()
    if not observed[V02].startswith(V02_PREFIX):
        raise ValueError('v0.2 differs from the council inventory prefix')
    pins = dict(PINS)
    v02_pin, sources = archived_v02_pin()
    if v02_pin:
        pins[V02] = v02_pin
    candidate, additions = reconcile(original, observed, pins)
    if args.repair and additions:
        with tempfile.NamedTemporaryFile(dir=RELEASES, prefix='.sha256-', delete=False) as stream:
            staged = Path(stream.name)
            stream.write(candidate)
            stream.flush()
            os.fsync(stream.fileno())
        try:
            staged.chmod(stat.S_IMODE(path.stat().st_mode))
            if path.read_bytes() != original:
                raise RuntimeError('manifest changed during verification')
            os.replace(staged, path)
        finally:
            staged.unlink(missing_ok=True)
    final = path.read_bytes()
    if final != (candidate if args.repair else original):
        raise RuntimeError('manifest readback differs from expected bytes')
    actual_entries = entries(final)
    pending = sorted(name for name in observed if name not in actual_entries)
    print(json.dumps({'scope': 'RunPod repository release directory', 'pdf_sha256': observed, 'entries_added': additions if args.repair else [], 'missing_manifest_entries': pending, 'v02_full_pin_sources': sources, 'v03_manifest_verified': actual_entries.get(V03) == PINS[V03], 'manifest_sha256': hashlib.sha256(final).hexdigest()}, sort_keys=True))
    if pending and (not args.repair or pending != [V02] or v02_pin):
        raise SystemExit('release manifest is incomplete')
    if pending:
        print('PARTIAL: v0.3 verified. v0.2 still needs an independent full SHA-256 before its missing entry can be restored.')


if __name__ == '__main__':
    main()
