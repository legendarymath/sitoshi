"""Audit the four release PDFs. --restore adds a verified, missing v0.4 entry."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import tempfile
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[2]
RELEASES = ROOT / 'specs' / 'releases'
MANIFEST = 'SHA256SUMS.txt'
HASHES = {
    'Sitoshi-PQ-BTC-v0.1.pdf': '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018',
    'Sitoshi-PQ-BTC-v0.2.pdf': 'ad9530ed54ec755652e774a51a1c9d74ef3d34350e0fecfb1ea1b27775430e10',
    'Sitoshi-PQ-BTC-v0.3.pdf': '68fb7f283bfe5d85efb4c7e6cef1098a1c501030f34d3e9edddb1431585a70de',
    'Sitoshi-PQ-BTC-v0.4.pdf': 'a007549d3a7e4404e0aaf2657e11b811fb5f5e9bbe91a65c0a5ee16764a8d3a4',
}
V04 = 'Sitoshi-PQ-BTC-v0.4.pdf'
SIZE = 411465
ROW = re.compile(r'([0-9a-f]{64})[ \t]+\*?(Sitoshi-PQ-BTC-v[0-9]+\.[0-9]+\.pdf)')


def checked_manifest(raw, restore):
    entries = {}
    for line in raw.decode('ascii').splitlines():
        if not line.strip():
            continue
        row = ROW.fullmatch(line)
        if row is None:
            raise ValueError(f'unrecognized checksum row: {line!r}')
        digest, name = row.groups()
        if name in entries:
            raise ValueError(f'duplicate checksum for {name}')
        entries[name] = digest
    for name in entries.keys() & HASHES.keys():
        if entries[name] != HASHES[name]:
            raise ValueError(f'conflicting archived checksum for {name}')
    missing = HASHES.keys() - entries.keys()
    if not missing:
        return raw
    if not restore or missing != {V04} or entries.keys() != HASHES.keys() - {V04}:
        raise ValueError(f'manifest requires review; missing {sorted(missing)}')
    newline = b'\r\n' if b'\r\n' in raw else b'\n'
    separator = b'' if raw.endswith(b'\n') else newline
    return raw + separator + f'{HASHES[V04]}  {V04}'.encode('ascii') + newline


def check_pdf(name, data):
    digest = hashlib.sha256(data).hexdigest()
    if digest != HASHES[name] or (name == V04 and len(data) != SIZE):
        raise ValueError(f'{name}: observed {len(data)} bytes, sha256={digest}')
    return {'bytes': len(data), 'sha256': digest}


def fetch_missing_pdf():
    url = 'https://raw.githubusercontent.com/legendarymath/sitoshi/HEAD/specs/releases/' + V04
    with urlopen(Request(url, headers={'User-Agent': 'Sitoshi-release-editor'}), timeout=15) as response:
        data = response.read(SIZE + 1)
    check_pdf(V04, data)
    return data


def install(path, data, previous):
    mode = 0o644 if previous is None else stat.S_IMODE(path.stat().st_mode)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as staged:
        temp = Path(staged.name)
    try:
        with temp.open('wb') as out:
            out.write(data)
            os.fchmod(out.fileno(), mode)
            out.flush()
            os.fsync(out.fileno())
        if previous is None:
            os.link(temp, path)  # Never overwrite an existing PDF.
        else:
            if path.read_bytes() != previous:
                raise RuntimeError('checksum manifest changed during verification')
            os.replace(temp, path)
    finally:
        temp.unlink(missing_ok=True)


def self_test():
    prefix = b''.join(f'{digest}  {name}\n'.encode() for name, digest in HASHES.items() if name != V04)
    suffix = f'{HASHES[V04]}  {V04}\n'.encode()
    for newline in (b'\n', b'\r\n'):
        prior = prefix.replace(b'\n', newline)
        full = prior + suffix.replace(b'\n', newline)
        for raw in (prior, prior.rstrip(b'\r\n')):
            if checked_manifest(raw, True) != full:
                raise RuntimeError('repair changed historical rows')
        if checked_manifest(full, True) != full:
            raise RuntimeError('second repair changed manifest bytes')
    for raw, restore in ((prefix, False), (prefix + suffix + suffix, True), (prefix + b'0' * 64 + suffix[64:], True), (suffix, True)):
        try:
            checked_manifest(raw, restore)
        except ValueError:
            continue
        raise RuntimeError('invalid manifest passed self-test')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--restore', action='store_true')
    args = parser.parse_args()
    self_test()
    manifest = RELEASES / MANIFEST
    before = manifest.read_bytes()
    after = checked_manifest(before, args.restore)
    receipts = {}
    recovered = None
    for name in HASHES:
        path = RELEASES / name
        if args.restore and name == V04 and not path.exists():
            recovered = fetch_missing_pdf()
            data = recovered
        else:
            data = path.read_bytes()
        receipts[name] = check_pdf(name, data)
    if recovered is not None:
        install(RELEASES / V04, recovered, None)
    if after != before:
        install(manifest, after, before)
    persisted = manifest.read_bytes()
    if persisted != after or checked_manifest(persisted, False) != persisted:
        raise RuntimeError('manifest readback failed')
    subprocess.run(['sha256sum', '--check', '--strict', MANIFEST], cwd=RELEASES, check=True)
    print(json.dumps({'scope': 'RunPod checkout', 'manifest_action': 'appended v0.4' if before != after else 'already complete', 'recovered_missing_pdf': recovered is not None, 'manifest_sha256': hashlib.sha256(persisted).hexdigest(), 'pdfs': receipts}, sort_keys=True))


if __name__ == '__main__':
    main()
