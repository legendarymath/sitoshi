"""Replay two pinned formal checks and stage the Turn 1920 archival correction."""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
PUBLIC_HASH = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
PINS = {
    'release_mldsa44_hint_reference_crossover_z3.py': ('2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c', 'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': ('058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb', '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33'),
}
MARK = '// release-editor: turn-1920-seed-restore-and-mayo-anchors'
ENTRY = '''// release-editor: turn-1920-seed-restore-and-mayo-anchors
== Wallet seed restoration and MAYO-2 verification charges

Turn 1920 tested four public 32-byte ML-DSA-44 seeds. Independent ring arithmetic reproduced each 1,312-byte public key and 2,560-byte expanded signing key byte for byte. Each restored key signed a payment digest that verified under the original public key. The 32 bytes cover the raw key-generation seed. Wallet metadata, signing-device latency and physical leakage require separate measurements.

Turn 1914 measured MAYO-2 verification at 0.542 times Falcon-padded-512 verification time on the server. Turn 1917 withdrew the earlier headline predicting slower MAYO-2 verification. Its rerun estimated a MAYO-2 charge of 781–782 WU using Falcon as the reference. At the upper estimate, MAYO-2 won through nine distinct keys in a 32-input sweep. The literal-weight comparison favored it through six. For payments sharing one key, the first win moved from five payments to four.

The same rerun estimated 3,861 WU using ML-DSA as the reference. The references therefore fall on opposite sides of the 1,017 WU threshold at which charging leaves the relative cost of a key-reference input unchanged. MAYO-2 admission and its consensus charge remain open pending the W3.1-d measurement.
'''


def digest(data):
    return hashlib.sha256(data).hexdigest()


def replay():
    results = {}
    for name, (source_hash, output_hash) in PINS.items():
        path = Path(__file__).resolve().with_name(name)
        if digest(path.read_bytes()) != source_hash:
            raise RuntimeError(f'Formal source changed: {name}')
        result = subprocess.run([sys.executable, str(path)], cwd=ROOT, stdout=subprocess.PIPE, check=True, timeout=90)
        output = result.stdout.replace(b'\r\n', b'\n')
        if output_hash not in {digest(output), digest(output.rstrip(b'\n')), digest(output.strip())}:
            raise RuntimeError(f'Formal output differs from the Turn 1912 receipt: {name}')
        results[name] = output_hash
    return results


def update_archive(install):
    original = DRAFT.read_bytes()
    entry = ENTRY.encode('utf-8')
    if b'\r\n' in original:
        entry = entry.replace(b'\n', b'\r\n')
    if MARK.encode() in original:
        if original.count(MARK.encode()) != 1 or entry not in original:
            raise RuntimeError('The existing archive entry differs. Review it before updating.')
        candidate = original
    else:
        newline = b'\r\n' if b'\r\n' in original else b'\n'
        candidate = original + newline * 2 + entry
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
        source = Path(tmp.name)
    try:
        source.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as folder:
            pdf = Path(folder) / 'editor-proof.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)], cwd=ROOT, check=True, timeout=120)
            with pdf.open('rb') as handle:
                if handle.read(5) != b'%PDF-':
                    raise RuntimeError('Draft compilation produced an invalid PDF header')
        if install and candidate != original:
            if DRAFT.read_bytes() != original:
                raise RuntimeError('The archival draft changed during compilation. Retry on the new draft.')
            shutil.copymode(DRAFT, source)
            os.replace(source, DRAFT)
        return {'candidate_sha256': digest(candidate), 'installed': DRAFT.read_bytes() == candidate}
    finally:
        source.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-archive', action='store_true')
    args = parser.parse_args()
    if digest(PUBLIC.read_bytes()) != PUBLIC_HASH:
        raise RuntimeError('Public v0.9 checksum differs from its release receipt')
    manifest = PUBLIC.with_name('SHA256SUMS.txt').read_text().splitlines()
    if not any(line.split() and line.split()[0].lower() == PUBLIC_HASH and Path(line.split()[-1].lstrip('*')).name == PUBLIC.name for line in manifest):
        raise RuntimeError('The release manifest does not bind the v0.9 filename to its checksum')
    results = replay()
    archive = update_archive(args.update_archive)
    print(json.dumps({'formal_replays': results, 'public_v09_sha256': PUBLIC_HASH, 'archive': archive, 'scope': 'formal replay and private draft compilation', 'status': 'PASS'}, sort_keys=True))


if __name__ == '__main__':
    main()
