"""Check lossless transport of the published T1074 proof. Run from the repo root.

An explicit --receipt may point to the raw proof or its JSON receipt. Compression
is an offline experiment. Bitcoin Core accepted the ordinary signed transaction.
The native research verifier checked the separate seed proof.
"""
import argparse
import base64
import binascii
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import zlib

import z3

ROOT = Path(__file__).resolve().parents[2]
SIZE = 3_272_776
PROOF_HASH = 'a033bca4ea57e1c3937c6c0bdabb1b2fdd73bb0eceb563a1de1cca3a7e00d77b'
PDF_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
BLOCK = 4_000_000
ARCHIVE = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
BEGIN = '// BEGIN release-0501-t1074-transport\n'
END = '// END release-0501-t1074-transport\n'
REPLAYS = ('implementation/formal/release_pq_frame_overhead_z3.py',
           'implementation/formal/release_ots_key_reference_scope_z3.py')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def from_json(value):
    if isinstance(value, dict):
        for child in value.values():
            yield from from_json(child)
    elif isinstance(value, list):
        if len(value) == SIZE and all(type(v) is int and 0 <= v < 256 for v in value):
            yield bytes(value)
        else:
            for child in value:
                if isinstance(child, (str, list, dict)):
                    yield from from_json(child)
    elif isinstance(value, str):
        if len(value) == 2 * SIZE:
            try:
                yield bytes.fromhex(value)
            except ValueError:
                pass
        elif len(value) == 4 * ((SIZE + 2) // 3):
            try:
                yield base64.b64decode(value, altchars=b'-_', validate=True)
            except (ValueError, binascii.Error):
                pass


def locate_proof(explicit):
    raw, receipts = [], []
    if explicit is not None:
        candidates = [explicit.resolve(strict=True)]
    else:
        skip = {'target', 'venv', 'node_modules', '__pycache__', 'chainstate', 'blocks'}
        for directory, dirs, files in os.walk(ROOT):
            dirs[:] = [d for d in dirs if d not in skip and not d.startswith('.')]
            for name in files:
                p = Path(directory) / name
                if p.is_symlink() or not p.is_file():
                    continue
                n = p.stat().st_size
                if n == SIZE:
                    raw.append(p)
                elif p.suffix.lower() == '.json' and SIZE < n <= 64 * 1024 * 1024:
                    receipts.append(p)
        receipts.sort(key=lambda p: (not any(s in str(p).lower() for s in ('bip86', '1074', 'spend_bound')), str(p)))
        candidates = sorted(raw) + receipts
    for p in candidates:
        if p.stat().st_size == SIZE:
            data = p.read_bytes()
            if sha(data) == PROOF_HASH:
                return p, data
        elif p.suffix.lower() == '.json':
            with p.open(encoding='utf-8-sig') as stream:
                for data in from_json(json.load(stream)):
                    if len(data) == SIZE and sha(data) == PROOF_HASH:
                        return p, data
    raise RuntimeError('T1074 proof bytes unavailable. Supply --receipt with the preserved proof or its JSON receipt. A printed digest alone is insufficient.')


def transpose(data):
    return b''.join(data[i::8] for i in range(8))


def untranspose(data):
    restored = bytearray(len(data))
    pos = 0
    for i in range(8):
        count = len(range(i, len(data), 8))
        restored[i::8] = data[pos:pos + count]
        pos += count
    return bytes(restored)


def decode(frame):
    if frame[:1] not in (b'D', b'S'):
        raise ValueError('unknown experiment tag')
    decoder = zlib.decompressobj()
    plain = decoder.decompress(frame[1:], SIZE + 1)
    if len(plain) != SIZE or not decoder.eof or decoder.unused_data or decoder.unconsumed_tail:
        raise ValueError('wrong output length or stream boundary')
    return untranspose(plain) if frame[:1] == b'S' else plain


def require_rejection(frame):
    try:
        decode(frame)
    except (ValueError, zlib.error):
        return
    raise AssertionError('invalid transport frame accepted')


def compact_size(n):
    return 1 if n < 253 else 3 if n <= 65535 else 5 if n <= 0xffffffff else 9


def block_bound(nbytes):
    # One already-counted witness item per proof, including its CompactSize length.
    # All other block weight is a nonnegative variable. Zero overhead deliberately
    # relaxes the real block format, giving only an upper bound for a complete block.
    item = nbytes + compact_size(nbytes)
    limit = BLOCK // item
    count, other = z3.Ints('proof_count other_wu')
    solver = z3.Solver()
    solver.add(count >= 0, other >= 0, count * item + other <= BLOCK)
    if solver.check(count > limit) != z3.unsat or solver.check(count == limit, other == 0) != z3.sat:
        raise AssertionError('unexpected block-budget result')
    return {'bytes': nbytes, 'one_item_wu': item, 'proof_count_upper_bound': limit,
            'remaining_wu_at_upper_bound': BLOCK - limit * item,
            'strictly_below_30000_bytes': nbytes < 30_000}


def replay_baselines():
    hashes = {}
    for rel in REPLAYS:
        p = ROOT / rel
        proc = subprocess.run([sys.executable, str(p)], cwd=ROOT, capture_output=True, text=True, timeout=60)
        if proc.returncode:
            raise RuntimeError(f'{rel} failed: {(proc.stdout + proc.stderr)[-2000:]}')
        hashes[rel] = sha(p.read_bytes())
    return hashes


def check_public_release():
    folder = ROOT / 'specs/releases'
    pdf = folder / 'Sitoshi-PQ-BTC-v0.7.pdf'
    lines = (folder / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines()
    if sha(pdf.read_bytes()) != PDF_HASH or not any(PDF_HASH in line.lower() and pdf.name in line for line in lines):
        raise AssertionError('public v0.7 or its manifest entry differs')


def archive(rows):
    raw, direct, shuffled = (rows[k] for k in ('published', 'deflate', 'shuffle_deflate'))
    section = (BEGIN + '== SIT-BIP-0501: a seed proof for a funded BIP-86 payment\n\n'
        'Turn 1074 bound the seed proof to a funded outpoint, its amount and its destination. '
        'Bitcoin Core accepted the ordinary signed regtest spend. The separate native verifier checked the proof '
        'against both public master-key halves and rejected all nine recorded changes to the payment, master outputs or proof. '
        'The serialized proof occupied 3,272,776 bytes. Median verification took 68.414322 ms across five fresh processes. '
        'The receipt covers one payment under the scalar-public recovery assumption. Independent review of the R3 reference charges remains open.\n\n'
        f"As one hypothetical witness item, the published proof consumes {raw['one_item_wu']:,} WU including its length prefix. "
        f"At most {raw['proof_count_upper_bound']} such item fits under the block ceiling, leaving {raw['remaining_wu_at_upper_bound']:,} WU for everything else. "
        'This calculation assumes a future witness carrier that admits the item.\n\n'
        f"On the exact published proof, DEFLATE with a one-byte format tag occupied {direct['bytes']:,} bytes. "
        f"Grouping bytes by their position modulo eight before DEFLATE occupied {shuffled['bytes']:,} bytes including its tag. "
        'Both restored the published proof byte for byte. These are offline transport measurements on one receipt. '
        'The 68.414322 ms measurement applies to the original native proof verifier.\n' + END)
    original = ARCHIVE.read_bytes()
    text = original.decode('utf-8')
    newline = '\r\n' if '\r\n' in text else '\n'
    section = section.replace('\n', newline)
    begin, end = BEGIN.rstrip(), END.rstrip()
    if text.count(begin) != text.count(end) or text.count(begin) > 1:
        raise ValueError('ambiguous archive section markers')
    if begin in text:
        start = text.index(begin)
        stop = text.index(end, start) + len(end)
        candidate = text[:start] + section.rstrip('\r\n') + text[stop:]
    else:
        candidate = text + newline * 2 + section
    with tempfile.TemporaryDirectory(dir=ARCHIVE.parent) as scratch:
        pdf = Path(scratch) / 'draft.pdf'
        # Typst resolves includes from the source directory. Keep the candidate beside the archive.
        with tempfile.NamedTemporaryFile(dir=ARCHIVE.parent, suffix='.typ', delete=False) as f:
            temp = Path(f.name)
        try:
            data = candidate.encode('utf-8')
            temp.write_bytes(data)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp), str(pdf)], cwd=ROOT, check=True, timeout=75)
            with pdf.open('rb') as stream:
                if stream.read(5) != b'%PDF-':
                    raise AssertionError('missing draft PDF')
            if ARCHIVE.read_bytes() != original:
                raise RuntimeError('archive changed during compilation')
            if data != original:
                shutil.copymode(ARCHIVE, temp)
                os.replace(temp, ARCHIVE)
            return sha(data)
        finally:
            temp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--receipt', type=Path)
    args = parser.parse_args()
    check_public_release()
    source, proof = locate_proof(args.receipt)
    rows = {'published': block_bound(len(proof))}
    for n in range(32):
        sample = bytes(range(n))
        if untranspose(transpose(sample)) != sample:
            raise AssertionError('partial-lane round trip failed')
    for name, tag, payload in [('deflate', b'D', proof), ('shuffle_deflate', b'S', transpose(proof))]:
        frame = tag + zlib.compress(payload, level=9)
        restored = decode(frame)
        if restored != proof or sha(restored) != PROOF_HASH:
            raise AssertionError('proof round trip failed')
        require_rejection(frame[:-1])
        require_rejection(frame + b'\x00')
        require_rejection(frame + zlib.compress(b''))
        rows[name] = block_bound(len(frame))
        rows[name]['frame_sha256'] = sha(frame)
    require_rejection(b'D' + zlib.compress(bytes(SIZE + 1)))
    require_rejection(b'?' + zlib.compress(b''))
    if rows['published']['one_item_wu'] != 3_272_781 or rows['published']['proof_count_upper_bound'] != 1:
        raise AssertionError('published boundary differs')
    baselines = replay_baselines()
    archive_hash = archive(rows)
    print(json.dumps({'status': 'PASS', 'proof_sha256': PROOF_HASH, 'receipt': source.name,
        'transport': rows, 'replayed_sources': baselines, 'zlib_runtime': zlib.ZLIB_RUNTIME_VERSION,
        'z3_version': z3.get_version_string(), 'compile_checked_archive_sha256': archive_hash,
        'public_v07_sha256': PDF_HASH, 'scope': 'Exact-byte replay of T1074. Native verification timing is historical. No compressed consensus carrier or whole-block CPU claim.'}, sort_keys=True))


if __name__ == '__main__':
    main()
