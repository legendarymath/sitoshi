"""Verify the wire cost of retaining an enrolled key across payment replies."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
MAYO = 'MAYO-2'
QR = 'QRUOV-1q31L3-aes'
FALCON = 'Falcon-padded-512'
TAG = b'Sitoshi/relay-key-crossover/1'
MARKER = '// release-qruov-retained-key-payment-crossover-v1'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def compact(n):
    if 0 <= n < 253:
        return bytes([n])
    if 253 <= n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    raise ValueError('value outside the fixture field range')


def field(data):
    return compact(len(data)) + data


def payment(i):
    return hashlib.sha256(TAG + i.to_bytes(4, 'little')).digest()


def key_id(key):
    return hashlib.sha256(key).digest()


def fixture(algorithm, n):
    with oqs.Signature(algorithm) as signer:
        key = signer.generate_keypair()
        signatures = [signer.sign(payment(i)) for i in range(n)]
    widths = {len(field(sig)) for sig in signatures}
    require(len(widths) == 1, f'variable signature field width for {algorithm}')
    return key, signatures


def packet(key, signatures, first, count, disclose):
    require(1 <= count <= 64 and first + count <= len(signatures), 'packet range')
    prefix = first.to_bytes(4, 'little') + bytes([count, int(disclose)]) + key_id(key)
    fields = [field(key)] if disclose else []
    fields.extend(field(sig) for sig in signatures[first:first + count])
    return prefix + b''.join(fields)


def read_field(data, offset):
    require(offset < len(data), 'missing field')
    width = data[offset]
    offset += 1
    if width == 253:
        require(offset + 2 <= len(data), 'truncated length')
        width = int.from_bytes(data[offset:offset + 2], 'little')
        require(width >= 253, 'noncanonical length')
        offset += 2
    else:
        require(width < 253, 'unsupported length prefix')
    end = offset + width
    require(end <= len(data), 'truncated field')
    return data[offset:end], end


def receive(data, enrolled_id, cached_key, expected_first, verifier):
    require(len(data) >= 38, 'truncated header')
    first = int.from_bytes(data[:4], 'little')
    count, mode = data[4:6]
    require(first == expected_first and 1 <= count <= 64, 'unexpected payment range')
    require(mode in (0, 1) and data[6:38] == enrolled_id, 'unknown key or mode')
    offset = 38
    key = cached_key
    if mode == 1:
        key, offset = read_field(data, offset)
    require(key is not None and key_id(key) == enrolled_id, 'missing enrolled key')
    recovered = []
    for i in range(first, first + count):
        signature, offset = read_field(data, offset)
        require(verifier.verify(payment(i), signature, key), 'signature verification failed')
        recovered.append(signature)
    require(offset == len(data), 'trailing packet data')
    return key, recovered


def replay(algorithm, material, n, cold_starts):
    key, signatures = material
    cached_key = None
    frames = []
    with oqs.Signature(algorithm) as verifier:
        for first in range(0, n, 64):
            count = min(64, n - first)
            disclose = first in cold_starts
            if disclose:
                cached_key = None
            data = packet(key, signatures, first, count, disclose)
            cached_key, recovered = receive(data, key_id(key), cached_key, first, verifier)
            require(cached_key == key and recovered == signatures[first:first + count], 'field round trip')
            frames.append(len(data))
        if n > 64:
            warm = packet(key, signatures, 64, 1, False)
            try:
                receive(warm, key_id(key), None, 64, verifier)
            except ValueError as exc:
                require(str(exc) == 'missing enrolled key', 'unexpected cache-miss outcome')
            else:
                raise ValueError('warm packet accepted after eviction')
    return frames


def size(material, n, disclosures):
    key, signatures = material
    return disclosures * len(field(key)) + sum(len(field(s)) for s in signatures[:n])


def exclude(label, *conditions):
    solver = z3.Solver()
    solver.add(*conditions)
    result = solver.check()
    require(result == z3.unsat, f'{label}: {result}')


def prove(key_delta, sig_delta, mayo_falcon_key_delta, mayo_falcon_sig_delta):
    n, d = z3.Ints('payments disclosures')
    delta = d * key_delta + n * sig_delta
    exclude('cold start through 252 payments', n >= 1, n <= 252, d >= 1, d <= n, delta <= 0)
    exclude('one disclosure from 253 payments', n >= 253, d == 1, delta >= 0)
    exclude('two disclosures through 256 payments', n >= 1, n <= 256, d >= 2, delta <= 0)
    exclude('every reply cold with at most 64 payments', n >= 1, d >= 1, n <= 64 * d, delta <= 0)
    prior = d * mayo_falcon_key_delta + 16 * mayo_falcon_sig_delta
    exclude('T2684 retained-key boundary', d >= 0, d <= 16, (prior < 0) != (d <= 3))


def release_hashes():
    directory = ROOT / 'specs/releases'
    manifest = (directory / 'SHA256SUMS.txt').read_text(encoding='utf-8')
    pdfs = {p.name: p for p in directory.glob('Sitoshi-PQ-BTC-v*.pdf')}
    entries = {}
    for line in manifest.splitlines():
        names = re.findall(r'Sitoshi-PQ-BTC-v[0-9.]+\.pdf', line)
        hashes = re.findall(r'(?i)\b[0-9a-f]{64}\b', line)
        if names or hashes:
            require(len(names) == len(hashes) == 1 and names[0] not in entries, 'ambiguous manifest entry')
            entries[names[0]] = hashes[0].lower()
    require(pdfs.keys() == entries.keys() and 'Sitoshi-PQ-BTC-v1.3.pdf' in pdfs, 'release inventory')
    for name, path in pdfs.items():
        require(hashlib.sha256(path.read_bytes()).hexdigest() == entries[name], name)
    return len(pdfs)


def archive(section):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    block = (MARKER + '\n' + section.strip() + '\n').encode()
    if MARKER.encode() in original:
        require(original.count(MARKER.encode()) == 1 and block in original, 'archived section differs')
        updated = original
    else:
        updated = original.rstrip(b'\r\n') + b'\n\n' + block
    with tempfile.TemporaryDirectory() as out:
        with tempfile.NamedTemporaryFile(dir=draft.parent, prefix='.qruov-relay-', suffix='.typ', delete=False) as handle:
            temp = Path(handle.name)
        try:
            temp.write_bytes(updated)
            temp.chmod(draft.stat().st_mode & 0o777)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp), str(Path(out) / 'draft.pdf')], cwd=ROOT, check=True)
            require(draft.read_bytes() == original, 'draft changed during compilation')
            if updated != original:
                os.replace(temp, draft)
        finally:
            temp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    fixtures = {a: fixture(a, 16 if a == FALCON else 256) for a in (MAYO, QR, FALCON)}
    mayo, qr, falcon = (fixtures[a] for a in (MAYO, QR, FALCON))
    key_delta = len(field(qr[0])) - len(field(mayo[0]))
    sig_delta = len(field(qr[1][0])) - len(field(mayo[1][0]))
    shared64 = size(qr, 64, 1) - size(mayo, 64, 1)
    full64 = size(qr, 64, 64) - size(mayo, 64, 64)
    require((shared64, full64) == (15465, 1320384), 'T2686 wire differences')
    prior = [size(mayo, 16, d) - size(falcon, 16, d) for d in range(17)]
    require(prior == [-6864 + 2031 * d for d in range(17)], 'T2684 disclosure grid')
    replay(FALCON, falcon, 16, {0})
    prove(key_delta, sig_delta, len(field(mayo[0])) - len(field(falcon[0])), len(field(mayo[1][0])) - len(field(falcon[1][0])))
    cases = [(64, {0}, 15465), (252, {0}, 49), (253, {0}, -33), (256, {0}, -279), (256, {0, 128}, 20434), (256, {0, 64, 128, 192}, 61860)]
    rows = []
    for n, starts, expected in cases:
        wires = {a: replay(a, fixtures[a], n, starts) for a in (MAYO, QR)}
        diff = sum(wires[QR]) - sum(wires[MAYO])
        require(diff == expected == n * sig_delta + len(starts) * key_delta, 'serialized crossover')
        rows.append({'payments': n, 'disclose_at_zero_based_offsets': sorted(starts), 'reply_bytes': wires, 'QR_minus_MAYO_B': diff})
    count = release_hashes()
    section = f'''== Keeping a QR-UOV key across payment replies

For QRUOV-1q31L3-aes relative to MAYO-2, each fresh key field adds {key_delta:,} bytes and each signature field saves {-sig_delta} bytes. Both counts include CompactSize framing. The independent replay reproduced the Turn 2686 differences of {full64:,} bytes for 64 separate disclosures and {shared64:,} bytes for one disclosure. It also reproduced all 17 MAYO-2 versus padded Falcon size differences from the Turn 2684 disclosure grid.

Starting with an empty receiver cache, QR-UOV costs 49 extra bytes through payment 252 and saves 33 bytes through payment 253 when the same enrolled key remains available. Across four replies of 64 payments, one disclosure saves 279 bytes. A second disclosure costs 20,434 bytes relative to MAYO-2; starting each reply cold raises the excess to 61,860 bytes. Z3 checked the integer bounds, and independent packet decoding recovered each original public key and signature for stock verification.

The fixture uses one enrolled key per algorithm, synthetic payment digests and a 38-byte header per reply. Both peers must know whether the receiver retains the key. Cache negotiation, repair traffic, chain weight and device timing are outside the measurement. The council still requires a linked candidate and honest-control CPU measurement for the R6.5 review. This relay result leaves that veto open.'''
    if args.archive:
        archive(section.replace('MAYO-2; starting', 'MAYO-2. Starting'))
    print(json.dumps({'status': 'passed', 'key_field_delta_B': key_delta, 'signature_field_delta_B': sig_delta, 'T2686_shared_and_full_deltas_B': [shared64, full64], 'T2684_deltas_B': prior, 'solver_exclusions': 5, 'cases': rows, 'public_PDF_hashes_checked': count, 'archived': args.archive}))


if __name__ == '__main__':
    main()
