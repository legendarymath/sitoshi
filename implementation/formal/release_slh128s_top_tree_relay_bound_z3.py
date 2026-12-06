"""Measure top-tree reuse in stock pure SLH-DSA-SHA2-128s signatures.

The relay already knows the ordered public keys and 32-byte message digests.
A frame covers at most 64 signatures. Both modes use one framing byte. State
lasts for one frame. All reconstructed signatures receive stock verification.
Run with --archive to append the first verified observation to the Typst draft.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
PDF_HASH = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': (
        '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
        'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': (
        '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
        '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33'),
}
N = 16
HEIGHT = 9
LEAVES = 1 << HEIGHT
WOTS = 35 * N
SIG = 7856
PREFIX = SIG - WOTS - HEIGHT * N
MARK = '// release-slh128s-top-tree-relay-bound-v1'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_archive_sources():
    current = digest(PDF.read_bytes())
    sums = [line.split() for line in (PDF.parent / 'SHA256SUMS.txt').read_text().splitlines()]
    require(current == PDF_HASH and any(len(row) == 2 and row[0] == current and Path(row[1].lstrip('*')).name == PDF.name for row in sums), 'public PDF or release manifest drift')
    results = {}
    for name, (source, output) in REPLAYS.items():
        path = FORMAL / name
        require(digest(path.read_bytes()) == source, 'archived source changed: ' + name)
        replay = subprocess.run([sys.executable, '-B', str(path)], cwd=ROOT, stdout=subprocess.PIPE, check=True, timeout=90)
        actual = digest(replay.stdout)
        require(actual == output, 'archived stdout changed: ' + name)
        results[name] = {'source_sha256': source, 'stdout_sha256': actual}
    return results


def algorithm():
    names = ('SLHDSAPURESHA2128S', 'SLHDSASHA2128S')
    for name in oqs.get_enabled_sig_mechanisms():
        if ''.join(ch for ch in name.upper() if ch.isalnum()) in names:
            return name
    raise RuntimeError('pure standardized SLH-DSA-SHA2-128s mechanism unavailable')


def top_leaf(pk, message, randomness):
    # Pure FIPS 205 uses a zero domain byte and an empty context. For 128s,
    # H_msg needs 30 bytes, so MGF1-SHA256 uses only counter zero.
    inner = hashlib.sha256(randomness + pk + b'\x00\x00' + message).digest()
    mask = hashlib.sha256(randomness + pk[:N] + inner + bytes(4)).digest()
    tree = int.from_bytes(mask[21:28], 'big') & ((1 << 54) - 1)
    return tree >> 45


def coordinates(pk, leaf):
    yield (pk, -1, leaf), WOTS
    for height in range(HEIGHT):
        yield (pk, height, (leaf >> height) ^ 1), N


def check_size_bound(count, expected):
    # At height h each signature requests one node in a domain of 512 >> h.
    # XOR with one permutes that domain. The WOTS value is indexed by leaf.
    x = z3.BitVec('leaf', HEIGHT)
    for h in range(HEIGHT):
        coord = z3.LShR(x, h) ^ 1
        s = z3.Solver()
        s.add(z3.BV2Int(coord) >= LEAVES >> h)
        require(s.check() == z3.unsat, 'sibling-coordinate domain')
    u = [z3.Int('nodes_%d' % h) for h in range(HEIGHT)]
    w = z3.Int('wots_leaves')
    s = z3.Solver()
    s.add(w >= 1, w <= count, w <= LEAVES)
    for h, nodes in enumerate(u):
        s.add(nodes >= 1, nodes <= count, nodes <= LEAVES >> h)
    saved = WOTS * (count - w) + N * (count * HEIGHT - z3.Sum(u))
    s.add(saved < expected)
    require(s.check() == z3.unsat, 'saving below predicted floor')
    # Exhibit an index assignment attaining the bound, independently counting
    # the actual coordinates. This is a combinatorial witness only.
    leaves = range(0, LEAVES, LEAVES // count)
    items = dict(item for leaf in leaves for item in coordinates(b'', leaf))
    observed = count * (SIG - PREFIX) - sum(items.values())
    require(observed == expected, 'index witness did not attain exact floor')
    return {'signatures': count, 'minimum_saved_bytes': expected, 'below_bound': 'unsat', 'attained_in_index_model': True}


def encode(rows):
    require(1 <= len(rows) <= 64, 'frame count')
    raw = b'\x00' + b''.join(sig for pk, msg, sig in rows)
    compact = bytearray(b'\x01')
    cache = {}
    for pk, message, sig in rows:
        require(len(pk) == 32 and len(message) == 32 and len(sig) == SIG, 'invalid sender field size')
        compact.extend(sig[:PREFIX])
        offset = PREFIX
        for key, size in coordinates(pk, top_leaf(pk, message, sig[:N])):
            piece = sig[offset:offset + size]
            offset += size
            if key in cache:
                if piece != cache[key]:
                    return raw
            else:
                compact.extend(piece)
                cache[key] = piece
        require(offset == SIG, 'sender signature partition')
    return bytes(compact) if len(compact) < len(raw) else raw


def decode(context, frame):
    require(1 <= len(context) <= 64 and 1 <= len(frame) <= 1 + len(context) * SIG, 'frame bounds')
    require(all(len(pk) == 32 and len(msg) == 32 for pk, msg in context), 'receiver context')
    if frame[0] == 0:
        require(len(frame) == 1 + len(context) * SIG, 'raw length')
        return [frame[i:i + SIG] for i in range(1, len(frame), SIG)]
    require(frame[0] == 1, 'unknown frame mode')
    cache = {}
    out = []
    cursor = 1
    for pk, msg in context:
        body = bytearray(frame[cursor:cursor + PREFIX])
        require(len(body) == PREFIX, 'short signature prefix')
        cursor += PREFIX
        leaf = top_leaf(pk, msg, bytes(body[:N]))
        for key, size in coordinates(pk, leaf):
            if key not in cache:
                val = frame[cursor:cursor + size]
                require(len(val) == size, 'short top-tree value')
                cache[key] = val
                cursor += size
            body.extend(cache[key])
        require(len(body) == SIG, 'restored length')
        out.append(bytes(body))
    require(cursor == len(frame), 'trailing data')
    return out


def fixtures(scheme):
    def message(group, i):
        return hashlib.sha256(b'Sitoshi/SLH128s/top-tree/v1/' + group + i.to_bytes(4, 'big')).digest()
    shared, independent = [], []
    with oqs.Signature(scheme) as signer:
        pk = signer.generate_keypair()
        for i in range(64):
            msg = message(b'shared', i)
            shared.append((pk, msg, signer.sign(msg)))
    for i in range(64):
        msg = message(b'independent', i)
        with oqs.Signature(scheme) as signer:
            pk = signer.generate_keypair()
            independent.append((pk, msg, signer.sign(msg)))
    require(len({pk for pk, _, _ in independent} | {shared[0][0]}) == 65, 'key control')
    require(len({msg for _, msg, _ in shared + independent}) == 128, 'message control')
    return shared, independent


def measure(rows, verifier, minimum, distinct):
    context = [(pk, msg) for pk, msg, _ in rows]
    frame = encode(rows)
    restored = decode(context, frame)
    saved = 1 + SIG * len(rows) - len(frame)
    require(saved >= minimum, 'stock signatures missed same-key bound or H_msg domain differs')
    if distinct:
        require(frame[0] == 0 and saved == 0, 'independent-key frame should select raw')
    else:
        require(frame[0] == 1, 'expected compact frame')
    for (pk, msg, original), sig in zip(rows, restored, strict=True):
        require(sig == original and verifier.verify(msg, sig, pk), 'stock verification or byte equality failed')
    for malformed in (frame[:-1], frame + b'\x00'):
        try:
            decode(context, malformed)
        except ValueError:
            continue
        raise AssertionError('frame boundary check')
    # Hash keys, messages, and original signatures in their fixed-width order.
    panel_id = digest(b''.join(pk + msg + sig for pk, msg, sig in rows))
    return {'payments': len(rows), 'stock_verified': len(restored), 'mode': frame[0], 'raw_framed_bytes': 1 + len(rows) * SIG, 'frame_bytes': len(frame), 'saved_bytes': saved, 'fixture_sha256': panel_id}


def archive(rows):
    original = DRAFT.read_bytes()
    if MARK.encode() in original.splitlines():
        return 'first verified panel already recorded'
    a, b, c = (rows[k] for k in ('shared16', 'shared64', 'distinct64'))
    section = ('\n\n' + MARK + '\n== Relaying the top tree of stock SLH-DSA signatures\n\n'
        'A relay that already has the ordered public keys and message digests can reuse the top WOTS+ signature at a repeated leaf and the authentication node at a repeated sibling coordinate. It discards its cache after each frame. Both frame modes use one header byte. The receiver reconstructs and verifies each 7,856-byte signature.\n\n'
        f'For 16 messages signed by one key, the measured frame used {a["frame_bytes"]:,} bytes and saved {a["saved_bytes"]:,}. For 64 messages signed by one key it used {b["frame_bytes"]:,} bytes and saved {b["saved_bytes"]:,}. The independent-key control used {c["frame_bytes"]:,} bytes for 64 signatures. The counts cover the signature frame. Public keys and payment messages were supplied to both decoders.\n\n'
        'At each of the nine heights, every signature requests one sibling. With 64 signatures, at most 318 distinct sibling values can occur under one key, across 576 requests. Reusing the repeated 16-byte values saves at least 4,128 bytes when each coordinate has its stock signer value. Repeated top WOTS+ signatures can save additional bytes. The relay sends raw signatures if values disagree. This experiment measures relay size on distinct 32-byte messages. Consensus weight and full verification work still include every stock signature.\n\n'
        f'RunPod shared-key panel fingerprint: `{b["fixture_sha256"]}`.\n')
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        # Keep the temporary source beside the draft for relative includes.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as staging:
            source = Path(staging.name)
        try:
            source.write_bytes(original + section.encode())
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(Path(tmp) / 'check.pdf')], cwd=ROOT, check=True, timeout=120)
            require(DRAFT.read_bytes() == original, 'draft changed during compilation; retry against current text')
            shutil.copymode(DRAFT, source)
            os.replace(source, DRAFT)
        finally:
            source.unlink(missing_ok=True)
    return 'first verified panel recorded in draft'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    replays = check_archive_sources()
    bounds = [check_size_bound(16, 544), check_size_bound(64, 4128)]
    scheme = algorithm()
    shared, independent = fixtures(scheme)
    with oqs.Signature(scheme) as verifier:
        rows = {'shared16': measure(shared[:16], verifier, 544, False), 'shared64': measure(shared, verifier, 4128, False), 'distinct64': measure(independent, verifier, 0, True)}
    result = {'status': 'PASS', 'scheme': scheme, 'z3_version': z3.get_version_string(), 'proofs': bounds, 'panels': rows, 'replays': replays, 'public_v09_sha256': PDF_HASH, 'archive': archive(rows) if args.archive else 'verification only', 'scope': 'Relay bytes with ordered keys and digests supplied. Fresh key material gives variable observed savings. No block weight, throughput, device timing or ownership aggregation claim.'}
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
