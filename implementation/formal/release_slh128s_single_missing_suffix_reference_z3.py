'''Single-missing SLH-DSA relay experiment. Run without --archive for a read-only replay.

Use --fixtures PATH to save or reuse the exact public corpus across machines.
The experiment measures signature-field bytes in a length-delimited response.
'''
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
PUBLIC_SHA = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': ('2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c', 'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': ('058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb', '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33'),
}
SCHEME = 'SLH_DSA_PURE_SHA2_128S'
SIZE, NODE, TOP, REF = 7856, 16, 704, 32
MAX_NODES = TOP // NODE
CACHE_SIZES = (1, 8, 32, 63)
MARK = '// release_slh128s_single_missing_suffix_reference_z3 v1'


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(data):
    return hashlib.sha256(data).digest()


def frame(body):
    require(253 <= len(body) <= 65535, 'field outside protocol length range')
    return b'\xfd' + len(body).to_bytes(2, 'little') + body


def encode(sig, cache):
    require(len(sig) == SIZE, 'bad stock signature length')
    raw = frame(sig)
    best = raw
    for key, prior in cache.items():
        count = 0
        for end in range(SIZE, SIZE - TOP, -NODE):
            if sig[end-NODE:end] != prior[end-NODE:end]:
                break
            count += 1
        cut = NODE * count
        if cut > REF and 3 + REF + SIZE - cut < len(best):
            best = frame(key + sig[:SIZE-cut])
    return best


def decode(packet, cache):
    require(len(packet) >= 3 and packet[0] == 253, 'bad CompactSize prefix')
    length = int.from_bytes(packet[1:3], 'little')
    require(length >= 253 and length == len(packet) - 3, 'bad CompactSize length')
    body = packet[3:]
    if length == SIZE:
        return body
    cut = SIZE + REF - length
    require(REF < cut <= TOP and cut % NODE == 0, 'bad suffix length')
    key = body[:REF]
    prior = cache.get(key)
    require(prior is not None and len(prior) == SIZE and digest(prior) == key, 'unavailable cache reference')
    return body[REF:] + prior[-cut:]


def prove():
    k, j, i = z3.Ints('k j i')
    original = z3.Function('original', z3.IntSort(), z3.IntSort())
    cached = z3.Function('cached', z3.IntSort(), z3.IntSort())
    cut_at = SIZE - NODE*k
    length = REF + cut_at
    chosen = z3.If(i < cut_at, original(i), cached(i))
    active = [k >= 3, k <= MAX_NODES]
    claims = {
        'unique_suffix_from_length': active + [j >= 3, j <= MAX_NODES, length == REF + SIZE - NODE*j, k != j],
        'strict_wire_saving_and_same_prefix_width': active + [z3.Or(length >= SIZE, length < 253, length > 65535)],
        'byte_reconstruction_given_equal_suffix': active + [i >= 0, i < SIZE, z3.Implies(i >= cut_at, original(i) == cached(i)), chosen != original(i)],
    }
    results = {}
    for name, constraints in claims.items():
        solver = z3.Solver()
        solver.add(*constraints)
        result = solver.check()
        require(result == z3.unsat, name)
        results[name] = str(result)
    require(SIZE + REF - 2 * NODE == SIZE, 'raw and two-node boundary')
    return results


def expect_reject(packet, cache):
    try:
        decode(packet, cache)
    except ValueError:
        return
    raise ValueError('invalid frame accepted')


def boundary_controls():
    target = bytes(SIZE)
    for k in range(MAX_NODES + 1):
        prior = b'\xff' * (SIZE - k*NODE) + bytes(k*NODE)
        key = digest(prior)
        cache = {key: prior}
        packet = encode(target, cache)
        require(len(packet) == 3 + SIZE - max(0, k*NODE - REF), 'boundary price')
        require(decode(packet, cache) == target, 'boundary reconstruction')
        expect_reject(packet[:-1], cache)
        if k >= 3:
            expect_reject(packet, {})
            expect_reject(packet, {key: target})
    expect_reject(frame(bytes(SIZE - 1)), {})


def message(group, i):
    return f'Sitoshi/SLH/single-missing/v1/{group}/{i}'.encode('ascii')


def generate():
    groups = {}
    for group in ('shared', 'independent'):
        rows = []
        with oqs.Signature(SCHEME) as signer:
            pk = signer.generate_keypair()
            for i in range(64):
                if group == 'independent' and i:
                    pk = signer.generate_keypair()
                rows.append([pk.hex(), signer.sign(message(group, i)).hex()])
        groups[group] = rows
    return groups


def load_corpus(path):
    if path is not None and path.exists():
        return json.loads(path.read_text(encoding='utf-8'))
    groups = generate()
    if path is not None:
        with path.open('x', encoding='utf-8') as out:
            json.dump(groups, out, separators=(',', ':'))
    return groups


def independent_minimum(sig, prior):
    # Directly enumerate every legal suffix length, independent of the encoder's scan.
    for count in range(MAX_NODES, 2, -1):
        cut = count * NODE
        if any(old[-cut:] == sig[-cut:] for old in prior):
            return 3 + REF + SIZE - cut
    return 3 + SIZE


def panel(groups):
    require(set(groups) == {'shared', 'independent'}, 'fixture groups')
    results = {}
    with oqs.Signature(SCHEME) as verifier:
        for group, rows in sorted(groups.items()):
            require(len(rows) == 64, 'fixture count')
            keys, sigs = zip(*[(bytes.fromhex(key), bytes.fromhex(sig)) for key, sig in rows])
            require(len(set(keys)) == (1 if group == 'shared' else 64), 'fixture key distribution')
            require(len(set(sigs)) == 64, 'duplicate payment signature')
            refs = [digest(sig) for sig in sigs]
            for i, (pk, sig) in enumerate(zip(keys, sigs)):
                require(len(pk) == 32 and len(sig) == SIZE, 'stock dimensions')
                require(verifier.verify(message(group, i), sig, pk), 'invalid stock fixture')
            require(not verifier.verify(message(group, 1), sigs[0], keys[0]), 'message-binding control')
            results[group] = {}
            for n in CACHE_SIZES:
                savings = []
                for i, target in enumerate(sigs):
                    held = [(i + offset) % 64 for offset in range(1, n + 1)]
                    cache = {refs[j]: sigs[j] for j in held}
                    packet = encode(target, cache)
                    require(len(packet) == independent_minimum(target, cache.values()), 'encoder missed shortest legal frame')
                    rebuilt = decode(packet, cache)
                    require(rebuilt == target and verifier.verify(message(group, i), rebuilt, keys[i]), 'stock replay failed')
                    savings.append(len(frame(target)) - len(packet))
                results[group][n] = {'min': min(savings), 'median': statistics.median(savings), 'max': max(savings), 'smaller': sum(x > 0 for x in savings), 'saved_bytes_by_missing_index': savings}
    return results


def pinned_replays():
    results = {}
    for name, (source, output) in REPLAYS.items():
        path = FORMAL / name
        require(digest(path.read_bytes()).hex() == source, name + ' source changed')
        run = subprocess.run([sys.executable, str(path)], cwd=ROOT, check=True, stdout=subprocess.PIPE, timeout=60)
        found = digest(run.stdout).hex()
        require(found == output, name + ' output changed')
        results[name] = {'source_sha256': source, 'stdout_sha256': found}
    return results


def archive(results, corpus_id):
    require(digest(PDF.read_bytes()).hex() == PUBLIC_SHA, 'published v0.9 checksum mismatch')
    base = DRAFT.read_bytes()
    require(base.count(MARK.encode()) <= 1, 'duplicate archival marker')
    lines = [MARK, '== Recovering one missing SLH-DSA signature from a cached payment', '', 'The receiver already holds verified payments. A shorter response names one cached signature by its 32-byte SHA-256 digest and sends the literal prefix of the missing signature. The field length determines how much of the cached suffix to restore. Both encodings pay the three-byte CompactSize prefix. The stock field occupies 7,859 bytes including framing.', '']
    for group in ('shared', 'independent'):
        row = results[group][63]
        lines.append(f'With 63 cached signatures in the {group}-key panel, {row["smaller"]} of 64 missing fields became smaller. Net savings ranged from {row["min"]} to {row["max"]} bytes, with a median of {row["median"]} bytes.')
        lines.append('')
    lines.extend(['The gate reconstructed every held-out signature exactly and verified it against its original message and public key. The experiment covers signature-field transport with a known cache. Block negotiation, cache misses requiring another request, transaction reconstruction and end-to-end latency remain open. Consensus still carries the 7,856-byte signature.', '', 'Public fixture digest for this run (SHA-256): `'+corpus_id+'`.', '', 'At Turn 1875 the W3.1 panel measured a host margin of 11.268 and an SLH-only median PQ-share ratio of 0.9994 on one pinned server core. Turn 1876 separately found that its 16-signature replay needed 108,540 WU against the later reference timing. It counted 125,744 WU in framed signature fields. Relay savings do not change either allocation. The council recorded 3/5 approvals and an open Red-Team veto at Turn 1876.', ''])
    seen = MARK.encode() in base
    candidate = base if seen else base + ('\n\n' + '\n'.join(lines)).encode('utf-8')
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        # Keep the staging source beside the draft so its relative asset paths resolve.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as src:
            staged = Path(src.name)
            src.write(candidate)
        try:
            out = Path(tmp) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(out)], cwd=ROOT, check=True, timeout=90)
            require(out.read_bytes().startswith(b'%PDF-'), 'draft PDF output missing')
            require(DRAFT.read_bytes() == base, 'archival draft changed during build')
            if not seen:
                shutil.copymode(DRAFT, staged)
                os.replace(staged, DRAFT)
        finally:
            staged.unlink(missing_ok=True)
    return 'existing entry compiled' if seen else 'added after successful draft build'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    parser.add_argument('--fixtures', type=Path)
    args = parser.parse_args()
    proofs = prove()
    boundary_controls()
    groups = load_corpus(args.fixtures)
    corpus_id = digest(json.dumps(groups, sort_keys=True, separators=(',', ':')).encode()).hex()
    results = panel(groups)
    replays = pinned_replays()
    require(digest(PDF.read_bytes()).hex() == PUBLIC_SHA, 'public checksum mismatch')
    entry = archive(results, corpus_id) if args.archive else 'read-only replay'
    print(json.dumps({'status': 'PASS', 'vote': 'WORKING', 'scheme': SCHEME, 'public_corpus_sha256': corpus_id, 'framed_raw_bytes': 3 + SIZE, 'stock_roundtrips': 512, 'results': results, 'proofs': proofs, 'z3_version': z3.get_version_string(), 'pinned_replays': replays, 'public_v09_sha256': PUBLIC_SHA, 'draft': entry}, sort_keys=True))


if __name__ == '__main__':
    main()
