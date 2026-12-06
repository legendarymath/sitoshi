'''Release gate for the nine-level top-tree relay codec. Run from any directory.'''
import hashlib
import io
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
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
W5 = Path('implementation/formal/release_w5_p2mr_block_framing_z3.py')
ARCHIVE_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
N, HEIGHT, HASH_BYTES, SIG_BYTES = 64, 9, 16, 7856
PREFIX = SIG_BYTES - HEIGHT * HASH_BYTES
TAG = bytes([1])
ALGORITHM = 'SLH_DSA_PURE_SHA2_128S'


def sha(data):
    return hashlib.sha256(data).digest()


def top_leaf(pk, message, prefix):
    # FIPS 205 pure signing with the empty context. The 54 tree bits follow 21 FORS bytes.
    r = prefix[:16]
    seed = r + pk[:16] + sha(r + pk + bytes(2) + message)
    digest = sha(seed + bytes(4))  # first MGF1 block contains all 30 required bytes
    tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
    return tree >> 45


def parent(pk, height, index, left, right):
    # Compressed SHA2 TREE address, layer 6, tree 0, keypair field 0.
    address = bytes([6]) + bytes(8) + bytes([2]) + bytes(4)
    address += height.to_bytes(4, 'big') + index.to_bytes(4, 'big')
    return sha(pk[:16] + bytes(48) + address + left + right)[:16]


def expand_tree(pk, leaves, get_word):
    known = {}
    sent = 0
    for h in range(HEIGHT):
        requested = {(i >> h) ^ 1 for i in leaves}
        for j in range(1 << (HEIGHT - h)):
            left = known.get((h - 1, 2 * j))
            right = known.get((h - 1, 2 * j + 1))
            if left is not None and right is not None:
                known[h, j] = parent(pk, h, j, left, right)
            elif j in requested:
                known[h, j] = get_word(h, j)
                sent += 1
    return known, sent


def encode(pk, messages, sigs):
    if len(pk) != 32 or len(messages) != N or len(sigs) != N or any(len(s) != SIG_BYTES for s in sigs):
        raise ValueError('invalid batch shape')
    leaves = [top_leaf(pk, m, s) for m, s in zip(messages, sigs)]
    originals = {}
    for leaf, sig in zip(leaves, sigs):
        for h in range(HEIGHT):
            key = h, (leaf >> h) ^ 1
            start = PREFIX + h * HASH_BYTES
            word = sig[start:start + HASH_BYTES]
            if originals.setdefault(key, word) != word:
                raise ValueError('inconsistent node at shared address')
    packet = bytearray(TAG + b''.join(s[:PREFIX] for s in sigs))

    def send(h, j):
        word = originals[h, j]
        packet.extend(word)
        return word

    tree, count = expand_tree(pk, leaves, send)
    if any(tree[k] != v for k, v in originals.items()):
        raise ValueError('derived node differs from original signature')
    return bytes(packet), count


def decode(pk, messages, packet):
    if len(pk) != 32 or len(messages) != N or len(packet) > 497665:
        raise ValueError('invalid batch shape or length')
    source = io.BytesIO(packet)

    def take(size):
        data = source.read(size)
        if len(data) != size:
            raise ValueError('short packet')
        return data

    if take(1) != TAG:
        raise ValueError('unknown mode')
    prefixes = [take(PREFIX) for _ in messages]
    leaves = [top_leaf(pk, m, p) for m, p in zip(messages, prefixes)]
    tree, _ = expand_tree(pk, leaves, lambda h, j: take(HASH_BYTES))
    if source.read(1):
        raise ValueError('trailing data')
    return [p + b''.join(tree[h, (i >> h) ^ 1] for h in range(HEIGHT)) for i, p in zip(leaves, prefixes)]


def exclude(label, *constraints):
    solver = z3.Solver()
    solver.add(*constraints)
    result = solver.check()
    if result != z3.unsat:
        raise RuntimeError(f'{label}: {result}')
    return str(result)


def formal():
    # At the 64-node cut (height 3), a node is free if already derived.
    # The stronger induction reserves one unused slot whenever a subtree root is unavailable.
    a, b, need, pre = z3.Bools('a b need pre')
    ca, cb, na, nb = z3.Ints('ca cb na nb')
    unit = lambda flag: z3.If(flag, 1, 0)
    derived = z3.And(a, b)
    sent = z3.And(need, z3.Not(derived))
    available = z3.Or(need, derived)
    base = exclude('cut leaf', unit(z3.And(need, z3.Not(pre))) > unit(z3.Or(pre, need)))
    step = exclude('subtree', na >= 1, nb >= 1, ca >= 0, cb >= 0,
                   ca <= na - unit(z3.Not(a)), cb <= nb - unit(z3.Not(b)),
                   ca + cb + unit(sent) > na + nb - unit(z3.Not(available)))
    # Each level below the cut has at most one request per signature. Above and
    # including the cut, the induction gives at most 64 sends, even with a requested root.
    levels = z3.Ints('bottom0 bottom1 bottom2 upper')
    ceiling = 1 + N * PREFIX + HASH_BYTES * 256
    size = exclude('packet', *(z3.And(x >= 0, x <= N) for x in levels),
                   1 + N * PREFIX + HASH_BYTES * sum(levels) > ceiling)
    assert ceiling == 497665 and 1 + N * SIG_BYTES - ceiling == 5120
    return {'cut_base': base, 'cut_induction': step, 'past_ceiling': size, 'max_packet_B': ceiling}


def placement_controls():
    pk = sha(b'Sitoshi top tree placement fixture')
    tree = {(0, i): sha(b'leaf' + i.to_bytes(2, 'big'))[:16] for i in range(512)}
    for h in range(1, HEIGHT):
        for j in range(1 << (HEIGHT - h)):
            tree[h, j] = parent(pk, h, j, tree[h - 1, 2 * j], tree[h - 1, 2 * j + 1])
    rows = {}
    for name, leaves in [('spread', range(0, 512, 8)), ('contiguous', range(64)), ('one_leaf', [0] * 64)]:
        words = []

        def send(h, j):
            words.append(tree[h, j])
            return words[-1]

        _, count = expand_tree(pk, leaves, send)
        wire = io.BytesIO(b''.join(words))
        rebuilt, reads = expand_tree(pk, leaves, lambda h, j: wire.read(16))
        assert count == reads == len(words) and wire.read() == b''
        assert all(rebuilt[h, (i >> h) ^ 1] == tree[h, (i >> h) ^ 1] for i in leaves for h in range(HEIGHT))
        rows[name] = count
    assert rows == {'spread': 256, 'contiguous': 67, 'one_leaf': 9}
    return rows


def interop():
    messages = [sha(b'Sitoshi SLH top-tree release payment' + bytes([i])) for i in range(N)]
    with oqs.Signature(ALGORITHM) as signer:
        pk = signer.generate_keypair()
        sigs = [signer.sign(m) for m in messages]
    packet, count = encode(pk, messages, sigs)
    restored = decode(pk, messages, packet)
    assert restored == sigs and count <= 256 and len(packet) == 1 + N * PREFIX + HASH_BYTES * count
    with oqs.Signature(ALGORITHM) as verifier:
        assert all(verifier.verify(m, s, pk) for m, s in zip(messages, restored))
        assert all(not verifier.verify(messages[(i + 1) % N], s, pk) for i, s in enumerate(restored))
    for invalid in (packet[:-1], packet + bytes(1), bytes(1) + packet[1:]):
        try:
            decode(pk, messages, invalid)
        except ValueError:
            continue
        raise AssertionError('malformed packet accepted')
    return {'verified': N, 'wrong_payments_rejected': N, 'hashes_sent': count, 'packet_B': len(packet),
            'saved_vs_one_byte_raw_mode_B': 1 + N * SIG_BYTES - len(packet), 'packet_sha256': sha(packet).hex()}


def replay_w5():
    # Prior release checks may annotate a draft. Run them against private copies.
    with tempfile.TemporaryDirectory(prefix='sitoshi-w5-replay-') as folder:
        root = Path(folder)
        for name in ('implementation', 'specs', 'benchmarks', 'site/data'):
            if (ROOT / name).is_dir():
                shutil.copytree(ROOT / name, root / name)
        run = subprocess.run([sys.executable, str(root / W5)], cwd=root, capture_output=True, text=True)
        if run.returncode:
            raise RuntimeError((run.stdout + run.stderr)[-4000:])
        for line in reversed(run.stdout.splitlines()):
            try:
                report = json.loads(line)
            except ValueError:
                continue
            if isinstance(report, dict) and report.get('status') == 'PASS' and 'limits' in report:
                rows = {k: report['limits'][k]['payments'] for k in ('FA', 'ML', 'SLH')}
                assert rows == {'FA': 1951, 'ML': 911, 'SLH': 139}
                assert all(report['limits'][k]['any_larger'] == 'unsat' and report['limits'][k]['at_limit'] == 'sat' for k in rows)
                return rows
        raise RuntimeError('missing W5 capacity receipt')


SECTION = '''
== Same-key SLH-DSA relay across the top tree
// release-slh128s-top-tree-ceiling-v1
For 64 SLH-DSA-SHA2-128s payments under one public key, the raw packet occupies 502,785 bytes including its mode byte. Both endpoints already have the ordered messages and the public key. The relay carries each signature through its final WOTS+ opening. For the nine remaining authentication nodes per signature, it sends a node once at its top-tree address whenever the receiver needs it and cannot derive it from two available children. Addresses follow from the signed messages and signature randomizers. Within each height the codec processes addresses in ascending order.

The three lowest levels require at most 192 transmitted hashes. The remaining levels require at most 64. At the cut there are 64 subtree roots. A missing child root leaves one transmission slot available for its parent, and two available children let the receiver compute the parent for free. With 16 bytes per hash, the complete packet occupies at most 497,665 bytes. A synthetic placement with one leaf in each consecutive group of eight reaches the ceiling. The gate also reconstructed 64 fresh signatures byte for byte, verified each payment with liboqs and rejected each signature on the next payment. The 5,120-byte minimum saving applies to this relay format. Bitcoin still receives the canonical 7,856-byte signatures for consensus accounting.

SIT-BIP-0414 remains under review. Turn 2230 measured a work-per-WU ratio of 1.657 relative to ML-DSA-44 for the 3,200-WU profile on its SHA-NI-disabled host path. Turn 2226's counter-free radix-4 R3 profile has a separate 4,864-WU estimate. Its stateless restore sibling and cross-platform pricing gate remain release conditions. The W5 replay reproduced capacities of 1,951 Falcon, 911 ML-DSA and 139 SLH-DSA payments with its original block framing.
'''


def archive_note():
    original = DRAFT.read_bytes()
    payload = SECTION.encode('utf-8')
    if b'// release-slh128s-top-tree-ceiling-v1' in original:
        if payload.strip() not in original.replace(b'\r\n', b'\n'):
            raise RuntimeError('existing archival note differs')
        return 'already present'
    candidate = None
    try:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='release-top-tree-', suffix='.typ', delete=False) as out:
            candidate = Path(out.name)
            out.write(original + b'\n' + payload)
        with tempfile.TemporaryDirectory() as folder:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(folder) / 'draft.pdf')], check=True)
        if DRAFT.read_bytes() != original:
            raise RuntimeError('archival draft changed during compile')
        shutil.copymode(DRAFT, candidate)
        os.replace(candidate, DRAFT)
        return 'updated'
    finally:
        if candidate is not None:
            candidate.unlink(missing_ok=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('verification requires assertions')
    digest = sha((ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf').read_bytes()).hex()
    assert digest == ARCHIVE_HASH
    report = {'v1.3_sha256': digest, 'z3_version': z3.get_version_string(), 'formal': formal(),
              'placement_hash_counts': placement_controls(), 'fresh_liboqs': interop(), 'W5_replay': replay_w5()}
    report['draft'] = archive_note()
    print(json.dumps(dict(report, status='PASS'), sort_keys=True))
