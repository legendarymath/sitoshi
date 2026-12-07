"""Verify a relay encoding for the final nine SLH-DSA-SHA2-128s authentication nodes.

Run from the repository root. Each batch has one known public key. Its ordered
messages and all signature bytes preceding the final path are already available.
Only the path payload is measured. The decoder never needs the sender's tree.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
PRIOR = ROOT / 'implementation/formal/release_slh128s_wots_lane_schedule_z3.py'
MECHANISM = 'SLH_DSA_PURE_SHA2_128S'
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
HEIGHT, WIDTH, PATH_BYTES = 9, 16, 144
BEGIN = '// BEGIN release_slh128s_shared_authentication_paths_z3'
END = '// END release_slh128s_shared_authentication_paths_z3'


def need(condition, message):
    if not condition:
        raise ValueError(message)


def archive_hashes():
    manifest = (RELEASES / 'SHA256SUMS.txt').read_text()
    verified = {}
    versions = ['0.' + str(i) for i in range(1, 10)] + ['1.' + str(i) for i in range(4)]
    for version in versions:
        path = RELEASES / ('Sitoshi-PQ-BTC-v' + version + '.pdf')
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        matches = [line for line in manifest.splitlines() if path.name in line]
        need(len(matches) == 1 and re.search(r'\b' + digest + r'\b', matches[0], re.I), 'manifest mismatch ' + path.name)
        verified[version] = digest
    need(verified['1.3'] == PUBLIC_HASH, 'public v1.3 identity')
    return verified


def previous_receipt():
    run = subprocess.run([sys.executable, str(PRIOR)], cwd=ROOT, capture_output=True, text=True, timeout=300)
    if run.returncode:
        raise RuntimeError('Turn 2411 replay failed\n' + (run.stdout + run.stderr)[-5000:])
    for start in re.finditer(r'(?m)^\s*\{', run.stdout):
        try:
            data, _ = json.JSONDecoder().raw_decode(run.stdout[start.end()-1:])
        except ValueError:
            continue
        if data.get('status') == 'PASS' and 'zero_digest_layer' in data:
            row = data['zero_digest_layer']
            need((row['hashes'], row['rounds'], row['fixed_group_rounds']) == (510, 64, 75), 'WOTS endpoints')
            need(data['proofs']['schedule_exceeds_64'] == 'unsat', 'WOTS bound')
            need('49/49 checks' in data['x1p'] and 'ovip_first_ceiling=399000' in data['x1p'], 'SIT-BIP-0002 X1P replay')
            return {'zero_digest_layer': row, 'x1p': data['x1p']}
    raise ValueError('missing Turn 2411 receipt')


def top_index(pk, msg, prefix):
    need(len(pk) == 32 and len(prefix) == 7856 - PATH_BYTES, 'SLH-DSA profile')
    randomizer = prefix[:WIDTH]
    seed = pk[:WIDTH]
    # Pure SLH-DSA with the empty context. The FORS part occupies 21 bytes.
    digest = hashlib.sha256(randomizer + pk + b'\x00\x00' + msg).digest()
    block = hashlib.sha256(randomizer + seed + digest + bytes(4)).digest()
    tree = int.from_bytes(block[21:28], 'big') & ((1 << 54) - 1)
    return tree >> 45


def parent_hash(seed, height, index, left, right):
    # Compressed SHA2 TREE address at hypertree layer 6, tree address zero.
    addr = b'\x06' + bytes(8) + b'\x02' + bytes(4)
    addr += height.to_bytes(4, 'big') + index.to_bytes(4, 'big')
    return hashlib.sha256(seed + bytes(48) + addr + left + right).digest()[:WIDTH]


def walk(seed, indices, obtain):
    active = set(indices)
    need(active and all(0 <= i < 512 for i in active), 'top leaf indices')
    known = {}
    demanded = {}
    for level in range(HEIGHT):
        for i in sorted(i ^ 1 for i in active):
            if i not in known:
                known[i] = obtain(level, i)
            demanded[level, i] = known[i]
        active = {i >> 1 for i in active}
        parents = {}
        for p in active:
            left, right = 2*p, 2*p + 1
            if left in known and right in known:
                parents[p] = parent_hash(seed, level + 1, p, known[left], known[right])
        known = parents
    return demanded, known.get(0)


def encode(pk, messages, signatures):
    need(len(messages) == len(signatures) > 0, 'batch lengths')
    source = {}
    indices = []
    for m, sig in zip(messages, signatures):
        idx = top_index(pk, m, sig[:-PATH_BYTES])
        indices.append(idx)
        path = sig[-PATH_BYTES:]
        for h in range(HEIGHT):
            pos = h, (idx >> h) ^ 1
            value = path[h*WIDTH:(h+1)*WIDTH]
            need(source.setdefault(pos, value) == value, 'inconsistent authentication nodes')
    payload = bytearray()
    def send(level, i):
        value = source[level, i]
        payload.extend(value)
        return value
    recovered, root = walk(pk[:WIDTH], indices, send)
    need(recovered == source, 'derived nodes disagree with original signatures')
    need(root == (pk[WIDTH:] if len(set(indices)) >= 2 else None), 'top root')
    return bytes(payload), indices


def decode(pk, messages, prefixes, payload):
    need(len(messages) == len(prefixes) > 0, 'batch lengths')
    indices = [top_index(pk, m, p) for m, p in zip(messages, prefixes)]
    offset = 0
    def receive(level, i):
        nonlocal offset
        piece = payload[offset:offset+WIDTH]
        need(len(piece) == WIDTH, 'short authentication stream')
        offset += WIDTH
        return piece
    nodes, root = walk(pk[:WIDTH], indices, receive)
    need(offset == len(payload), 'trailing authentication bytes')
    if len(set(indices)) >= 2:
        need(root == pk[WIDTH:], 'reconstructed top root')

    # A transmitted subtree root can be used above lower siblings that walk
    # could not hash together. Verify each complete path from its signed leaf.
    recovered = []
    with oqs.Signature(MECHANISM) as verifier:
        for position, (msg, prefix, idx) in enumerate(zip(messages, prefixes, indices)):
            path = b''.join(nodes[h, (idx >> h) ^ 1] for h in range(HEIGHT))
            signature = prefix + path
            need(verifier.verify(msg, signature, pk), f'invalid reconstructed signature at batch index {position}')
            recovered.append(signature)
    return recovered


def frontier_size(indices):
    active = set(indices)
    count = 0
    for _ in range(HEIGHT):
        count += sum((i ^ 1) not in active for i in active)
        active = {i >> 1 for i in active}
    return count


def exact_words(indices):
    k = len(set(indices))
    return frontier_size(indices) + (k if k >= 2 else 0)


def prove():
    # A subtree carries (occupied leaves, exterior sibling count, root known).
    # Its own root is excluded from its transmission count. A parent requests
    # the root of each child whose sibling is occupied.
    a, b, f, g, cap = z3.Ints('a b f g cap')
    bit = lambda expr: z3.If(expr, 1, 0)
    extra = lambda n: z3.If(n >= 2, n, 0)
    external = bit(z3.Xor(a > 0, b > 0))
    sends = bit(z3.And(b > 0, a < 2)) + bit(z3.And(a > 0, b < 2))
    known = z3.And(z3.Or(a >= 2, b > 0), z3.Or(b >= 2, a > 0))
    domain = [cap >= 1, a >= 0, b >= 0, a <= cap, b <= cap, f >= 0, g >= 0,
              a + f <= cap, b + g <= cap, z3.Implies(a == 0, f == 0), z3.Implies(b == 0, g == 0)]
    cases = {'root_available': known != (a+b >= 2),
             'exact_word_count': extra(a) + extra(b) + sends != external + extra(a+b),
             'disjoint_frontier_bound': a+b+f+g+external > 2*cap}
    out = {}
    for label, violation in cases.items():
        solver = z3.Solver()
        solver.add(*domain, violation)
        out[label] = str(solver.check())
        need(out[label] == 'unsat', label)
    # At height zero both possible occupancy states send zero and have no root.
    # At height 9 and k=256, level 1 contains 128..256 occupied nodes.
    # Each higher level h contains ceil(k/2**h)..min(k,512/2**h).
    # F = sum_h (2*n[h+1]-n[h]), where n[0]=k and n[9]=1.
    n = z3.IntVector('occupied', HEIGHT+1)
    bounds = [n[0] == 256, n[HEIGHT] == 1]
    for h in range(HEIGHT):
        bounds.extend([n[h+1] <= n[h], n[h] <= 2*n[h+1], n[h+1] <= 512 >> (h+1)])
    words = n[0] + z3.Sum([2*n[h+1]-n[h] for h in range(HEIGHT)])
    solver = z3.Solver()
    solver.add(*bounds, z3.Or(words < 257, words > 512))
    out['256_leaves_outside_257_to_512_words'] = str(solver.check())
    need(out['256_leaves_outside_257_to_512_words'] == 'unsat', '256-leaf interval')
    return out


def shape_control(indices, expected):
    # A complete synthetic tree makes both the layout and all hash values checkable.
    seed = bytes(range(WIDTH))
    row = [hashlib.sha256(i.to_bytes(2, 'big')).digest()[:WIDTH] for i in range(512)]
    tree = [row]
    for h in range(1, HEIGHT + 1):
        row = [parent_hash(seed, h, i//2, row[i], row[i+1]) for i in range(0, len(row), 2)]
        tree.append(row)
    sent = []
    def get(h, i):
        sent.append((h, i))
        return tree[h][i]
    nodes, root = walk(seed, indices, get)
    need(all(value == tree[h][i] for (h, i), value in nodes.items()), 'layout values')
    need(root == (tree[-1][0] if len(set(indices)) >= 2 else None), 'layout root')
    need(len(sent) == exact_words(indices) == expected, 'layout size')
    return len(sent)*WIDTH


def native_panel():
    msgs = [hashlib.sha256(b'Sitoshi SLH authentication path receipt' + i.to_bytes(2, 'big')).digest() for i in range(24)]
    with oqs.Signature(MECHANISM) as signer, oqs.Signature(MECHANISM) as verifier:
        pk = signer.generate_keypair()
        sigs = [signer.sign(m) for m in msgs]
        need(all(verifier.verify(m, s, pk) for m, s in zip(msgs, sigs)), 'original liboqs verdicts')
        prefixes = [s[:-PATH_BYTES] for s in sigs]
        payload, indices = encode(pk, msgs, sigs)
        need(len(payload) == WIDTH * exact_words(indices) <= 8192, 'actual size vs independent count')
        need(len(set(indices)) >= 2, 'native panel needs distinct top leaves')
        recovered = decode(pk, msgs, prefixes, payload)
        need(recovered == sigs and all(verifier.verify(m, s, pk) for m, s in zip(msgs, recovered)), 'native reconstructed verdicts')
        repeated_msgs = [msgs[0]]*2
        repeated_prefixes = [prefixes[0]]*2
        single, _ = encode(pk, repeated_msgs, [sigs[0]]*2)
        need(len(single) == PATH_BYTES and decode(pk, repeated_msgs, repeated_prefixes, single) == [sigs[0]]*2, 'repeated leaf')
        controls = [
            ('truncated stream', msgs, prefixes, payload[:-1]),
            ('trailing byte', msgs, prefixes, payload + b'\x00'),
            ('damaged shared path', msgs, prefixes, bytes([payload[0] ^ 1]) + payload[1:]),
            ('damaged repeated-leaf path', repeated_msgs, repeated_prefixes, bytes([single[0] ^ 1]) + single[1:]),
        ]
        rejected = 0
        for label, batch_msgs, batch_prefixes, bad in controls:
            try:
                decode(pk, batch_msgs, batch_prefixes, bad)
            except ValueError:
                rejected += 1
            else:
                raise ValueError('accepted damaged batch: ' + label)
        corrupted = sigs[0][:-1] + bytes([sigs[0][-1] ^ 1])
        need(not verifier.verify(msgs[0], corrupted, pk), 'native damaged path verdict')
        rejected += 1
    return {'payments': len(msgs), 'distinct_top_leaves': len(set(indices)), 'raw_path_bytes': PATH_BYTES*len(msgs),
            'encoded_path_bytes': len(payload), 'restored_signature_bytes': sum(map(len, recovered)), 'rejected_controls': rejected}


def update_draft(panel):
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    if BEGIN in text or END in text:
        need(text.count(BEGIN) == text.count(END) == 1 and text.index(BEGIN) < text.index(END), 'archival section markers')
        return 'previous verified panel retained'
    section = f'''\n{BEGIN}
== Shared authentication paths for SLH-DSA relay

A relay peer that already has the ordered messages, the shared public key and the first 7,712 bytes of each signature can reconstruct the final 144 bytes of every signature from one stream. At each tree height the sender provides the required sibling hashes in index order. A sibling whose children the receiver already knows costs zero transmitted bytes. The receiver verifies each reconstructed signature against its message and the shared public key before accepting the batch.

A single occupied top leaf needs nine hashes, even when many payments use it. For two or more occupied leaves, the stream contains one 16-byte hash per occupied leaf plus one per adjacent empty subtree on the frontier. Those empty subtrees are disjoint, so at most 512 hashes (8,192 bytes) cover any batch from the same key. With 256 distinct top leaves, contiguous leaves attain 4,112 bytes and alternating leaves attain 8,192 bytes. Sending the paths separately takes 36,864 bytes. These figures cover the authentication paths alone. Bitcoin witness weight and signature verification rules stay as specified in v1.3.

The recorded RunPod panel recovered {panel['payments']} complete liboqs signatures byte for byte. Its {panel['distinct_top_leaves']} distinct top leaves used {panel['encoded_path_bytes']} path bytes out of {panel['raw_path_bytes']} sent separately. Fresh keys and randomized signatures can change this measurement. The bound applies separately to each key. Encoding and decoding latency remain unmeasured.
{END}\n'''
    candidate = original + section.replace('\n', '\r\n' if b'\r\n' in original else '\n').encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as temp:
        path = Path(temp.name)
        temp.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as out:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(Path(out)/'proof.pdf')], cwd=ROOT, check=True, timeout=240)
        need(DRAFT.read_bytes() == original, 'archival source changed during compilation')
        shutil.copymode(DRAFT, path)
        os.replace(path, DRAFT)
    finally:
        path.unlink(missing_ok=True)
    return 'updated'


def main():
    hashes = archive_hashes()
    prior = previous_receipt()
    proofs = prove()
    layouts = {'singleton': shape_control([91], 9), 'contiguous_256': shape_control(range(256), 257),
               'alternating_256': shape_control(range(0, 512, 2), 512), 'all_512': shape_control(range(512), 512)}
    panel = native_panel()
    need(archive_hashes() == hashes, 'public archive changed during replay')
    draft = update_draft(panel)
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'proofs': proofs, 'shape_bytes': layouts,
                      'native': panel, 'turn_2411': prior, 'verified_public_pdfs': len(hashes), 'public_v13_sha256': PUBLIC_HASH,
                      'draft': draft, 'scope': 'Top authentication path payload for an ordered same-key batch. No transaction framing, CPU timing or consensus changes.'}, indent=2))


if __name__ == '__main__':
    main()
