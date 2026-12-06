import hashlib
import json
import shutil
import subprocess
import tempfile
from pathlib import Path

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
DATASET = ROOT / 'benchmarks/slh128s_cross_payment_hypertree_relay.json'
DATASET_SHA = 'c76b08ce9eac1f0b8472d1db8adde17cb2032f6f0002df1697e2392e9998428c'
N, SIG, NODE = 64, 7856, 16
LEVELS = range(1, 6)  # Count levels downward from the root.
PREFIX = SIG - len(LEVELS) * NODE
RAW_SIZE = N * SIG
BOUND = 498782
MARKER = '<release-slh128s-shared-key-relay-bound>'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def node_at(signature, depth):
    start = SIG - NODE * depth
    return signature[start:start + NODE]


def encode(signatures):
    require(len(signatures) == N and all(len(s) == SIG for s in signatures), 'signature array shape')
    packet = bytearray(b'\x01')
    for signature in signatures:
        packet.extend(signature[:PREFIX])
    for depth in LEVELS:
        nodes = [node_at(s, depth) for s in signatures]
        palette = dict.fromkeys(nodes)
        if len(palette) > 2 ** depth:
            return b'\x00' + b''.join(signatures)
        indices = {node: index for index, node in enumerate(palette)}
        packet.append(len(palette))
        packet.extend(b''.join(palette))
        packed = sum(indices[node] << (i * depth) for i, node in enumerate(nodes))
        packet.extend(packed.to_bytes(N * depth // 8, 'little'))
    return bytes(packet)


def decode(packet):
    require(bool(packet), 'missing mode')
    if packet[0] == 0:
        require(len(packet) == 1 + RAW_SIZE, 'raw frame length')
        return [packet[1 + i * SIG:1 + (i + 1) * SIG] for i in range(N)]
    require(packet[0] == 1 and 1 + N * PREFIX < len(packet) <= BOUND, 'palette frame length or mode')
    position = 1
    output = []
    for _ in range(N):
        output.append(bytearray(packet[position:position + PREFIX]) + bytearray(SIG - PREFIX))
        position += PREFIX
    for depth in LEVELS:
        require(position < len(packet), 'missing palette count')
        count = packet[position]
        position += 1
        require(1 <= count <= 2 ** depth, 'palette count')
        end = position + count * NODE
        next_position = end + N * depth // 8
        require(next_position <= len(packet), 'truncated palette or selectors')
        palette = [packet[i:i + NODE] for i in range(position, end, NODE)]
        packed = int.from_bytes(packet[end:next_position], 'little')
        position = next_position
        for i, signature in enumerate(output):
            index = (packed >> (i * depth)) & ((1 << depth) - 1)
            require(index < count, 'selector outside palette')
            start = SIG - NODE * depth
            signature[start:start + NODE] = palette[index]
    require(position == len(packet), 'trailing bytes')
    result = list(map(bytes, output))
    require(encode(result) == packet, 'noncanonical palette')
    return result


def sibling(leaf, depth):
    return (leaf >> (9 - depth)) ^ 1


def prove_bound():
    counts = [z3.Int('nodes_at_depth_' + str(d)) for d in LEVELS]
    solver = z3.Solver()
    size = 1 + N * PREFIX
    for depth, count in zip(LEVELS, counts):
        slots = {sibling(leaf, depth) for leaf in range(512)}
        require(slots == set(range(2 ** depth)), 'top-tree sibling address enumeration')
        solver.add(count >= 1, count <= len(slots))
        size += 1 + NODE * count + N * depth // 8
    solver.push()
    solver.add(size > BOUND)
    require(solver.check() == z3.unsat, 'packet exceeds claimed bound')
    solver.pop()
    solver.add(size == BOUND)
    require(solver.check() == z3.sat, 'unreachable arithmetic endpoint')
    # One placement simultaneously occupies every palette. Distinct synthetic
    # node labels test tightness of the geometry and actual serializer together.
    fixtures = []
    for leaf in range(0, 512, 8):
        tail = b''.join((512 * d + sibling(leaf, d)).to_bytes(NODE, 'big') for d in reversed(LEVELS))
        fixtures.append(bytes(PREFIX) + tail)
    packet = encode(fixtures)
    require(len(packet) == BOUND and decode(packet) == fixtures, 'spread-leaf endpoint')
    same = [fixtures[0]] * N
    require(decode(encode(same)) == same, 'single-position endpoint')
    opaque = [bytes(SIG - NODE) + i.to_bytes(NODE, 'big') for i in range(N)]
    raw = encode(opaque)
    require(raw[0] == 0 and decode(raw) == opaque, 'raw fallback')
    malformed = [packet[:-1], packet + b'\x00', bytes([2]) + packet[1:]]
    for candidate in malformed:
        try:
            decode(candidate)
        except ValueError:
            continue
        raise AssertionError('invalid frame accepted')
    return {'past_bound': 'unsat', 'endpoint': 'sat', 'spread_fixture_B': len(packet), 'saving_B': RAW_SIZE - len(packet)}


def live_round_trip():
    names = oqs.get_enabled_sig_mechanisms()
    algorithm = next((name for name in names if name.upper().replace('-', '_') in {'SLH_DSA_PURE_SHA2_128S', 'SLH_DSA_SHA2_128S'}), None)
    require(algorithm is not None, 'SLH-DSA-SHA2-128s pure backend missing')
    messages = [hashlib.sha256(b'Sitoshi shared-key relay byte bound v1/' + bytes([i])).digest() for i in range(N)]
    with oqs.Signature(algorithm) as signer:
        key = signer.generate_keypair()
        signatures = [signer.sign(message) for message in messages]
    require(len(key) == 32, 'public key length')
    packet = encode(signatures)
    require(packet[0] == 1, 'live same-key top tree exceeded its palette')
    rebuilt = decode(packet)
    require(rebuilt == signatures, 'live signature reconstruction')
    with oqs.Signature(algorithm) as verifier:
        for i, signature in enumerate(rebuilt):
            require(verifier.verify(messages[i], signature, key), 'liboqs verification')
            require(not verifier.verify(messages[(i + 1) % N], signature, key), 'wrong message accepted')
    return {'algorithm': algorithm, 'verified': N, 'wrong_messages_rejected': N, 'packet_B': len(packet), 'saving_B': RAW_SIZE - len(packet), 'nodes_by_depth': [len({node_at(s, d) for s in signatures}) for d in LEVELS], 'packet_sha256': hashlib.sha256(packet).hexdigest()}


def archive():
    original = DRAFT.read_bytes()
    if MARKER.encode() in original:
        return 'already present'
    section = '''

== Same-key SLH-DSA relay under SIT-BIP-0002 <release-slh128s-shared-key-relay-bound>

Turn 2220 measured 502,790 bytes for its raw relay packet and 494,666 bytes for its hypertree packet on 64 payments under one key. Those sizes include that benchmark’s framing.

A separate encoding gives a placement-independent bound for 64 honestly generated SLH-DSA-SHA2-128s signatures under one key. The five authentication nodes nearest the root of the top XMSS tree occupy the last 80 bytes of each signature. At successive depths the key determines at most 2, 4, 8, 16 and 32 different nodes. The encoder sends each distinct 16-byte node once at its depth. Each signature selects its node with 1, 2, 3, 4 or 5 bits respectively.

The 64 signature prefixes occupy 497,664 bytes. The five palettes use at most 992 bytes of node values, five count bytes and 120 selector bytes. Including one mode byte gives at most 498,782 bytes, saving at least 4,002 against the 502,784 unframed signature bytes. Enumeration of the 512 top-tree leaf positions and a serialized synthetic fixture attain the geometry bound. A fresh 64-payment liboqs run recovered every signature exactly, verified every payment and rejected every substituted message.

The comparison assumes the receiver already has the shared public key, ordered messages and batch boundary. Independent keys have separate top trees. The receiver reconstructs and verifies each complete signature. The relay saving gives no consensus weight or CPU credit.
'''
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='release-slh-relay-', suffix='.typ', delete=False) as source:
        candidate = Path(source.name)
        source.write(original + section.encode('utf-8'))
    try:
        with tempfile.TemporaryDirectory() as out:
            preview = Path(out) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(preview)], cwd=ROOT, check=True)
            require(preview.read_bytes().startswith(b'%PDF-'), 'draft preview')
        require(DRAFT.read_bytes() == original, 'archival draft changed during preview')
        shutil.copymode(DRAFT, candidate)
        candidate.replace(DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    formal = prove_bound()
    live = live_round_trip()
    archived_sha = hashlib.sha256(DATASET.read_bytes()).hexdigest() if DATASET.is_file() else None
    provenance = 'matches Turn 2220' if archived_sha == DATASET_SHA else ('absent' if archived_sha is None else 'different fixture')
    print(json.dumps({'status': 'PASS', 'formal': formal, 'fresh_liboqs': live, 'turn_2220_dataset': provenance, 'observed_dataset_sha256': archived_sha, 'draft': archive()}, sort_keys=True))


if __name__ == '__main__':
    main()
