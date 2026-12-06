"""Prove literal-node minimality and round-trip a fresh SLH-DSA relay payload.

Both encodings have the same side information: one public key, the ordered
messages, the signature suite and the batch count. There is no receiver cache.
Only original upper authentication nodes can be transmitted as literals. The
only derivation is the standard hash of two children at their tree address.
"""
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.1.pdf'
PUBLIC_SHA = '095d62f49f1b396a56f424a85411b3cccdc08c5a20b38e1647035514c39c4234'
HANDOFF = ROOT / 'specs/drafts/sit_bip_0304_r6_10_1_fe1_1641_record_handoff.py'
HANDOFF_SHA = '6330902e056880681fc2cfec9be13fff8a9f73df400c8cf8ea4de30a3c4edb5f'
MARK = '= Minimum literal nodes for SLH-DSA upper-tree relay'
HEIGHT, N, SIG_BYTES, COUNT = 9, 16, 7856, 48
PREFIX = SIG_BYTES - HEIGHT * N


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def path_nodes(index, height):
    leaf = (1 << height) + index
    return [((leaf >> level) ^ 1) for level in range(height)]


def literal_plan(wanted, height):
    available, send = set(), set()
    for node in range((2 << height) - 1, 1, -1):
        derived = 2 * node in available and 2 * node + 1 in available
        if node in wanted and not derived:
            send.add(node)
        if node in wanted or derived:
            available.add(node)
    return sorted(send)


def prove_minimum(wanted, height, plan):
    # Independent reachability constraints. Send decisions are free at every
    # requested address. No equation allows recovery of a child from a parent.
    solver = z3.Solver()
    solver.set(timeout=10000)
    sent = {n: z3.Bool(f'send_{n}') for n in wanted}
    known = {}
    for node in range((2 << height) - 1, 1, -1):
        known[node] = z3.Bool(f'known_{node}')
        children = (z3.And(known[2 * node], known[2 * node + 1])
                    if 2 * node in known else z3.BoolVal(False))
        solver.add(known[node] == z3.Or(sent.get(node, False), children))
    solver.add(*(known[n] for n in wanted))
    solver.push()
    chosen = set(plan)
    solver.add(*(flag == (n in chosen) for n, flag in sent.items()))
    require(solver.check() == z3.sat, 'proposed literal plan is insufficient')
    solver.pop()
    solver.add(z3.PbLe([(flag, 1) for flag in sent.values()], len(plan) - 1))
    verdict = solver.check()
    require(verdict == z3.unsat, f'smaller literal plan check returned {verdict}')


def solver_controls():
    for mask in range(1, 256):
        wanted = set().union(*(path_nodes(i, 3) for i in range(8) if mask & (1 << i)))
        prove_minimum(wanted, 3, literal_plan(wanted, 3))
    all_paths = set().union(*(path_nodes(i, HEIGHT) for i in range(1 << HEIGHT)))
    plan = literal_plan(all_paths, HEIGHT)
    require(plan == list(range(512, 1024)), 'full-tree literal addresses')
    prove_minimum(all_paths, HEIGHT, plan)
    return {'depth_three_nonempty_subsets': 255, 'full_tree_distinct_node_bytes': N * len(all_paths), 'full_tree_minimum_literal_bytes': N * len(plan)}


def select_suite():
    installed = {''.join(c for c in name.lower() if c.isalnum()): name for name in oqs.get_enabled_sig_mechanisms()}
    for label, framed in [('slhdsapuresha2128s', True), ('slhdsasha2128s', True), ('sphincssha2128ssimple', False)]:
        if label in installed:
            return installed[label], framed
    raise RuntimeError('liboqs SHA2-128s pure or SPHINCS+ SHA2-128s-simple required')


def top_index(prefix, pk, message, framed):
    # SHA2-128s H_msg. The first 21 digest bytes select FORS indices. The
    # following 54 tree bits supply the six upper XMSS leaf indices.
    r = prefix[:N]
    m = b'\x00\x00' + message if framed else message
    inner = sha(r + pk + m)
    digest = sha(r + pk[:N] + inner + bytes(4))
    tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
    return tree >> 45


def parent_hash(seed, node, left, right):
    depth = node.bit_length() - 1
    height = HEIGHT - depth
    index = node - (1 << depth)
    # Compressed SHA2 address for layer 6, tree 0, TREE (type 2).
    address = bytes([6]) + bytes(8) + bytes([2]) + bytes(4) + height.to_bytes(4, 'big') + index.to_bytes(4, 'big')
    return sha(seed + bytes(64 - N) + address + left + right)[:N]


def encode(signatures, pk, messages, framed):
    nodes = {}
    for sig, msg in zip(signatures, messages, strict=True):
        require(len(sig) == SIG_BYTES, 'unexpected stock signature length')
        path = path_nodes(top_index(sig, pk, msg, framed), HEIGHT)
        for level, node in enumerate(path):
            start = PREFIX + level * N
            value = sig[start:start + N]
            require(nodes.setdefault(node, value) == value, 'inconsistent upper-tree node for this public key')
    plan = literal_plan(set(nodes), HEIGHT)
    prove_minimum(set(nodes), HEIGHT, plan)
    common = b''.join(sig[:PREFIX] for sig in signatures)
    distinct_wire = common + b''.join(nodes[n] for n in sorted(nodes))
    minimum_wire = common + b''.join(nodes[n] for n in plan)
    return distinct_wire, minimum_wire, len(nodes), len(plan)


def decode(wire, pk, messages, framed, minimum):
    # The receiver obtains addresses solely from the received prefixes and its
    # stated side information. The encoder's plan and signatures are inaccessible.
    offset = PREFIX * len(messages)
    require(len(wire) >= offset, 'short signature prefixes')
    prefixes = [wire[i:i + PREFIX] for i in range(0, offset, PREFIX)]
    paths = [path_nodes(top_index(p, pk, m, framed), HEIGHT) for p, m in zip(prefixes, messages, strict=True)]
    wanted = set().union(*paths)
    plan = literal_plan(wanted, HEIGHT) if minimum else sorted(wanted)
    require(len(wire) == offset + N * len(plan), 'literal payload length mismatch')
    cache = {n: wire[offset + i*N:offset + (i+1)*N] for i, n in enumerate(plan)}
    def get(node):
        if node not in cache:
            require(node < 1 << HEIGHT, 'missing leaf literal')
            cache[node] = parent_hash(pk[:N], node, get(2 * node), get(2 * node + 1))
        return cache[node]
    rebuilt = [p + b''.join(get(n) for n in path) for p, path in zip(prefixes, paths, strict=True)]
    return rebuilt, len(cache) - len(plan)


def payment_panel():
    suite, framed = select_suite()
    messages = [sha(b'Sitoshi upper-tree release replay/v1/' + i.to_bytes(4, 'big')) for i in range(COUNT)]
    with oqs.Signature(suite) as signer:
        pk = signer.generate_keypair()
        require(len(pk) == 2 * N, 'unexpected public key size')
        signatures = [signer.sign(m) for m in messages]
    distinct, minimum, nodes, literals = encode(signatures, pk, messages, framed)
    stock, stock_hashes = decode(distinct, pk, messages, framed, False)
    rebuilt, hashes = decode(minimum, pk, messages, framed, True)
    require(stock == rebuilt == signatures and stock_hashes == 0, 'byte round trip failed')
    require(hashes > 0 and len(distinct) > len(minimum), 'panel did not exercise parent reconstruction')
    with oqs.Signature(suite) as verifier:
        require(all(verifier.verify(m, s, pk) for m, s in zip(messages, rebuilt, strict=True)), 'stock verification failed')
        require(not verifier.verify(messages[1], rebuilt[0], pk), 'changed-payment control failed')
    return {'suite': suite, 'empty_context_pure_framing': framed, 'payments': COUNT, 'distinct_upper_nodes': nodes, 'minimum_literal_nodes': literals, 'decoder_parent_hashes': hashes, 'distinct_payload_bytes': len(distinct), 'minimum_payload_bytes': len(minimum), 'saved_vs_distinct_bytes': len(distinct) - len(minimum), 'payload_sha256': sha(minimum).hex(), 'stock_signatures_verified': len(rebuilt)}


def archive(panel, controls):
    before = DRAFT.read_bytes()
    if MARK.encode() in before:
        return 'first passing panel already archived'
    section = f'''\n\n{MARK}\n\nFor one public key and an empty receiver cache, the sender and receiver derive the upper-tree node addresses from the ordered messages and signature prefixes. A sender can omit a required node when the receiver can compute it from its two children. Z3 checked that sending one fewer literal node leaves at least one required address unavailable in the measured batch. The literal choices are restricted to nodes in the original authentication paths.\n\nThe first passing RunPod panel used `{panel['suite']}` on {panel['payments']} distinct payment digests. Sending each distinct node once took {panel['distinct_payload_bytes']} payload bytes. Sending {panel['minimum_literal_nodes']} literal nodes took {panel['minimum_payload_bytes']} bytes and required {panel['decoder_parent_hashes']} parent hashes to decode. Both readers recovered every stock signature byte. Liboqs verified all {panel['stock_signatures_verified']} payments and rejected the changed-message control. The ordered messages, public key, suite and count are common side information. Fresh keys and signing randomness can change the measured byte counts.\n\nAs a separate structural control, covering every leaf of a height-nine tree requires {controls['full_tree_minimum_literal_bytes']} literal node bytes under this rule. Sending each distinct node once requires {controls['full_tree_distinct_node_bytes']} node bytes. These figures cover only the upper authentication paths. The result concerns experimental relay encoding. Aggregate-proof size, consensus weight and verifier timing remain separate questions.\n\nFirst passing relay payload SHA-256: `{panel['payload_sha256']}`.\n'''
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        candidate = Path(f.name)
    try:
        candidate.write_bytes(before + section.encode())
        with tempfile.TemporaryDirectory() as d:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(d) / 'private.pdf')], cwd=ROOT, check=True, timeout=90)
        require(DRAFT.read_bytes() == before, 'archival draft changed during private compile')
        candidate.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
        candidate.replace(DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'appended after private Typst compile'


def main():
    require(sha(PUBLIC.read_bytes()).hex() == PUBLIC_SHA, 'public v1.1 digest mismatch')
    require(sha(HANDOFF.read_bytes()).hex() == HANDOFF_SHA, 'frozen R6.10.1 source digest mismatch')
    replay = subprocess.run([sys.executable, str(HANDOFF)], cwd=ROOT, capture_output=True, text=True, timeout=30)
    verdict = 'R6101_FE1_1641_FALCON_1471_RECORD_CLOSED_HANDOFF_LISTED'
    require(replay.returncode == 0 and verdict in replay.stdout, 'Falcon and FE-1 formal replay failed: ' + replay.stderr[-400:])
    controls = solver_controls()
    panel = payment_panel()
    archived = archive(panel, controls)
    print(json.dumps({'status': 'PASS', 'controls': controls, 'relay_panel': panel, 'formal_replay': verdict, 'draft': archived, 'public_v1_1_sha256': PUBLIC_SHA}, sort_keys=True))


if __name__ == '__main__':
    main()
