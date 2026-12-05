"""Measure lossless top-path reconstruction for one SLH-DSA-SHA2-128s key.

Run with --archive to append the first green measurement to the archival draft.
To reproduce the exact structural result from a prior run, pass its comma-separated
leaf_indices to --indices. No signing key is needed for that check.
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

import z3

ROOT = Path(__file__).resolve().parents[2]
HEIGHT = 9
NODE = 16
SIG = 7856
PREFIX = SIG - HEIGHT * NODE
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
ORIGINAL = 'implementation/formal/release_sr1_joint_mask_degree_capacity_z3.py'
EXTERNAL = 'implementation/formal/release_slh128s_complete_fors_floor_z3.py'
MARKER = '// release-slh128s-top-tree-frontier-v1'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def file_hash(path):
    return sha(path.read_bytes()).hex()


def path_for(leaf):
    check(0 <= leaf < 1 << HEIGHT, 'top leaf outside tree')
    return [(height, (leaf >> height) ^ 1) for height in range(HEIGHT)]


def needed_nodes(leaves):
    return {node for leaf in leaves for node in path_for(leaf)}


def children(height, index):
    return (height - 1, 2 * index), (height - 1, 2 * index + 1)


def frontier(needed):
    available = set()
    literals = []
    for height in range(HEIGHT):
        for index in range(1 << (HEIGHT - height)):
            node = height, index
            if height and all(child in available for child in children(*node)):
                available.add(node)
            elif node in needed:
                available.add(node)
                literals.append(node)
    return literals


def certify(leaves):
    needed = needed_nodes(leaves)
    literals = frontier(needed)
    solver = z3.Solver()
    available = {}
    sent = {node: z3.Bool('send_%d_%d' % node) for node in sorted(needed)}
    for height in range(HEIGHT):
        for index in range(1 << (HEIGHT - height)):
            node = height, index
            here = z3.Bool('have_%d_%d' % node)
            available[node] = here
            computed = z3.And(*(available[c] for c in children(*node))) if height else False
            solver.add(here == z3.Or(sent.get(node, False), computed))
    solver.add(*(available[node] for node in needed))
    solver.push()
    chosen = set(literals)
    solver.add(*(bit == (node in chosen) for node, bit in sent.items()))
    check(solver.check() == z3.sat, 'frontier assignment did not reconstruct the paths')
    solver.pop()
    solver.add(z3.PbLe([(bit, 1) for bit in sent.values()], len(literals) - 1))
    check(solver.check() == z3.unsat, 'minimum literal count unproved')
    return {'payments': len(leaves), 'distinct_top_leaves': len(set(leaves)),
            'distinct_required_nodes': len(needed), 'minimum_literal_nodes': len(literals),
            'bytes_saved_vs_address_dedup': NODE * (len(needed) - len(literals)),
            'frontier_assignment': 'sat', 'one_fewer_literal': 'unsat'}


def top_leaf(public_key, message, signature_prefix):
    # FIPS 205 pure signing with empty context. H_msg emits 21 FORS bytes,
    # seven tree-index bytes (54 significant bits), then two leaf-index bytes.
    randomizer = signature_prefix[:NODE]
    digest = sha(randomizer + public_key + b'\x00\x00' + message)
    mgf_block = sha(randomizer + public_key[:NODE] + digest + bytes(4))
    tree = int.from_bytes(mgf_block[21:28], 'big') & ((1 << 54) - 1)
    return tree >> 45


def hash_parent(public_seed, node, left, right):
    height, index = node
    # SHA2 compressed address for XMSS layer 6, tree 0, TREE type 2.
    address = bytes([6]) + bytes(8) + bytes([2]) + bytes(4)
    address += height.to_bytes(4, 'big') + index.to_bytes(4, 'big')
    return sha(public_seed + bytes(64 - NODE) + address + left + right)[:NODE]


def encode(public_key, messages, signatures):
    values = {}
    leaves = []
    for message, signature in zip(messages, signatures, strict=True):
        check(len(signature) == SIG, 'unexpected signature length')
        leaf = top_leaf(public_key, message, signature)
        leaves.append(leaf)
        for offset, node in enumerate(path_for(leaf)):
            start = PREFIX + offset * NODE
            value = signature[start:start + NODE]
            check(values.setdefault(node, value) == value, 'same top-tree address has two values')
    prefixes = b''.join(sig[:PREFIX] for sig in signatures)
    baseline = prefixes + b''.join(values[node] for node in sorted(values))
    packed = prefixes + b''.join(values[node] for node in frontier(set(values)))
    return baseline, packed, leaves


def decode(public_key, messages, wire):
    offset = len(messages) * PREFIX
    check(len(wire) >= offset, 'truncated signature prefixes')
    prefixes = [wire[i:i + PREFIX] for i in range(0, offset, PREFIX)]
    paths = [path_for(top_leaf(public_key, m, p)) for m, p in zip(messages, prefixes, strict=True)]
    needed = {node for path in paths for node in path}
    values = {}
    hashes = 0
    # Walk precisely the ancestors required to reconstruct a requested node.
    # The bottom-up schedule chooses literals from public addresses alone.
    literals = frontier(needed)
    check(len(wire) == offset + NODE * len(literals), 'incorrect frontier length')
    for node in literals:
        values[node] = wire[offset:offset + NODE]
        offset += NODE

    def resolve(node):
        nonlocal hashes
        if node not in values:
            check(node[0] > 0, 'missing literal leaf')
            left, right = children(*node)
            values[node] = hash_parent(public_key[:NODE], node, resolve(left), resolve(right))
            hashes += 1
        return values[node]

    restored = [p + b''.join(resolve(node) for node in path) for p, path in zip(prefixes, paths, strict=True)]
    return restored, hashes


def measure():
    import oqs
    names = [name for name in oqs.get_enabled_sig_mechanisms()
             if ''.join(c for c in name.lower() if c.isalnum()) in
             {'slhdsasha2128s', 'slhdsapuresha2128s'}]
    check(len(names) == 1, 'expected one enabled pure SLH-DSA-SHA2-128s mechanism: ' + str(names))
    messages = [sha(b'Sitoshi shared-wallet top tree v1' + i.to_bytes(4, 'big')) for i in range(64)]
    with oqs.Signature(names[0]) as signer, oqs.Signature(names[0]) as verifier:
        public_key = signer.generate_keypair()
        check(len(public_key) == 32, 'unexpected public key length')
        signatures = [signer.sign(message) for message in messages]
        panels = []
        for count in (16, 64):
            corpus = signatures[:count]
            baseline, wire, leaves = encode(public_key, messages[:count], corpus)
            restored, hashes = decode(public_key, messages[:count], wire)
            check(restored == corpus, 'standard signature bytes changed on reconstruction')
            check(all(verifier.verify(m, s, public_key) for m, s in zip(messages[:count], restored, strict=True)),
                  'liboqs verification failed')
            for malformed in (wire[:-1], wire + bytes(1)):
                try:
                    decode(public_key, messages[:count], malformed)
                except ValueError:
                    continue
                raise ValueError('decoder accepted an incorrect length')
            row = certify(leaves)
            check(len(baseline) - len(wire) == row['bytes_saved_vs_address_dedup'], 'wire/model discrepancy')
            row.update(ordinary_signature_bytes=count * SIG, address_dedup_bytes=len(baseline),
                       reconstructed_wire_bytes=len(wire), decoder_parent_hashes=hashes,
                       verified_standard_signatures=count, wire_sha256=sha(wire).hex())
            panels.append(row)
    check(panels[-1]['decoder_parent_hashes'] > 0, 'corpus did not exercise parent reconstruction')
    return {'mechanism': names[0], 'leaf_indices': leaves, 'panels': panels}


def replay():
    # Prior release scripts may preview or append to their own archive. Isolate
    # their entire run, including nested formal checks, from this turn's draft.
    with tempfile.TemporaryDirectory() as directory:
        mirror = Path(directory)
        for name in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT / name, mirror / name)
        if (ROOT / 'site/data').is_dir():
            shutil.copytree(ROOT / 'site/data', mirror / 'site/data')
        result = subprocess.run([sys.executable, ORIGINAL], cwd=mirror, stdout=subprocess.PIPE,
                                text=True, check=True)
        report = None
        for line_start in [0] + [i + 1 for i, char in enumerate(result.stdout) if char == '\n']:
            if result.stdout[line_start:line_start + 1] != '{':
                continue
            try:
                candidate, _ = json.JSONDecoder().raw_decode(result.stdout, line_start)
            except ValueError:
                continue
            if candidate.get('status') == 'PASS' and 'replays' in candidate:
                report = candidate
                break
        check(report is not None, 'missing original proposal replay report')
        nested = report['replays']
        check(nested['external_exit'] == 0 and nested['external_source_sha256'] == file_hash(ROOT / EXTERNAL),
              'external formal replay missing or source mismatch')
        check(nested['public_v07_sha256'] == PUBLIC_HASH, 'original replay used a different release')
        def capacity_rows(value):
            if isinstance(value, dict):
                if 'maximum_groups_passing_dimension_test' in value:
                    yield value
                for child in value.values():
                    yield from capacity_rows(child)
            elif isinstance(value, list):
                for child in value:
                    yield from capacity_rows(child)
        rows = {(r['queries'], r['rank_per_group'], r['maximum_groups_passing_dimension_test'])
                for r in capacity_rows(report)}
        check(rows == {(166, 43, 95), (146, 46, 89)}, 'Turn 1256 capacity figures changed')
    return {'original_source_sha256': file_hash(ROOT / ORIGINAL), 'external_source_sha256': file_hash(ROOT / EXTERNAL),
            'groups_at_166_and_146_queries': [95, 89], 'external_exit': 0}


def archive(result):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    if MARKER.encode() in original:
        return 'first verified measurement already archived'
    lines = ['', MARKER, '== Reconstructing shared SLH-DSA authentication paths', '',
             'A wallet signed 64 distinct payment digests with one SLH-DSA-SHA2-128s key. Both encodings retained every signature byte below the top authentication path and every top-layer WOTS+ signature. The decoder derived top-tree addresses from the payment digest, public key and signature randomizer. The counts below cover the signature vector with the key, ordered messages and input count supplied by the transaction context.', '']
    for row in result['panels']:
        lines.append(('For {payments} payments, sending each distinct path node once used {address_dedup_bytes} bytes. Reconstructing parents reduced the vector to {reconstructed_wire_bytes} bytes, saving {bytes_saved_vs_address_dedup} bytes at the cost of {decoder_parent_hashes} additional parent hashes. The decoder recovered all {verified_standard_signatures} standard signatures byte for byte and liboqs verified each one.').format(**row))
        lines.append('')
    lines += ['Z3 certified the minimum count of transmitted nodes when the encoder can send a required 16-byte node and the decoder can compute a parent from two children. The model starts with no top-tree leaf hashes. Turn 1247 measured zero savings for its independent-key workload. Block verification time and consensus charging for this shared-key encoding remain open.', '',
              'The Turn 1256 SR-1 replay reproduced the necessary capacity limits of 95 groups at 166 queries and 89 groups at 146 queries. Complete-transcript privacy and the SR1-F14 soundness review remain open.', '']
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as file:
        candidate = Path(file.name)
        file.write(original + ('\n' + '\n'.join(lines)).encode())
    try:
        with tempfile.TemporaryDirectory() as directory:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(directory) / 'preview.pdf')], check=True)
        check(draft.read_bytes() == original, 'archival draft changed during preview')
        shutil.copymode(draft, candidate)
        os.replace(candidate, draft)
    finally:
        candidate.unlink(missing_ok=True)
    return 'appended after successful Typst preview'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    parser.add_argument('--indices', help='comma-separated top leaves from a recorded corpus')
    args = parser.parse_args()
    check(certify([0])['minimum_literal_nodes'] == 9, 'single-path control')
    check(certify([0, 1, 2])['bytes_saved_vs_address_dedup'] == 16, 'three-leaf control')
    if args.indices is not None:
        check(not args.archive, 'archiving requires the signed corpus run')
        leaves = [int(value) for value in args.indices.split(',')]
        print(json.dumps(certify(leaves), sort_keys=True))
        return
    check(file_hash(ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf') == PUBLIC_HASH, 'public PDF digest mismatch')
    result = measure()
    result.update(repository_replays=replay(), public_v07_sha256=PUBLIC_HASH, z3=z3.get_version_string(),
                  source_sha256=file_hash(Path(__file__)), status='PASS')
    if args.archive:
        result['archive'] = archive(result)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
