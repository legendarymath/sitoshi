"""Matched SR-1 opening experiment. Run with --archive to update the private draft."""
import argparse
import hashlib
import hmac
import json
import os
import re
import shutil
import struct
import subprocess
import tempfile
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
HEIGHT = 15
ROWS = 1 << HEIGHT
HALF = ROWS // 2
QUERIES = 81
HEAD = struct.Struct('>4sBBHH')
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
BEGIN = '// BEGIN release_sr1_paired_owner_leaves_z3'
END = '// END release_sr1_paired_owner_leaves_z3'
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def u16(value):
    return struct.pack('>H', value)


def header(mode, owners):
    return HEAD.pack(b'SPLO', mode, HEIGHT, owners, QUERIES)


def fixture(owner, position):
    return digest(b'public eight-byte fixture' + u16(owner) + u16(position))[:8]


def record(mode, owner, pos, salt_key, context):
    body = fixture(owner, pos)
    if mode == 1:
        body += fixture(owner, pos + HALF)
    # The deterministic key and session are public fixtures for replay.
    salt = hmac.digest(salt_key, b'salt' + context + u16(pos), 'sha256')
    return body + salt


def owner_hash(context, owner, pos, opened):
    return digest(b'owner' + context + u16(owner) + u16(pos) + opened)


def leaf_hash(context, pos, commitments):
    return digest(b'row' + context + u16(pos) + b''.join(commitments))


def parent(left, right):
    return digest(b'node' + left + right)


def build(mode, owners):
    context = header(mode, owners)
    width = HALF if mode else ROWS
    keys = [digest(b'public salt fixture' + u16(i)) for i in range(owners)]
    leaves = []
    uploaded = 0
    for pos in range(width):
        commitments = []
        for owner, key in enumerate(keys):
            opened = record(mode, owner, pos, key, context)
            commitments.append(owner_hash(context, owner, pos, opened))
        uploaded += sum(map(len, commitments))
        leaves.append(leaf_hash(context, pos, commitments))
    levels = [leaves]
    while len(levels[-1]) > 1:
        previous = levels[-1]
        levels.append([parent(previous[i], previous[i + 1]) for i in range(0, len(previous), 2)])
    return levels, keys, uploaded


def matched_queries(root_a, root_b):
    # Both roots precede the common challenge. This transcript matches the two benchmark arms.
    seed = digest(b'SR1 paired opening comparison' + root_a + root_b)
    selected = set()
    counter = 0
    while len(selected) < QUERIES:
        word = digest(seed + struct.pack('>I', counter))[:2]
        selected.add(int.from_bytes(word, 'big') % HALF)
        counter += 1
    return sorted(selected)


def positions(mode, queries):
    return list(queries) if mode else list(queries) + [x + HALF for x in queries]


def encode(mode, owners, built, queries):
    levels, keys, _ = built
    context = header(mode, owners)
    result = bytearray(context + levels[-1][0])
    active = positions(mode, queries)
    for pos in active:
        for owner, key in enumerate(keys):
            result.extend(record(mode, owner, pos, key, context))
    siblings = 0
    for nodes in levels[:-1]:
        known = set(active)
        for pos in active:
            if pos ^ 1 not in known:
                result.extend(nodes[pos ^ 1])
                siblings += 1
        active = sorted({pos // 2 for pos in active})
    return bytes(result), siblings


def read_opening(wire, mode, owners, queries, trusted_root):
    # The reader has no owner keys, tree levels or prover path indices.
    offset = 0
    def take(count):
        nonlocal offset
        end = offset + count
        require(end <= len(wire), 'short opening')
        part = wire[offset:end]
        offset = end
        return part
    context = header(mode, owners)
    require(take(HEAD.size) == context, 'wrong profile')
    require(take(32) == trusted_root, 'wrong advertised root')
    require(len(queries) == QUERIES and sorted(set(queries)) == queries, 'invalid query list')
    require(0 <= queries[0] and queries[-1] < HALF, 'query out of range')
    indices = sorted({j for i in queries for j in ((i,) if mode else (i, i + HALF))})
    known = {}
    values = {}
    for pos in indices:
        commitments = []
        for owner in range(owners):
            raw = take(48 if mode else 40)
            values[owner, pos] = raw[:8]
            if mode:
                values[owner, pos + HALF] = raw[8:16]
            commitments.append(owner_hash(context, owner, pos, raw))
        known[pos] = leaf_hash(context, pos, commitments)
    for _ in range(HEIGHT - mode):
        next_level = {}
        for p in sorted({i >> 1 for i in known}):
            left = known.get(2 * p)
            right = known.get(2 * p + 1)
            if left is None:
                left = take(32)
            if right is None:
                right = take(32)
            next_level[p] = parent(left, right)
        known = next_level
    require(offset == len(wire) and known == {0: trusted_root}, 'opening authentication failed')
    return values


def must_reject(wire, mode, owners, queries, root):
    try:
        read_opening(wire, mode, owners, queries, root)
    except ValueError:
        return
    raise AssertionError('reader accepted a negative control')


def flip(wire, offset):
    changed = bytearray(wire)
    changed[offset] ^= 1
    return bytes(changed)


def panel(owners):
    trees = [build(m, owners) for m in (0, 1)]
    roots = [tree[0][-1][0] for tree in trees]
    queries = matched_queries(*roots)
    rows = []
    expected = {(o, j): fixture(o, j) for o in range(owners) for i in queries for j in (i, i + HALF)}
    for mode, tree in enumerate(trees):
        wire, count = encode(mode, owners, tree, queries)
        root = roots[mode]
        opened = read_opening(wire, mode, owners, queries, root)
        require(opened == expected, 'opened values differ from requested fixture rows')
        body_start = HEAD.size + 32
        for bad in (wire[:-1], wire + bytes(1), flip(wire, body_start), flip(wire, -1)):
            must_reject(bad, mode, owners, queries, root)
        must_reject(wire, mode, owners, queries, roots[1 - mode])
        if mode:
            reversed_pair = wire[:body_start] + wire[body_start + 8:body_start + 16] + wire[body_start:body_start + 8] + wire[body_start + 16:]
            must_reject(reversed_pair, mode, owners, queries, root)
        salts = 32 * owners * QUERIES * (2 - mode)
        values = 16 * owners * QUERIES
        require(len(wire) == HEAD.size + 32 + values + salts + 32 * count, 'wire ledger mismatch')
        rows.append({'wire_B': len(wire), 'header_B': HEAD.size, 'root_B': 32, 'salt_B': salts, 'value_B': values, 'sibling_hashes': count, 'upload_B': tree[2], 'wire_sha256': digest(wire).hex()})
    base, paired = rows
    require(base['sibling_hashes'] == 2 * paired['sibling_hashes'], 'half-tree symmetry failed')
    require(paired['sibling_hashes'] <= 614, 'path bound exceeded')
    require(base['upload_B'] == 2 * paired['upload_B'] == 32 * ROWS * owners, 'digest upload ledger mismatch')
    return {'owners': owners, 'row_leaves': base, 'paired_leaves': paired, 'saved_wire_B': base['wire_B'] - paired['wire_B']}


def solve(expected, *constraints):
    solver = z3.Solver()
    solver.set(timeout=20000)
    solver.add(*constraints)
    actual = solver.check()
    require(actual == expected, f'expected {expected}, got {actual}')
    return str(actual)


def formal():
    # SLH-DSA-SHA2-128s uses 32 message nibbles and three checksum nibbles per WOTS+ digest.
    x = z3.IntVector('msg_x', 32)
    y = z3.IntVector('msg_y', 32)
    a = z3.IntVector('checksum_x', 3)
    b = z3.IntVector('checksum_y', 3)
    bounds = [z3.And(v >= 0, v < 16) for v in list(x) + list(y) + list(a) + list(b)]
    checksum = lambda v: sum((16 ** i) * v[i] for i in range(3))
    message_order = [x[i] <= y[i] for i in range(32)] + [z3.Sum(x) < z3.Sum(y)]
    common = bounds + message_order + [checksum(a) == 480 - z3.Sum(x), checksum(b) == 480 - z3.Sum(y)]
    external = solve(z3.unsat, *common, *[a[i] <= b[i] for i in range(3)])
    control = solve(z3.sat, *common)
    # Each active parent requires two children. An absent child consumes one sibling hash.
    height = HEIGHT - 1
    active = z3.IntVector('active_nodes', height + 1)
    limits = [active[0] == QUERIES, active[height] == 1]
    for i in range(height):
        limits.extend([active[i + 1] <= active[i], active[i] <= 2 * active[i + 1], active[i + 1] >= 1])
    siblings = sum(2 * active[i + 1] - active[i] for i in range(height))
    bound = solve(z3.unsat, *limits, siblings > 614)
    # A concrete set of leaves must attain the extremum too.
    spread = {int(format(i, '014b')[::-1], 2) for i in range(QUERIES)}
    paths = 0
    for _ in range(height):
        paths += sum((i ^ 1) not in spread for i in spread)
        spread = {i >> 1 for i in spread}
    require(paths == 614 and spread == {0}, 'extremal query fixture failed')
    return {'external_WOTS_checksum_joint_order': external, 'external_without_checksum_order': control, 'paired_path_above_614': bound, 'attained_sibling_hashes': paths}


def audit_release():
    releases = ROOT / 'specs/releases'
    manifest = (releases / 'SHA256SUMS.txt').read_text()
    results = {}
    for minor in range(1, 8):
        name = f'Sitoshi-PQ-BTC-v0.{minor}.pdf'
        found = [line for line in manifest.splitlines() if name in line]
        require(len(found) == 1, f'manifest entry for {name}')
        actual = digest((releases / name).read_bytes()).hex()
        require(re.search(r'(?<![0-9a-f])' + actual + r'(?![0-9a-f])', found[0].lower()), f'checksum for {name}')
        results[name] = actual
    require(results['Sitoshi-PQ-BTC-v0.7.pdf'] == V07, 'v0.7 differs from published digest')
    return results


def archive(result):
    row = result['panels'][-1]
    base, paired = row['row_leaves'], row['paired_leaves']
    block = '\n'.join([BEGIN, '= Research record for paired recovery openings', '',
        f"For 12 owners, this experiment opened 81 pairs of eight-byte fixture rows out of 32,768 rows per owner. The row-leaf transcript used {base['wire_B']:,} bytes. Committing each pair as one salted leaf used {paired['wire_B']:,} bytes at the same query positions, saving {row['saved_wire_B']:,} bytes. Both counts include the profile header, root, values, salts and sibling hashes. The layout requires both members of each pair to be opened together.", '',
        f"Owner uploads to the tree builder fell from {base['upload_B']:,} to {paired['upload_B']:,} digest bytes before transport framing. The verifier checked the opened fixture values against each layout's pinned root. With 81 distinct pairs, the paired tree requires at most 614 sibling hashes. A concrete query set attains the bound. The experiment uses public fixtures. Complete private proof size, query soundness, hiding across retries and wallet recovery time remain open.", '',
        'Turn 1487 used a 13-byte header and measured 487,501 bytes for separate owner trees and 111,917 bytes for the shared tree. This experiment uses a 10-byte header and new roots. Its savings use the matched row-leaf baseline above.', '',
        'SIT-BIP-0501 R7.17 restricts joint trace batches to seeds held by one owner. The frozen single-seed ledger is 268,282 bytes. Red-Team closed the joint custody text issue and opened SR1-F26 on owner-held rebuilds at Turn 1484. One challenge per commitment and fresh owner randomness on restart await independent clearance. The paired opening experiment supplies no retry clearance.', '',
        'Turn 1485 adopted SIT-BIP-0412 R6.1 in the research catalog. Its independent validator matched all 200,000 fuzz cases. Of those, 6,744 passed, with a maximum of 1,497 WU (375 vB). The fee bound assumes the tested relay policy. For SIT-BIP-0413, Turn 1480 reached fresh issuance in 300 of 300 histories at both 1,024 and 4,096 unpaid invoices in the persistent and reset panels. The council still requires independent Red-Team confirmation.', '',
        'Turn 1486 checked 48 mined payment panels. In the 1,024-payment pool, keeping the signer offline added 39 WU for all payments, 71 WU with one deferred, 16,425 WU for the scattered quarter and 361 WU for a single payment, each against fresh authorization of the same selection. These comparisons concern payments under one ML-DSA key.', END])
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    require(source.count(BEGIN) == source.count(END) and source.count(BEGIN) <= 1, 'ambiguous archival section')
    if BEGIN in source:
        left, rest = source.split(BEGIN, 1)
        require(END in rest, 'archive markers out of order')
        target = left + block + rest.split(END, 1)[1]
    else:
        target = source + '\n\n' + block + '\n'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as temp:
        # Keep the compiling source beside the draft so relative imports resolve identically.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
            staged = Path(out.name)
        try:
            staged.write_bytes(target.encode('utf-8'))
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(temp) / 'private.pdf')], cwd=ROOT, check=True)
            require(DRAFT.read_bytes() == original, 'draft changed during verification')
            if target != source:
                shutil.copymode(DRAFT, staged)
                os.replace(staged, DRAFT)
        finally:
            staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    # Independently reconcile Turn 1487's wire ledger using its reported path count and framing.
    payload = 12 * 162 * (8 + 32)
    require(13 + 32 + payload + 1066 * 32 == 111917, 'Turn 1487 shared wire')
    require(13 + 12 * 32 + payload + 12 * 1066 * 32 == 487501, 'Turn 1487 separate wire')
    report = {'formal': formal(), 'release_sha256': audit_release(), 'panels': [panel(1), panel(12)], 'z3_version': z3.get_version_string(), 'scope': 'Public synthetic eight-byte rows. Both rows in every pair are requested. Uploads exclude transport. No full AIR, privacy, retry safety or signature aggregation claim.'}
    if args.archive:
        archive(report)
    report.update(status='PASS', private_archive_compiled=args.archive)
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
