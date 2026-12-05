"""Check a compact transport for distinct H10/W8 LMS signatures under one typed key."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
H = 10
N = 1 << H
LMS = 6
OTS = 4
I = b'Sitoshi-LMS-test'
MAGIC = b'SLC1'
BODY = 32 * (1 + 34)
MARK = '// release-lms-typed-enrollment-budget-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def u32(x):
    return struct.pack('>I', x)


def u16(x):
    return struct.pack('>H', x)


def sha(data):
    return hashlib.sha256(data).digest()


def chain(prefix, value, start, stop):
    for j in range(start, stop):
        value = sha(prefix + bytes([j]) + value)
    return value


def secret(q, i):
    return sha(b'public test fixture only/' + I + u32(q) + u16(i))


def digits(identifier, q, randomizer, message):
    digest = sha(identifier + u32(q) + b'\x81\x81' + randomizer + message)
    return digest + u16(sum(255 - x for x in digest))


def leaf_hash(identifier, q, endpoints):
    ots_key = sha(identifier + u32(q) + b'\x80\x80' + b''.join(endpoints))
    return sha(identifier + u32(N + q) + b'\x82\x82' + ots_key)


def parent(identifier, node, left, right):
    return sha(identifier + u32(node) + b'\x83\x83' + left + right)


def build_tree():
    tree = [b''] * (2 * N)
    for q in range(N):
        prefix = I + u32(q)
        tree[N + q] = leaf_hash(I, q, [chain(prefix + u16(i), secret(q, i), 0, 255) for i in range(34)])
    for node in range(N - 1, 0, -1):
        tree[node] = parent(I, node, tree[2 * node], tree[2 * node + 1])
    return tree


def proof_nodes(indices):
    active = {N + q for q in indices}
    siblings = []
    for _ in range(H):
        siblings.extend(sorted((v ^ 1) for v in active if (v ^ 1) not in active))
        active = {v // 2 for v in active}
    return siblings


def signed_fixture(tree, q):
    message = b'payment/' + u32(q)
    randomizer = sha(b'fixture randomizer/' + u32(q))
    values = [chain(I + u32(q) + u16(i), secret(q, i), 0, d) for i, d in enumerate(digits(I, q, randomizer, message))]
    body = randomizer + b''.join(values)
    node = N + q
    path = []
    for _ in range(H):
        path.append(tree[node ^ 1])
        node //= 2
    ordinary = u32(q) + u32(OTS) + body + u32(LMS) + b''.join(path)
    return message, body, ordinary


def parse_key(key):
    require(len(key) == 56 and key[:8] == u32(LMS) + u32(OTS), 'unsupported enrolled key')
    return key[8:24], key[24:]


def recover_leaf(identifier, q, message, body):
    require(len(body) == BODY and 0 <= q < N, 'bad leaf record')
    endpoints = []
    for i, d in enumerate(digits(identifier, q, body[:32], message)):
        value = body[32 + 32*i:64 + 32*i]
        endpoints.append(chain(identifier + u32(q) + u16(i), value, d, 255))
    return leaf_hash(identifier, q, endpoints)


def verify_ordinary(key, message, sig):
    identifier, root = parse_key(key)
    tail = 8 + BODY
    require(len(sig) == tail + 4 + 32 * H, 'ordinary length')
    require(sig[4:8] == key[4:8] and sig[tail:tail+4] == key[:4], 'ordinary types')
    q = int.from_bytes(sig[:4], 'big')
    node = N + q
    value = recover_leaf(identifier, q, message, sig[8:tail])
    for offset in range(tail + 4, len(sig), 32):
        sibling = sig[offset:offset+32]
        left, right = (sibling, value) if node % 2 else (value, sibling)
        node //= 2
        value = parent(identifier, node, left, right)
    require(value == root, 'ordinary root mismatch')


def encode(tree, indices, fixtures):
    records = b''.join(u16(q) + fixtures[q][1] for q in indices)
    return MAGIC + u32(len(indices)) + records + b''.join(tree[n] for n in proof_nodes(indices))


def unpack(key, messages, wire):
    identifier, root = parse_key(key)
    require(len(wire) >= 8 and wire[:4] == MAGIC, 'bundle header')
    count = int.from_bytes(wire[4:8], 'big')
    end = 8 + count * (2 + BODY)
    require(1 <= count <= N and count == len(messages) and end <= len(wire), 'bundle count')
    indices, bodies = [], []
    for pos in range(8, end, BODY + 2):
        indices.append(int.from_bytes(wire[pos:pos+2], 'big'))
        bodies.append(wire[pos+2:pos+2+BODY])
    require(all(q < N for q in indices) and len(set(indices)) == count, 'invalid leaf indices')
    siblings = proof_nodes(indices)
    require(len(wire) == end + 32 * len(siblings), 'sibling length')
    nodes = {v: wire[end+32*i:end+32*(i+1)] for i, v in enumerate(siblings)}
    for q, message, body in zip(indices, messages, bodies):
        nodes[N + q] = recover_leaf(identifier, q, message, body)
    active = {N + q for q in indices}
    for _ in range(H):
        active = {v // 2 for v in active}
        for p in active:
            nodes[p] = parent(identifier, p, nodes[2*p], nodes[2*p+1])
    require(nodes[1] == root, 'compact root mismatch')
    ordinary = []
    for q, body in zip(indices, bodies):
        node = N + q
        path = []
        for _ in range(H):
            path.append(nodes[node ^ 1])
            node //= 2
        ordinary.append(u32(q) + key[4:8] + body + key[:4] + b''.join(path))
    return ordinary


def layout(k, scattered):
    if scattered:
        return [int(format(i, '010b')[::-1], 2) for i in range(k)]
    return list(range(k))


def size(indices, width):
    return 8 + width * len(indices) + 32 * len(proof_nodes(indices))


def prove(limit, every, best, width):
    levels = z3.IntVector('occupied', H + 1)
    constraints = [levels[H] == 1]
    for lower, upper in zip(levels, levels[1:]):
        constraints.extend([upper <= lower, lower <= 2 * upper])
    k = levels[0]
    siblings = sum(2 * upper - lower for lower, upper in zip(levels, levels[1:]))
    total = 8 + width * k + 32 * siblings
    checks = {}
    for name, clauses, expected in [
        ('larger_fits', [k > best, total <= limit], z3.unsat),
        ('guaranteed_batch_exceeds', [k <= every, total > limit], z3.unsat),
        ('best_fits', [k == best, total <= limit], z3.sat),
        ('next_can_exceed', [k == every + 1, total > limit], z3.sat),
    ]:
        solver = z3.Solver()
        solver.add(*constraints, *clauses)
        outcome = solver.check()
        require(outcome == expected, name)
        checks[name] = str(outcome)
    return checks


def limits(width, limit):
    # Above this record count the records alone exceed the budget.
    candidates = range(1, (limit - 8) // width + 1)
    best = max(k for k in candidates if size(layout(k, False), width) <= limit)
    every = max(k for k in candidates if size(layout(k, True), width) <= limit)
    return {'every': every, 'best': best, 'z3': prove(limit, every, best, width)}


def must_reject(key, messages, wire):
    try:
        unpack(key, messages, wire)
    except ValueError:
        return
    raise AssertionError('invalid bundle accepted')


def archive(report):
    before = DRAFT.read_bytes()
    a, b = report['compact']['50000'], report['compact']['51200']
    body = (MARK + '\n== LMS signatures under one typed enrollment\n\n'
            f"The enrollment supplies a 56-byte LMS public key. For its height-10 tree and width-8 LM-OTS profile, each bundle record carries a two-byte leaf index, the randomizer and all chain values. An eight-byte header gives the format and record count. The remaining words authenticate the selected leaves. Records follow payment order.\n\n"
            f"At 50,000 bytes, {a['every']} payments fit for every leaf selection and {a['best']} fit for the best selection. At 51,200 bytes the corresponding counts are {b['every']} and {b['best']}. For 44 adjacent leaves the tested encoding used {report['compact_44_adjacent_bytes']:,} bytes. The Turn 987 layout used 50,008 bytes. The decoder recovered the original LMS signatures and verified their paths to the enrolled root.\n\n"
            'These budgets cover the signature bundle. The enrolled public key, payment messages and Bitcoin transaction framing are external. Each leaf signs one distinct message. The council retains its rejection for wallets that can restore stale signing state.\n')
    if MARK.encode() in before:
        require(before.count(MARK.encode()) == 1 and body.encode() in before, 'existing archival entry differs')
        return 'matching entry present'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        tmp = Path(f.name)
    try:
        tmp.write_bytes(before + b'\n' + body.encode())
        with tempfile.TemporaryDirectory() as out:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(tmp), str(Path(out) / 'proof.pdf')], cwd=ROOT, check=True)
        require(DRAFT.read_bytes() == before, 'archival draft changed during build')
        os.replace(tmp, DRAFT)
    finally:
        tmp.unlink(missing_ok=True)
    return 'typeset and recorded'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    replay = ROOT / 'implementation/formal/release_ots_key_reference_scope_z3.py'
    proc = subprocess.run([sys.executable, str(replay)], cwd=ROOT, text=True, capture_output=True, check=True)
    scope = json.loads(proc.stdout)
    require(scope['admitted_key_counts_for_distinct_digests'] == [16] and scope['atomic_ledger_transition'] == 'proved', 'Sitoshi key-scope replay')
    widths = {'prior': BODY + 12, 'compact': BODY + 2}
    results = {name: {str(b): limits(width, b) for b in (50000, 51200)} for name, width in widths.items()}
    for b, every, best in [('50000', 39, 43), ('51200', 40, 45)]:
        row = results['prior'][b]
        require((row['every'], row['best']) == (every, best), 'Turn 987 capacity mismatch')
    require(size(layout(44, False), widths['prior']) == 50008, 'Turn 987 boundary size')
    tree = build_tree()
    key = u32(LMS) + u32(OTS) + I + tree[1]
    cases = {(44, False)}
    for row in results['compact'].values():
        for name, spread in [('best', False), ('every', True)]:
            cases.update([(row[name], spread), (row[name]+1, spread)])
    fixtures, rows = {}, {}
    for k, spread in sorted(cases):
        indices = layout(k, spread)
        for q in indices:
            if q not in fixtures:
                fixtures[q] = signed_fixture(tree, q)
        messages = [fixtures[q][0] for q in indices]
        wire = encode(tree, indices, fixtures)
        require(len(wire) == size(indices, widths['compact']), 'serializer size')
        restored = unpack(key, messages, wire)
        require(restored == [fixtures[q][2] for q in indices], 'ordinary byte recovery')
        for message, sig in zip(messages, restored):
            verify_ordinary(key, message, sig)
        label = str(k) + ('_spread' if spread else '_adjacent')
        rows[label] = {'bytes': len(wire), 'sha256': hashlib.sha256(wire).hexdigest()}
    messages = [fixtures[q][0] for q in (1, 0)]
    wire = encode(tree, [1, 0], fixtures)
    require(unpack(key, messages, wire) == [fixtures[q][2] for q in (1, 0)], 'payment order')
    second = 8 + widths['compact']
    must_reject(key, messages[::-1], wire)
    must_reject(key, messages, wire[:second] + wire[8:10] + wire[second+2:])
    must_reject(key, messages, wire[:8] + u16(N) + wire[10:])
    must_reject(key, messages, wire[:-1])
    must_reject(key, messages, wire + b'\x00')
    must_reject(u32(LMS + 1) + key[4:], messages, wire)
    must_reject(key[:4] + u32(OTS - 1) + key[8:], messages, wire)
    must_reject(key[:-1] + bytes([key[-1] ^ 1]), messages, wire)
    must_reject(key, messages, wire[:-1] + bytes([wire[-1] ^ 1]))
    report = dict(results, status='PASS', serializations=rows, compact_44_adjacent_bytes=rows['44_adjacent']['bytes'], distinct_signed_leaves=len(fixtures), enrolled_key_hex=key.hex(), sitoshi_key_scope=scope, negative_controls=9, scope='One pre-enrolled H10/W8 root. Distinct messages, fixed public test keys. Bundle bytes only. Ordinary and compact verification share the hash primitives. No independent implementation interoperability or wallet rollback test.')
    if args.archive:
        report['archive'] = archive(report)
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
