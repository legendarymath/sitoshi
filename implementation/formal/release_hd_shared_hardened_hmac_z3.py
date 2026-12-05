"""Count SHA-512 compressions for a batch of private hardened BIP-32 paths.

Run from any directory. Pass --record to typeset and update the archival draft.
All keys come from a fixed public test seed. No proof system is assumed.
"""
import argparse
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

from z3 import Ints, Solver, sat, unsat


ROOT = Path(__file__).resolve().parents[2]
MASK = (1 << 64) - 1
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SEED = bytes(range(64))
MASTER_KEY = b'Bitcoin seed'
MARK = '// release-hd-shared-hardened-hmac-v1'


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def constants():
    primes = []
    n = 2
    while len(primes) < 80:
        if all(n % p for p in primes if p * p <= n):
            primes.append(n)
        n += 1
    iv = tuple(math.isqrt(p << 128) & MASK for p in primes[:8])
    rounds = tuple(cube_root(p << 192) & MASK for p in primes)
    return iv, rounds


IV, ROUNDS = constants()


def rotate(x, n):
    return (x >> n) | ((x << (64 - n)) & MASK)


class Sha512Trace:
    def __init__(self):
        self.calls = 0

    def compress(self, state, block):
        assert len(block) == 128
        self.calls += 1
        w = [int.from_bytes(block[i:i + 8], 'big') for i in range(0, 128, 8)]
        for t in range(16, 80):
            x, y = w[t - 15], w[t - 2]
            s0 = rotate(x, 1) ^ rotate(x, 8) ^ (x >> 7)
            s1 = rotate(y, 19) ^ rotate(y, 61) ^ (y >> 6)
            w.append((w[t - 16] + s0 + w[t - 7] + s1) & MASK)
        a, b, c, d, e, f, g, h = state
        for k, word in zip(ROUNDS, w):
            choose = (e & f) ^ (~e & g)
            majority = (a & b) ^ (a & c) ^ (b & c)
            t1 = h + (rotate(e, 14) ^ rotate(e, 18) ^ rotate(e, 41)) + choose + k + word
            t2 = (rotate(a, 28) ^ rotate(a, 34) ^ rotate(a, 39)) + majority
            a, b, c, d, e, f, g, h = (t1 + t2) & MASK, a, b, c, (d + t1) & MASK, e, f, g
        return tuple((x + y) & MASK for x, y in zip(state, (a, b, c, d, e, f, g, h)))

    def pads(self, key):
        assert len(key) <= 128
        block = key.ljust(128, b'\x00')
        return tuple(self.compress(IV, bytes(x ^ pad for x in block)) for pad in (0x36, 0x5c))

    def finish(self, state, tail):
        assert len(tail) <= 111
        bit_length = 8 * (128 + len(tail))
        block = (tail + b'\x80').ljust(112, b'\x00') + bit_length.to_bytes(16, 'big')
        return b''.join(x.to_bytes(8, 'big') for x in self.compress(state, block))

    def mac(self, pads, msg):
        return self.finish(pads[1], self.finish(pads[0], msg))


def master(mac):
    scalar = int.from_bytes(mac[:32], 'big')
    assert 0 < scalar < ORDER
    return scalar, mac[32:]


def child_data(parent, i):
    assert 0 <= i < 2 ** 31
    return b'\x00' + parent[0].to_bytes(32, 'big') + (2 ** 31 + i).to_bytes(4, 'big')


def child(parent, mac):
    offset = int.from_bytes(mac[:32], 'big')
    value = (parent[0] + offset) % ORDER
    if offset >= ORDER or value == 0:
        raise ValueError('Invalid BIP-32 child in fixed fixture')
    return value, mac[32:]


def reference(path):
    node = master(hmac.digest(MASTER_KEY, SEED, 'sha512'))
    for i in path:
        node = child(node, hmac.digest(node[1], child_data(node, i), 'sha512'))
    return node


def run_schedule(edges, reuse):
    trace = Sha512Trace()
    # Both schedules start with the same two public master-key pad states.
    fixed = trace.pads(MASTER_KEY)
    start = trace.calls
    nodes = {(): master(trace.mac(fixed, SEED))}
    cache = {}
    for path in edges:
        prefix = path[:-1]
        parent = nodes[prefix]
        if reuse:
            if prefix not in cache:
                cache[prefix] = trace.pads(parent[1])
            pads = cache[prefix]
        else:
            pads = trace.pads(parent[1])
        nodes[path] = child(parent, trace.mac(pads, child_data(parent, path[-1])))
    return nodes, trace.calls - start


def fixture(paths):
    edges = sorted({p[:i] for p in paths for i in range(1, len(p) + 1)}, key=lambda p: (len(p), p))
    parents = {p[:-1] for p in edges}
    assert len(set(paths)) == len(paths) and set(paths).isdisjoint(parents)
    ordinary, full_count = run_schedule(edges, False)
    shared, shared_count = run_schedule(edges, True)
    assert ordinary == shared
    assert all(value == reference(path) for path, value in shared.items())
    assert full_count == 2 + 4 * len(edges)
    assert shared_count == 2 + 2 * len(parents) + 2 * len(edges)
    assert full_count - shared_count == 2 * (len(paths) - 1)
    receipt = hashlib.sha256()
    for path in sorted(paths):
        scalar, chain = shared[path]
        receipt.update(len(path).to_bytes(2, 'big'))
        for index in path:
            receipt.update(index.to_bytes(4, 'big'))
        receipt.update(scalar.to_bytes(32, 'big') + chain)
    return dict(leaves=len(paths), edges=len(edges), parents=len(parents), fresh=full_count,
                shared=shared_count, saved=full_count - shared_count, terminal_keys_sha256=receipt.hexdigest())


def tree_proof():
    e, p, leaves, d = Ints('edges parents leaves children')
    checks = {}

    def check(name, constraints, expected):
        solver = Solver()
        solver.add(*constraints)
        answer = solver.check()
        if answer != expected:
            raise AssertionError((name, str(answer), str(expected)))
        checks[name] = str(answer)

    # Grow any finite rooted tree by replacing a terminal node with d children.
    base = [e == 0, p == 0, leaves == 1]
    step = [p >= 0, leaves >= 1, e == p + leaves - 1, d >= 1]
    check('one_node_base', base + [e != p + leaves - 1], unsat)
    check('expand_one_leaf', step + [e + d != (p + 1) + (leaves - 1 + d) - 1], unsat)
    fresh = 2 + 4 * e
    shared = 2 + 2 * e + 2 * p
    check('compression_saving', step + [fresh - shared != 2 * (leaves - 1)], unsat)
    check('unary_path_saves_zero', step + [leaves == 1, p > 0, fresh == shared], sat)
    check('counting_an_internal_target_as_an_extra_leaf_fails', step + [p > 0, fresh - shared != 2 * leaves], sat)
    return checks


def replay_wire_counts():
    # Independently count the boundary of the selected leaves in an H10 tree.
    # Each compact record contains a u16 index, a 32-byte C and 34 chain words.
    expected = {(39, 'spread'): 49558, (40, 'spread'): 50776, (41, 'spread'): 51994,
                (44, 'adjacent'): 49568, (45, 'adjacent'): 50722, (46, 'adjacent'): 51812}
    output = {}
    for (count, layout), want in expected.items():
        selected = set(range(count))
        if layout == 'spread':
            selected = {int(format(i, '010b')[::-1], 2) for i in selected}
        siblings = 0
        for _ in range(10):
            siblings += sum((i ^ 1) not in selected for i in selected)
            selected = {i // 2 for i in selected}
        assert selected == {0}
        size = 8 + count * (2 + 32 + 34 * 32) + 32 * siblings
        assert size == want, (count, layout, size, want)
        output[f'{count}_{layout}'] = size
    return output


def original_scope_replay():
    path = ROOT / 'implementation/formal/release_ots_key_reference_scope_z3.py'
    output = subprocess.check_output([sys.executable, str(path)], cwd=ROOT, text=True, timeout=90)
    decoder = json.JSONDecoder()
    for pos, char in enumerate(output):
        if char != '{':
            continue
        try:
            row, _ = decoder.raw_decode(output[pos:])
        except ValueError:
            continue
        if isinstance(row, dict) and 'admitted_key_counts_for_distinct_digests' in row:
            assert row['admitted_key_counts_for_distinct_digests'] == [16]
            assert row['atomic_ledger_transition'] == 'proved' and row['cached_digest_control'] == 'passed'
            assert row['distinct_fixture_digests'] == row['inputs'] == 16
            return row
    raise ValueError('Missing structured key-scope receipt')


def record(rows):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = draft.read_bytes()
    lines = [MARK, '= Sharing SHA-512 work across hardened recovery paths', '',
             'A wallet can derive several terminal keys from one 64-byte test seed. Both schedules derive each distinct path prefix once. The first rebuilds the two HMAC pad states for every child. The second computes them once per parent and reuses them for its children. Both start with the two public pad states for the BIP-32 master key.', '',
             '#table(columns: 5, [Terminal paths], [Child edges], [Used parents], [Fresh compressions], [Shared compressions],']
    for row in rows.values():
        values = [row[k] for k in ('leaves', 'edges', 'parents', 'fresh', 'shared')]
        lines.append('  ' + ', '.join(f'[{v}]' for v in values) + ',')
    lines.extend([')', '', 'For a tree with $L$ terminal paths, the saving is $2 (L - 1)$ SHA-512 compressions. Expanding one terminal node into any positive number of children preserves the identity that child edges equal used parents plus terminal nodes minus one. Z3 checked the base case, expansion and resulting cost identity. Repeated recipients at the same path count once.', '',
                  'The fixtures cover private hardened derivation. Each node matched a separate standard-library HMAC derivation from the seed. A recovery proof must also bind each claimed path to its enrolled output and prove its private computations. These counts establish the SHA-512 work for the two schedules. Proof bytes, prover time and verifier time remain unmeasured.', '// end release-hd-shared-hardened-hmac-v1'])
    section = '\n'.join(lines).encode()
    if MARK.encode() in before:
        if section not in before:
            raise RuntimeError('Existing archival section differs from the verified text')
        candidate = before
    else:
        candidate = before.rstrip(b'\r\n') + b'\n\n' + section + b'\n'
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as src:
        name = Path(src.name)
        src.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(name), str(Path(tmp) / 'draft.pdf')], cwd=ROOT, check=True, timeout=180)
        if draft.read_bytes() != before:
            raise RuntimeError('The archival draft changed during typesetting. Retry against the current draft.')
        if candidate != before:
            os.chmod(name, stat.S_IMODE(draft.stat().st_mode))
            os.replace(name, draft)
    finally:
        name.unlink(missing_ok=True)
    return 'typeset and recorded'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    proofs = tree_proof()
    wire = replay_wire_counts()
    scope = original_scope_replay()
    fixtures = {'single': [(0, 0)], 'sixteen_siblings': [(0, i) for i in range(16)],
                'sixty_four_siblings': [(0, i) for i in range(64)],
                'eight_accounts': [(i // 8, i % 8) for i in range(64)],
                'sixty_four_accounts': [(i, 0) for i in range(64)],
                'unequal_depths': [(0,)] + [(1, i) for i in range(7)] + [(2, 0, i) for i in range(8)]}
    rows = {label: fixture(paths) for label, paths in fixtures.items()}
    archive = record(rows) if args.record else 'verification only'
    print(json.dumps(dict(status='PASS', fixtures=rows, z3=proofs, turn990_wire_bytes=wire,
                          sitoshi_key_scope=scope, archive=archive), sort_keys=True))


if __name__ == '__main__':
    main()
