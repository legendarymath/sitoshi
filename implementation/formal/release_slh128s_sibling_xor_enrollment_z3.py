"""Replay two wallet-local SLH-DSA-SHA2-128s enrollment records. Run from the repo root."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import oqs
import z3


N = 16
HEIGHT = 9
LEAVES = 1 << HEIGHT
FORMATS = {2: 0xa2, 3: 0xa3}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def xor(left, right):
    require(len(left) == len(right) == N, 'bad node width')
    return bytes(a ^ b for a, b in zip(left, right))


def address(kind, keypair=0, field1=0, field2=0):
    # Compressed SHA2 address for layer 6, tree 0, in SHA2-128s.
    return bytes([6]) + bytes(8) + bytes([kind]) + b''.join(x.to_bytes(4, 'big') for x in (keypair, field1, field2))


class TopTree:
    def __init__(self, sk_seed, pk_seed):
        self.sk_seed = sk_seed
        self.prefix = hashlib.sha256(pk_seed + bytes(64 - N))

    def digest(self, addr, payload):
        h = self.prefix.copy()
        h.update(addr)
        h.update(payload)
        return h.digest()[:N]

    def leaf(self, index):
        endpoints = bytearray()
        for chain in range(35):
            value = self.digest(address(5, index, chain, 0), self.sk_seed)
            for step in range(15):
                value = self.digest(address(0, index, chain, step), value)
            endpoints.extend(value)
        return self.digest(address(1, index), endpoints)

    def parent(self, height, index, left, right):
        return self.digest(address(2, 0, height, index), left + right)

    def enrollment_tree(self):
        levels = [[self.leaf(i) for i in range(LEAVES)]]
        for h in range(1, HEIGHT + 1):
            prev = levels[-1]
            levels.append([self.parent(h, i, prev[2*i], prev[2*i+1]) for i in range(len(prev)//2)])
        return levels


def layout(extra):
    # Begin with eight 64-leaf groups. Split the first `extra` groups in half.
    forks = []
    groups = []

    def visit(h, i):
        if h > 6 or (h == 6 and i < extra):
            forks.append((h, i))
            visit(h - 1, 2*i)
            visit(h - 1, 2*i + 1)
        else:
            groups.append((h, i))

    visit(HEIGHT, 0)
    return forks, groups


def enroll(levels, extra):
    forks, _ = layout(extra)
    pairs = [xor(levels[h-1][2*i], levels[h-1][2*i+1]) for h, i in forks]
    return bytes([FORMATS[extra]]) + b''.join(pairs)


def recover(tree, root, target, target_leaf, record, get_leaf):
    # The signer already has the target leaf. Only additional WOTS+ leaves are charged.
    if not 0 <= target < LEAVES or not record or record[0] not in FORMATS.values():
        raise ValueError('invalid cache header or target')
    extra = next(e for e, tag in FORMATS.items() if tag == record[0])
    forks, _ = layout(extra)
    if len(record) != 1 + N*len(forks):
        raise ValueError('invalid cache length')
    slots = {node: record[1+j*N:1+(j+1)*N] for j, node in enumerate(forks)}
    built = 0

    def subtree(h, i):
        nonlocal built
        if h == 0:
            built += 1
            return get_leaf(i)
        return tree.parent(h, i, subtree(h-1, 2*i), subtree(h-1, 2*i+1))

    current = target_leaf
    path = bytearray()
    for h in range(HEIGHT):
        index = target >> h
        parent = (h + 1, index >> 1)
        if parent in slots:
            sibling = xor(current, slots[parent])
        else:
            sibling = subtree(h, index ^ 1)
        path.extend(sibling)
        left, right = (sibling, current) if index & 1 else (current, sibling)
        current = tree.parent(*parent, left, right)
    if current != root:
        raise ValueError('reconstructed path failed enrolled public root check')
    return bytes(path), built


def reference_path(levels, target):
    return b''.join(levels[h][(target >> h) ^ 1] for h in range(HEIGHT))


def prove_costs(extra, counts):
    _, groups = layout(extra)
    target = z3.Int('target')
    pieces = []
    for h, i in groups:
        size = 1 << h
        inside = z3.And(target >= i*size, target < (i+1)*size)
        pieces.append((inside, size))
    cost = z3.Sum([z3.If(inside, size - 1, 0) for inside, size in pieces])
    membership = z3.Sum([z3.If(inside, 1, 0) for inside, _ in pieces])
    solver = z3.Solver()
    solver.add(target >= 0, target < LEAVES)
    solver.add(z3.Or(membership != 1, cost != z3.If(target < extra*64, 31, 63), cost > 63))
    require(solver.check() == z3.unsat, 'layout or cost counterexample')
    expected = [31 if i < extra*64 else 63 for i in range(LEAVES)]
    require(counts == expected, 'executed per-position costs differ from solver model')
    mean = {2: 55, 3: 51}[extra]
    require(sum(counts) == LEAVES*mean and max(counts) == 63, 'cost aggregate differs')
    return {'record_B': 1 + N*(len(groups)-1), 'positions': len(counts), 'max_leaves': max(counts), 'uniform_mean_leaves': mean}


def must_reject(operation):
    try:
        operation()
    except ValueError:
        return
    raise RuntimeError('corrupt cache produced an accepted path')


def replay_key(sig, key_number):
    pk = sig.generate_keypair()
    secret = sig.export_secret_key()
    require(len(pk) == 32 and len(secret) == 64 and secret[32:] == pk, 'stock key layout differs')
    tree = TopTree(secret[:N], pk[:N])
    levels = tree.enrollment_tree()
    root = pk[N:]
    require(levels[-1] == [root], 'independent SHA2 top tree differs from stock public root')
    # The path lookup supplies the fixture position only. Recovery receives an index,
    # its target leaf and the encoded record. It never receives the lookup table.
    paths = {reference_path(levels, t): t for t in range(LEAVES)}
    require(len(paths) == LEAVES, 'ambiguous test-fixture position')
    records = {extra: enroll(levels, extra) for extra in FORMATS}
    costs = {}
    for extra, record in records.items():
        counts = []
        for t in range(LEAVES):
            path, built = recover(tree, root, t, levels[0][t], record, levels[0].__getitem__)
            require(path == reference_path(levels, t), 'exhaustive top path differs')
            counts.append(built)
        costs[extra] = prove_costs(extra, counts)
        require(len(record) == costs[extra]['record_B'], 'record serialization differs')
        # Preorder puts the root parity first. Every target consumes that entry.
        changed = bytearray(record)
        changed[1] ^= 1
        for bad in (record[:-1], bytes(changed), b'\x00' + record[1:]):
            must_reject(lambda: recover(tree, root, 0, levels[0][0], bad, levels[0].__getitem__))
    for sample in range(4):
        msg = hashlib.sha256(f'Sitoshi SLH enrollment {key_number}/{sample}'.encode()).digest()
        stock = sig.sign(msg)
        require(len(stock) == 7856 and sig.verify(msg, stock, pk), 'stock signature replay failed')
        original = stock[-HEIGHT*N:]
        require(original in paths, 'stock top path absent from independent tree')
        t = paths[original]
        target_leaf = tree.leaf(t)
        for extra, record in records.items():
            # Regenerate each required sibling leaf from the seed on the fresh-payment panel.
            path, built = recover(tree, root, t, target_leaf, record, tree.leaf)
            restored = stock[:-HEIGHT*N] + path
            require(built == (31 if t < extra*64 else 63), 'seeded leaf count differs')
            require(restored == stock and sig.verify(msg, restored, pk), 'stock path replacement failed')
            require(not sig.verify(msg + b'!', restored, pk), 'changed payment verified')
    return costs


def archive(receipt):
    source = Path('specs/drafts/SIT-BIP-0001.typ')
    original = source.read_bytes()
    marker = '// release-editor-slh128s-sibling-xor-enrollment-v1'
    if marker.encode() in original:
        return 'already present'
    small, large = receipt['formats'][2], receipt['formats'][3]
    text = f'''\n\n{marker}
== SLH-DSA wallet recovery with paired subtree roots

Turn 2594 stored ten public subtree roots in a 161-byte enrollment record. Across the 512 top-tree positions, the signer built at most 63 additional WOTS+ leaves, with a uniform mean of 55. The signer already has the target leaf in this accounting.

A wallet can store the bytewise XOR of the two child roots at each fork above its cached groups. After computing the root on its payment path, it recovers the sibling by XOR and checks the completed path against the enrolled public root. A 1-byte format tag fixes the partition and the preorder of the stored values.

In the ten-group layout, nine paired values occupy {small['record_B']} bytes including the tag. The measured maximum was {small['max_leaves']} additional leaves and the uniform mean was {small['uniform_mean_leaves']}. Splitting one more 64-leaf group uses {large['record_B']} bytes, keeps the same maximum, and lowers the uniform mean to {large['uniform_mean_leaves']}. The replay matched every path on two independently generated stock keys. On eight fresh stock signatures it regenerated sibling leaves from the seed and reproduced the signed bytes with each format. The uniform mean gives every position equal weight. Device latency and complete signing time remain unmeasured for these formats.

Turn 2593 measured the separate effect of streaming a 7,856-byte signature through a 256-byte output buffer. Maximum observed Linux signing-thread stack use fell from 16,744 to 9,144 bytes across four paired payments. These host measurements exclude heap use and device I/O. Physical verifier pricing under SIT-BIP-0002 R6.5 remains open.
'''
    with tempfile.TemporaryDirectory() as scratch:
        with tempfile.NamedTemporaryFile(dir=source.parent, suffix='.typ', delete=False) as staged:
            candidate = Path(staged.name)
        try:
            candidate.write_bytes(original + text.encode('utf-8'))
            subprocess.run(['typst', 'compile', '--root', '.', str(candidate), str(Path(scratch)/'draft-check.pdf')], check=True)
            require(source.read_bytes() == original, 'archival draft changed during preview compilation')
            shutil.copymode(source, candidate)
            os.replace(candidate, source)
        finally:
            candidate.unlink(missing_ok=True)
    return 'appended and preview compiled'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    left, right = z3.BitVecs('left right', 128)
    solver = z3.Solver()
    solver.add(z3.Or((left ^ (left ^ right)) != right, (right ^ (left ^ right)) != left))
    require(solver.check() == z3.unsat, 'sibling reconstruction counterexample')
    supported = oqs.get_enabled_sig_mechanisms()
    alg = next((a for a in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s') if a in supported), None)
    require(alg is not None, 'stock pure SHA2-128s mechanism unavailable')
    reports = []
    for k in range(2):
        with oqs.Signature(alg) as sig:
            reports.append(replay_key(sig, k))
    require(reports[0] == reports[1], 'key-dependent layout costs')
    receipt = {'status': 'passed', 'algorithm': alg, 'formats': reports[0], 'keys': 2, 'fresh_stock_signatures': 8, 'stock_path_replacements': 16, 'z3_xor_counterexample': 'unsat', 'z3_cost_counterexamples': 'unsat', 'scope': 'Wallet-local auxiliary top-path data. Exhaustive paths use precomputed leaf values. The stock-payment panel regenerates required sibling leaves from the seed. No latency or consensus-weight measurement.'}
    if args.update_draft:
        receipt['archival_draft'] = archive(receipt)
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()
