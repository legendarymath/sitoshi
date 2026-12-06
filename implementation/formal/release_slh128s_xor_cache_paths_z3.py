"""Verify a wallet-only encoding of the SLH-DSA-SHA2-128s top tree.

Run from the repository with Python, liboqs-python and Z3. Pass --archive
for a privately typeset update after the formal and native checks pass.
"""
import argparse
import hashlib
import json
import os
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
R65 = ROOT / 'implementation/formal/release_r65_mixed_row_work_bound_z3.py'
R65_SHA = '340a2347d5d8ac6a4ead079810a4ea3ef8bb18aa10536a8893c998d640ba16ec'
PUBLIC_SHA = 'a13db4e347aedf30a487bc180ec117407df5733371c7feb2a6686d872e473ef8'
BEGIN = '// BEGIN release_slh128s_xor_cache_paths_z3'
END = '// END release_slh128s_xor_cache_paths_z3'


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def xor(a, b):
    require(len(a) == len(b) == 16, 'wrong node width')
    return (int.from_bytes(a, 'big') ^ int.from_bytes(b, 'big')).to_bytes(16, 'big')


def formal_paths():
    # The domain-separated parent is uninterpreted. No injectivity axiom is needed.
    word = z3.BitVecSort(128)
    parent = z3.Function('parent', z3.IntSort(), z3.IntSort(), word, word, word)
    rows = [[z3.BitVec(f'subtree_{i}', 128) for i in range(16)]]
    for h in range(6, 10):
        row = rows[-1]
        rows.append([parent(h, i // 2, row[i], row[i + 1]) for i in range(0, len(row), 2)])
    for i in range(16):
        node = rows[0][i]
        pos = i
        different = []
        for level, row in enumerate(rows[:-1]):
            pair = pos & ~1
            sibling = node ^ (row[pair] ^ row[pair + 1])
            different.append(sibling != row[pos ^ 1])
            left, right = (sibling, node) if pos & 1 else (node, sibling)
            pos //= 2
            node = z3.simplify(parent(level + 6, pos, left, right))
        check = z3.Solver()
        check.add(z3.Or(*different, node != rows[-1][0]))
        require(check.check() == z3.unsat, f'upper path disagreement at {i}')
    # An omitted mask bit must permit disagreement even without a hash model.
    a, b = rows[0][:2]
    control = z3.Solver()
    control.add((a ^ ((a ^ b) ^ 1)) != b)
    require(control.check() == z3.sat, 'negative control')


class TopTree:
    def __init__(self, pk, sk):
        require(len(pk) == 32 and len(sk) == 64 and sk[32:] == pk, 'SLH key layout')
        self.sk_seed = sk[:16]
        self.root = pk[16:]
        self.prefix = hashlib.sha256(pk[:16] + bytes(48))

    def hashed(self, kind, keypair, height, index, payload):
        # SHA2 compressed address, top layer 6, tree address zero.
        address = b'\x06' + bytes(8) + bytes([kind])
        address += keypair.to_bytes(4, 'big') + height.to_bytes(4, 'big') + index.to_bytes(4, 'big')
        state = self.prefix.copy()
        state.update(address + payload)
        return state.digest()[:16]

    def leaf(self, index):
        endpoints = bytearray()
        for chain in range(35):
            value = self.hashed(5, index, chain, 0, self.sk_seed)
            for step in range(15):
                value = self.hashed(0, index, chain, step, value)
            endpoints.extend(value)
        return self.hashed(1, index, 0, 0, endpoints)

    def parent(self, height, index, left, right):
        return self.hashed(2, 0, height, index, left + right)

    def subtree(self, height, index):
        if height == 0:
            return self.leaf(index)
        return self.parent(height, index, self.subtree(height - 1, 2 * index), self.subtree(height - 1, 2 * index + 1))

    def levels(self, row, first_height):
        rows = [row]
        for height in range(first_height, 10):
            row = [self.parent(height, i // 2, row[i], row[i + 1]) for i in range(0, len(row), 2)]
            rows.append(row)
        return rows

    def climb(self, node, sibling, height, pos):
        left, right = (sibling, node) if pos & 1 else (node, sibling)
        return self.parent(height, pos // 2, left, right)


def auth_bytes(rows, pos):
    return b''.join(row[(pos >> level) ^ 1] for level, row in enumerate(rows[:-1]))


def mask_table(upper):
    return b''.join(xor(row[i], row[i + 1]) for row in upper[:-1] for i in range(0, len(row), 2))


def open_masks(tree, table, node, pos):
    require(len(table) == 240, 'mask cache length')
    offset = 0
    path = bytearray()
    for level, width in enumerate((8, 4, 2, 1)):
        slot = offset + pos // 2
        sibling = xor(node, table[16 * slot:16 * (slot + 1)])
        path.extend(sibling)
        node = tree.climb(node, sibling, 6 + level, pos)
        pos //= 2
        offset += width
    return bytes(path), node


def payment_path(tree, table, index, masked):
    # Deliberately recompute WOTS+ leaves from the test seed on every invocation.
    siblings = [tree.subtree(h, (index >> h) ^ 1) for h in range(5)]
    if masked:
        node = tree.leaf(index)
        for h, sibling in enumerate(siblings):
            node = tree.climb(node, sibling, h + 1, index >> h)
        upper, root = open_masks(tree, table, node, index >> 5)
    else:
        require(len(table) == 256, 'literal cache length')
        levels = tree.levels([table[i:i + 16] for i in range(0, 256, 16)], 6)
        upper, root = auth_bytes(levels, index >> 5), levels[-1][0]
    require(root == tree.root, 'cache path failed enrollment root check')
    return b''.join(siblings) + upper


def fault_panel(tree, table, upper):
    changed = []
    for slot in range(15):
        bad = bytearray(table)
        bad[16 * slot] ^= 1
        changed.append(bytes(bad))
    for pos, start in enumerate(upper[0]):
        path, root = open_masks(tree, table, start, pos)
        require(root == tree.root and path == auth_bytes(upper, pos), 'clean upper opening')
        used = {(pos >> 1), 8 + (pos >> 2), 12 + (pos >> 3), 14}
        for slot, bad in enumerate(changed):
            other_path, other_root = open_masks(tree, bad, start, pos)
            if slot in used:
                require(other_root != tree.root, 'damaged used mask passed')
            else:
                require((other_path, other_root) == (path, root), 'unused mask influenced opening')


def stock_panel():
    aliases = {'slhdsapuresha2128s', 'slhdsasha2128s'}
    names = [n for n in oqs.get_enabled_sig_mechanisms() if ''.join(c for c in n.lower() if c.isalnum()) in aliases]
    require(bool(names), 'stock pure SHA2-128s unavailable')
    samples = []
    for key in range(4):
        with oqs.Signature(names[0]) as signer:
            pk = signer.generate_keypair()
            tree = TopTree(pk, signer.export_secret_key())
            rows = tree.levels([tree.leaf(i) for i in range(512)], 1)
            require(rows[-1] == [tree.root], 'independent tree differs from stock public key')
            upper = rows[5:]
            literal, masks = b''.join(upper[0]), mask_table(upper)
            fault_panel(tree, masks, upper)
            indices = {}
            for i in range(512):
                full = auth_bytes(rows, i)
                partial, root = open_masks(tree, masks, rows[5][i >> 5], i >> 5)
                require(root == tree.root and full[80:] == partial, 'upper path differs from literal tree')
                indices[full] = i
            require(len(indices) == 512, 'ambiguous fixture path')
            for trial in range(4):
                msg = hashlib.sha256(f'Sitoshi cache replay {key}/{trial}'.encode()).digest()
                sig = signer.sign(msg)
                require(len(sig) == 7856 and signer.verify(msg, sig, pk), 'stock positive control')
                # The full authentication suffix identifies the stock signer's leaf in this test.
                index = indices[sig[-144:]]
                times = {}
                for masked in ((False, True) if (key + trial) % 2 == 0 else (True, False)):
                    table = masks if masked else literal
                    start = time.thread_time_ns()
                    path = payment_path(tree, table, index, masked)
                    times['mask_ns' if masked else 'literal_ns'] = time.thread_time_ns() - start
                    rebuilt = sig[:-144] + path
                    require(rebuilt == sig and signer.verify(msg, rebuilt, pk), 'stock payment disagrees')
                    require(not signer.verify(bytes([msg[0] ^ 1]) + msg[1:], rebuilt, pk), 'changed payment accepted')
                samples.append(dict(key=key, trial=trial, leaf=index, **times))
    ratio = statistics.median(s['mask_ns'] / s['literal_ns'] for s in samples)
    return {'mechanism': names[0], 'samples': samples, 'median_paired_mask_over_literal': ratio}


def archive(panel):
    ratio = panel['median_paired_mask_over_literal']
    section = f'''{BEGIN}
== A smaller public cache for SLH-DSA wallets
A wallet can store 15 sibling XOR values (240 bytes) for the upper four levels of the SHA2-128s top tree. Starting with its own 32-leaf subtree root, the wallet recovers one sibling at each level and checks the resulting root against its enrolled public key before using the path. A damaged entry outside this path can remain undetected until a payment uses it. The cache contains public data and can be regenerated from the signing seed.

Turn 1631 measured a median cached-to-direct path CPU ratio of 0.0614157 for the 256-byte native cache. The present paired test compares the two cache formats. The literal format regenerates 31 WOTS+ leaves. The XOR format regenerates 32. On 16 fresh payments across four keys, the median XOR-to-literal path CPU ratio was {ratio:.4f} in the independent Python implementation. Both paths include per-use root authentication. Full signing latency, storage reads and device RAM remain unmeasured.

Z3 proved exact upper-sibling and root reconstruction for all 16 subtree positions given a correctly generated table. The executable checked all 512 leaf positions per key, toggled a bit in each of the 15 entries for each subtree, and reproduced the stock 7,856-byte signatures byte for byte. The corruption checks are finite tests. Binding an opened path to an enrolled root relies on the SLH-DSA hash assumptions.

Stock SLH-DSA remains adopted. This wallet encoding changes no signature or consensus rule. As of Turn 1632 the next public release had one of five approvals, with the Annex P veto open. Turn 1630 excluded above-budget verification work in the three-row R6.5 model. Community pinning attribution and the T-005 shard 508 report remain separate review items.
{END}'''
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    require(text.count(BEGIN) == text.count(END) <= 1, 'ambiguous draft markers')
    if BEGIN in text:
        start = text.index(BEGIN)
        stop = text.index(END, start) + len(END)
        text = text[:start] + section + text[stop:]
    else:
        text = text.rstrip() + '\n\n' + section + '\n'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.slh-xor-', suffix='.typ', delete=False) as f:
        temp = Path(f.name)
    try:
        temp.write_bytes(text.encode('utf-8'))
        os.chmod(temp, DRAFT.stat().st_mode & 0o777)
        with tempfile.TemporaryDirectory() as work:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp), str(Path(work) / 'draft.pdf')], cwd=ROOT, check=True, timeout=120)
        require(DRAFT.read_bytes() == original, 'draft changed during typesetting')
        os.replace(temp, DRAFT)
    finally:
        temp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(digest(ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.8.pdf') == PUBLIC_SHA, 'published v0.8 digest')
    require(digest(R65) == R65_SHA, 'R6.5 replay source changed since Turn 1632')
    subprocess.run([sys.executable, str(R65)], cwd=ROOT, check=True, timeout=100)
    formal_paths()
    panel = stock_panel()
    if args.archive:
        archive(panel)
    print(json.dumps(dict(status='PASS', cpu=cpu, z3=z3.get_version_string(), literal_B=256, mask_B=240, clean_leaf_positions=2048, affected_faults_rejected=256, unaffected_faults_preserved=704, r65_sha256=R65_SHA, published_v08_sha256=PUBLIC_SHA, private_archive=args.archive, public_release=False, **panel), sort_keys=True))


if __name__ == '__main__':
    main()
