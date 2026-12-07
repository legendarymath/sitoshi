"""Rebuild SHA2-128s top authentication paths from a wallet's sibling-XOR cache.

Run with --archive to compile and update the research draft after all checks pass.
The cache format assumes the wallet already knows its public key and algorithm.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import statistics
import struct
import subprocess
import sys
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
N = 16
HEIGHT = 9
CUT = 4
COUNT = 1 << HEIGHT
REGION = 1 << CUT
SLOTS = COUNT // REGION - 1
TITLE = 'Recovering SLH-DSA-128s signing paths from sibling XORs'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def xor(left, right):
    return bytes(a ^ b for a, b in zip(left, right, strict=True))


def prove():
    left, right = z3.BitVecs('left right', 128)
    index = z3.Int('leaf_index')
    claims = [(left ^ (left ^ right)) == right, (right ^ (left ^ right)) == left]
    offset = 0
    for height in range(CUT, HEIGHT):
        width = COUNT >> (height + 1)
        child = index / (1 << height)
        slot = offset + child / 2
        claims.append(z3.Implies(z3.And(index >= 0, index < COUNT), z3.And(
            slot >= offset, slot < offset + width,
            child / 2 == index / (1 << (height + 1)),
            2 * (child / 2) + child % 2 == child)))
        offset += width
    require(offset == SLOTS, 'record layout')
    for claim in claims:
        solver = z3.Solver()
        solver.add(z3.Not(claim))
        require(solver.check() == z3.unsat, 'XOR identity or Merkle address')
    return len(claims)


class TopTree:
    def __init__(self, public_seed, secret_seed):
        self.prefix = hashlib.sha256(public_seed + bytes(64 - N))
        self.secret_seed = secret_seed

    def h(self, kind, first, second, third, data):
        # FIPS 205 compressed SHA-2 address, hypertree layer 6, tree address zero.
        digest = self.prefix.copy()
        digest.update(bytes([6]) + bytes(8) + bytes([kind]) + struct.pack('>III', first, second, third))
        digest.update(data)
        return digest.digest()[:N]

    def leaf(self, index):
        endpoints = bytearray()
        for chain in range(35):
            value = self.h(5, index, chain, 0, self.secret_seed)
            for step in range(15):
                value = self.h(0, index, chain, step, value)
            endpoints.extend(value)
        return self.h(1, index, 0, 0, endpoints)

    def parent(self, height, index, left, right):
        return self.h(2, 0, height, index, left + right)

    def join(self, height, index, value, sibling):
        left, right = (sibling, value) if index & 1 else (value, sibling)
        return self.parent(height + 1, index >> 1, left, right)


def reduce_level(tree, nodes, height, first=0):
    result = []
    for j in range(0, len(nodes), 2):
        left, right = nodes[j:j + 2]
        value = None if left is None or right is None else tree.parent(height + 1, (first + j) >> 1, left, right)
        result.append(value)
    return result


def make_tables(tree, root):
    levels = [[tree.leaf(i) for i in range(COUNT)]]
    for height in range(HEIGHT):
        levels.append(reduce_level(tree, levels[-1], height))
    require(levels[-1] == [root], 'independent tree differs from stock public key')
    pairs = []
    for nodes in levels[CUT:HEIGHT]:
        pairs.extend(xor(nodes[j], nodes[j + 1]) for j in range(0, len(nodes), 2))
    return levels, b''.join(levels[CUT]), b''.join(pairs)


def upper_xor(tree, root, table, index, value):
    if len(table) != SLOTS * N:
        raise ValueError('XOR cache length')
    siblings = []
    slots = []
    offset = 0
    for height in range(CUT, HEIGHT):
        slot = offset + (index >> 1)
        other = xor(value, table[N * slot:N * (slot + 1)])
        siblings.append(other)
        slots.append(slot)
        value = tree.join(height, index, value, other)
        index >>= 1
        offset += COUNT >> (height + 1)
    if value != root:
        raise ValueError('XOR path differs from wallet public root')
    return siblings, slots


def upper_literal(tree, root, table, index):
    if len(table) != (SLOTS + 1) * N:
        raise ValueError('literal cache length')
    nodes = [table[j:j + N] for j in range(0, len(table), N)]
    siblings = []
    for height in range(CUT, HEIGHT):
        siblings.append(nodes[index ^ 1])
        nodes = reduce_level(tree, nodes, height)
        index >>= 1
    if nodes != [root]:
        raise ValueError('literal cache differs from wallet public root')
    return siblings


def signer_path(tree, root, table, index, use_xor):
    first = index - index % REGION
    nodes = []
    generated = 0
    for pos in range(first, first + REGION):
        if pos == index and not use_xor:
            nodes.append(None)
        else:
            nodes.append(tree.leaf(pos))
            generated += 1
    siblings = []
    for height in range(CUT):
        siblings.append(nodes[((index - first) >> height) ^ 1])
        nodes = reduce_level(tree, nodes, height, first >> height)
    if use_xor:
        upper, _ = upper_xor(tree, root, table, index >> CUT, nodes[0])
    else:
        upper = upper_literal(tree, root, table, index >> CUT)
    return b''.join(siblings + upper), generated


def stock_position(public_key, message, signature):
    # Pure-mode, empty context. SHA2-128s H_msg allocates 21 bytes to FORS,
    # seven to the 54-bit tree address and two to the initial leaf index.
    randomizer = signature[:N]
    inner = hashlib.sha256(randomizer + public_key + b'\x00\x00' + message).digest()
    seed = randomizer + public_key[:N] + inner
    first_block = hashlib.sha256(seed + bytes(4)).digest()
    tree = int.from_bytes(first_block[21:28], 'big') & ((1 << 54) - 1)
    return tree >> 45


def check_corruption(tree, root, table, levels):
    tested = set()
    for region, value in enumerate(levels[CUT]):
        _, slots = upper_xor(tree, root, table, region, value)
        for slot in slots:
            damaged = bytearray(table)
            damaged[N * slot] ^= 1
            try:
                upper_xor(tree, root, damaged, region, value)
            except ValueError:
                tested.add((region, slot))
                continue
            raise RuntimeError('accepted a changed record on the accessed path')
    require({slot for _, slot in tested} == set(range(SLOTS)), 'mutation coverage')
    return len(tested)


def run_panel():
    mechanism = next(name for name in oqs.get_enabled_sig_mechanisms() if name.upper().replace('-', '_') == 'SLH_DSA_PURE_SHA2_128S')
    with oqs.Signature(mechanism) as signer:
        pk = signer.generate_keypair()
        sk = signer.export_secret_key()
        require(len(pk) == 32 and len(sk) == 64 and sk[32:] == pk, 'stock key format')
        root = pk[N:]
        tree = TopTree(pk[:N], sk[:N])
        levels, literal, parity = make_tables(tree, root)
        require((len(literal), len(parity)) == (512, 496), 'serialized cache lengths')
        for index in range(COUNT):
            expected = [levels[h][(index >> h) ^ 1] for h in range(HEIGHT)]
            region = index >> CUT
            upper, _ = upper_xor(tree, root, parity, region, levels[CUT][region])
            # Regenerate both lower paths from the secret for every position.
            # Timings below cover a separate stock-signature panel.
            for table, flag in ((literal, False), (parity, True)):
                path, count = signer_path(tree, root, table, index, flag)
                require(path == b''.join(expected) and count == 15 + int(flag), 'full position replay')
            require(upper == expected[CUT:], 'XOR lookup order')
        mutations = check_corruption(tree, root, parity, levels)
        rows = []
        for trial in range(8):
            message = b'Sitoshi upper path replay ' + bytes([trial])
            signature = signer.sign(message)
            require(len(signature) == 7856 and signer.verify(message, signature, pk), 'stock signing')
            index = stock_position(pk, message, signature)
            times = {}
            for flag in ((False, True) if trial % 2 == 0 else (True, False)):
                table = parity if flag else literal
                begin = time.thread_time_ns()
                path, count = signer_path(tree, root, table, index, flag)
                elapsed = time.thread_time_ns() - begin
                restored = signature[:-HEIGHT * N] + path
                require(count == 15 + int(flag), 'leaf count')
                require(restored == signature and signer.verify(message, restored, pk), 'stock interoperation')
                require(not signer.verify(message + b'!', restored, pk), 'message binding control')
                times['xor' if flag else 'literal'] = elapsed
            rows.append({'position': index, 'thread_ns': times})
    delta = statistics.median(row['thread_ns']['xor'] - row['thread_ns']['literal'] for row in rows)
    return {'algorithm': mechanism, 'positions': COUNT, 'stock_signatures': len(rows), 'literal_B': len(literal), 'xor_B': len(parity), 'on_path_corruptions_rejected': mutations, 'pairs': rows, 'median_paired_xor_minus_literal_ns': delta}


def verify_archive():
    release = ROOT / 'specs/releases'
    records = {}
    for line in (release / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        digest, name = line.split(maxsplit=1)
        name = Path(name.lstrip('*')).name
        require(name not in records, 'duplicate release entry')
        require(hashlib.sha256((release / name).read_bytes()).hexdigest() == digest.lower(), name)
        records[name] = digest.lower()
    require(set(records) == {f.name for f in release.glob('*.pdf')}, 'release manifest coverage')
    require(records.get('Sitoshi-PQ-BTC-v1.3.pdf') == V13, 'public v1.3 digest')
    return len(records)


def archive(panel):
    target = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = target.read_bytes()
    if ('= ' + TITLE).encode() in original:
        return 'existing verified panel retained'
    delta = panel['median_paired_xor_minus_literal_ns'] / 1e6
    section = f'''\n\n= {TITLE}\n\nThe wallet can store 31 sibling XORs in 496 bytes. For a selected signing position it generates all 16 WOTS+ leaves in the containing region, recovers its sibling at each of five heights, and checks the resulting root against its public key. The 512-byte literal table needs 15 regenerated leaves. Both sizes exclude the public key and assume a fixed table layout. A wallet discards a cache that fails authentication and can regenerate the path from its seed. Each XOR lookup authenticates the records on the selected path.\n\nBoth schedules reproduced the complete authentication path at all 512 positions. Eight stock liboqs signatures remained byte-identical and verified against their individual messages. Across eight alternating-order pairs on one pinned host thread, the median XOR-minus-literal CPU time for constructing and authenticating the top path was {delta:+.3f} ms. Full signing latency, physical wallet memory and flash writes remain unmeasured.\n\nSIT-BIP-0103 has a native individual-verification comparator. At 1,024 deposits T2769 measured 39.26 ms for individual libsecp256k1 verification and 122.90 ms for OpenSSL batch verification, each including one shared ML-DSA-44 check. T2771 separately reconstructed 16 stock SLH-DSA signatures from a 124,262-byte relay frame against 125,696 raw signature bytes. That fixture saved 1,434 relay bytes and zero transaction weight units.\n\nThe SIT-BIP-0002 R6.5 veto remains open. T2767 traced shard 128's reported 2,560,000 units to SHA-256 digest bits. The release gate still requires paired first-connection CPU measurements for the candidate and honest blocks from the same parent against the 1.20× ceiling.\n'''
    with tempfile.TemporaryDirectory() as outdir:
        with tempfile.NamedTemporaryFile(dir=target.parent, suffix='.typ', delete=False) as handle:
            temp = Path(handle.name)
        try:
            temp.write_bytes(original + section.encode())
            pdf = Path(outdir) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp), str(pdf)], cwd=ROOT, check=True)
            with pdf.open('rb') as output:
                require(output.read(5) == b'%PDF-', 'draft compile')
            require(target.read_bytes() == original, 'draft changed during compile')
            temp.chmod(target.stat().st_mode & 0o777)
            os.replace(temp, target)
        finally:
            temp.unlink(missing_ok=True)
    return 'compiled and archived'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    formal = prove()
    panel = run_panel()
    # Reuse the existing deterministic SIT-BIP-0501 arithmetic verifier.
    # The benchmarker's native CPU experiment need not be timed a second time.
    prior = ROOT / 'implementation/formal/redteam_bip84_paired_column_carries.py'
    replay = subprocess.run([sys.executable, str(prior)], cwd=ROOT, check=True, text=True, stdout=subprocess.PIPE)
    print(replay.stdout, end='')
    hashes = verify_archive()
    draft = archive(panel) if args.archive else 'verification only'
    print(json.dumps({'status': 'verified', 'pinned_cpu': cpu, 'z3_unsat': formal, 'signature_panel': panel, 'original_proposal_replay': prior.name, 'public_PDF_hashes_checked': hashes, 'public_v1_3_sha256': V13, 'draft': draft, 'scope': 'Optional wallet cache and top-path thread CPU. Public PDF publication is separately gated.'}))


if __name__ == '__main__':
    main()
