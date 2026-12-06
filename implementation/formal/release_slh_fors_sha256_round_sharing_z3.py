"""Check SHA-256 round sharing for FIPS 205 SHA2-128s FORS authentication.

Run from any directory with the council Python environment. The measured unit is
an evaluated SHA-256 round in the 182 leaf and parent hashes of one signature.
The seed preparation, message hash, FORS roots hash and hypertree are outside
that count. No proof-system constraint count or timing is inferred from it.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
R83 = ROOT / 'specs/drafts/sit_bip_0413_r8_3_atomic_set_reservation.py'
MASK = (1 << 32) - 1
IV = tuple(int(x, 16) for x in '6a09e667 bb67ae85 3c6ef372 a54ff53a 510e527f 9b05688c 1f83d9ab 5be0cd19'.split())
K = tuple(int(x, 16) for x in '''428a2f98 71374491 b5c0fbcf e9b5dba5 3956c25b 59f111f1 923f82a4 ab1c5ed5
 d807aa98 12835b01 243185be 550c7dc3 72be5d74 80deb1fe 9bdc06a7 c19bf174
 e49b69c1 efbe4786 0fc19dc6 240ca1cc 2de92c6f 4a7484aa 5cb0a9dc 76f988da
 983e5152 a831c66d b00327c8 bf597fc7 c6e00bf3 d5a79147 06ca6351 14292967
 27b70a85 2e1b2138 4d2c6dfc 53380d13 650a7354 766a0abb 81c2c92e 92722c85
 a2bfe8a1 a81a664b c24b8b70 c76c51a3 d192e819 d6990624 f40e3585 106aa070
 19a4c116 1e376c08 2748774c 34b0bcb5 391c0cb3 4ed8aa4a 5b9cca4f 682e6ff3
 748f82ee 78a5636f 84c87814 8cc70208 90befffa a4506ceb bef9a3f7 c67178f2'''.split())


def require(test, message):
    if not test:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def rotate(x, n):
    return ((x >> n) | (x << (32 - n))) & MASK


def schedule(block):
    words = list(struct.unpack('>16I', block))
    for t in range(16, 64):
        x, y = words[t - 15], words[t - 2]
        s0 = rotate(x, 7) ^ rotate(x, 18) ^ (x >> 3)
        s1 = rotate(y, 17) ^ rotate(y, 19) ^ (y >> 10)
        words.append((words[t - 16] + s0 + words[t - 7] + s1) & MASK)
    return words


def rounds(state, words, start, stop):
    a, b, c, d, e, f, g, h = state
    for i in range(start, stop):
        s1 = rotate(e, 6) ^ rotate(e, 11) ^ rotate(e, 25)
        t1 = h + s1 + ((e & f) ^ (~e & g)) + K[i] + words[i]
        s0 = rotate(a, 2) ^ rotate(a, 13) ^ rotate(a, 22)
        t2 = s0 + ((a & b) ^ (a & c) ^ (b & c))
        a, b, c, d, e, f, g, h = (t1 + t2) & MASK, a, b, c, (d + t1) & MASK, e, f, g
    return a, b, c, d, e, f, g, h


def feed(initial, final):
    return tuple((a + b) & MASK for a, b in zip(initial, final))


def address(layer, tree, kind, keypair, height_or_chain, index_or_step):
    return struct.pack('>BQBIII', layer, tree, kind, keypair, height_or_chain, index_or_step)


class ForsNodes:
    def __init__(self, seed):
        self.seed_block = seed + bytes(48)
        self.initial = feed(IV, rounds(IV, schedule(self.seed_block), 0, 64))
        self.prefix = None
        self.four = None
        self.five = {}
        self.evaluated = 0
        self.calls = 0

    def node(self, addr, payload):
        require(len(addr) == 22 and len(payload) in (16, 32), 'unexpected node layout')
        tail = addr + payload
        block = tail + b'\x80' + bytes(55 - len(tail)) + struct.pack('>Q', (64 + len(tail)) * 8)
        words = schedule(block)
        prefix = tuple(words[:4])
        if self.prefix is None:
            self.prefix = prefix
            self.four = rounds(self.initial, words, 0, 4)
            self.evaluated += 4
        require(prefix == self.prefix, 'FORS context changed inside a signature')
        if words[4] not in self.five:
            self.five[words[4]] = rounds(self.four, words, 4, 5)
            self.evaluated += 1
        final = rounds(self.five[words[4]], words, 5, 64)
        self.evaluated += 59
        self.calls += 1
        result = struct.pack('>8I', *feed(self.initial, final))[:16]
        require(result == sha(self.seed_block + tail)[:16], 'intermediate node disagrees with hashlib')
        return result


def symbolic_address_check():
    tree = z3.BitVec('tree', 64)
    key = z3.BitVec('key', 32)
    h, j, g, k = z3.BitVecs('height index other_height other_index', 32)
    def addr(height, index):
        return z3.Concat(z3.BitVecVal(0, 8), tree, z3.BitVecVal(3, 8), key, height, index)
    def check(label, constraints, expected):
        solver = z3.Solver()
        solver.add(*constraints)
        answer = solver.check()
        require(answer == expected, f'{label}: {answer}')
        return str(answer)
    a, b = addr(h, j), addr(g, k)
    legal = [z3.ULE(h, 12), z3.ULE(g, 12), z3.ULT(j, 14 * 4096), z3.ULT(k, 14 * 4096)]
    first_four_change = z3.Extract(175, 48, a) != z3.Extract(175, 48, b)
    fifth_change = z3.Extract(47, 16, a) != z3.Extract(47, 16, b)
    return {
        'first_four_words_differ_inside_context': check('context words', legal + [first_four_change], z3.unsat),
        'fifth_word_differs_at_same_height': check('height word', legal + [h == g, fifth_change], z3.unsat),
        'different_height_control': check('height control', legal + [h == 0, g == 1, j == k, fifth_change], z3.sat),
        'out_of_range_index_control': check('index control', [h == g, j == 0, k == 65536, fifth_change], z3.sat),
    }


def reconstruct(pk, msg, sig):
    require(len(pk) == 32 and len(sig) == 7856, 'wrong SHA2-128s parameters')
    seed, expected_root = pk[:16], pk[16:]
    nodes = ForsNodes(seed)
    def thash(addr, data):
        return sha(nodes.seed_block + addr + data)[:16]
    randomizer = sig[:16]
    inner = sha(randomizer + pk + b'\x00\x00' + msg)
    digest = sha(randomizer + seed + inner + bytes(4))[:30]
    digits = int.from_bytes(digest[:21], 'big')
    tree = int.from_bytes(digest[21:28], 'big') & ((1 << 54) - 1)
    leaf = int.from_bytes(digest[28:], 'big') & 511
    cursor = 16
    def take():
        nonlocal cursor
        value = sig[cursor:cursor + 16]
        require(len(value) == 16, 'short signature')
        cursor += 16
        return value
    roots = []
    for i in range(14):
        index = (i << 12) | ((digits >> (12 * (13 - i))) & 4095)
        node = nodes.node(address(0, tree, 3, leaf, 0, index), take())
        for height in range(1, 13):
            sibling = take()
            children = sibling + node if index & 1 else node + sibling
            index >>= 1
            node = nodes.node(address(0, tree, 3, leaf, height, index), children)
        roots.append(node)
    root = thash(address(0, tree, 4, leaf, 0, 0), b''.join(roots))
    for layer in range(7):
        steps = [int(ch, 16) for ch in root.hex()]
        checksum = sum(15 - x for x in steps)
        steps.extend([(checksum >> 8) & 15, (checksum >> 4) & 15, checksum & 15])
        endpoints = []
        for chain, first in enumerate(steps):
            value = take()
            for step in range(first, 15):
                value = thash(address(layer, tree, 0, leaf, chain, step), value)
            endpoints.append(value)
        root = thash(address(layer, tree, 1, leaf, 0, 0), b''.join(endpoints))
        index = leaf
        for height in range(1, 10):
            sibling = take()
            children = sibling + root if index & 1 else root + sibling
            index >>= 1
            root = thash(address(layer, tree, 2, 0, height, index), children)
        leaf, tree = tree & 511, tree >> 9
    require(cursor == len(sig) and root == expected_root, 'signature did not reach the public root')
    require(nodes.calls == 182 and len(nodes.five) == 13, 'unexpected FORS node classes')
    require(nodes.evaluated == 4 + 13 + nodes.calls * 59, 'round accounting mismatch')
    return {'node_hashes': nodes.calls, 'ordinary_rounds': 64 * nodes.calls, 'shared_rounds': nodes.evaluated}


def signature_panel():
    names = oqs.get_enabled_sig_mechanisms()
    accepted = {'slhdsapuresha2128s', 'slhdsasha2128s'}
    name = next((n for n in names if ''.join(c for c in n.lower() if c.isalnum()) in accepted), None)
    require(name is not None, 'pure FIPS 205 SHA2-128s unavailable')
    keys, counts = set(), []
    for i in range(4):
        msg = sha(b'Sitoshi/FORS/round-sharing/v1' + bytes([i]))
        with oqs.Signature(name) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
            require(signer.verify(msg, sig, pk), 'liboqs rejected fixture')
            require(not signer.verify(msg + b'!', sig, pk), 'changed-message control passed')
        keys.add(bytes(pk))
        counts.append(reconstruct(pk, msg, sig))
    require(len(keys) == 4 and all(x == counts[0] for x in counts), 'fixture panel mismatch')
    return {'algorithm': name, 'independent_keys': len(keys), **counts[0]}


def replay_r83():
    proc = subprocess.run([sys.executable, str(R83)], cwd=ROOT, text=True, capture_output=True)
    require(proc.returncode == 0, 'R8.3 replay failed: ' + (proc.stderr + proc.stdout)[-1500:])
    line = next((s for s in proc.stdout.splitlines() if s.startswith('PASS: R8.3')), '')
    for expected in ('0 double-signs', '0 deadlocks', '4/4 scenarios', '3/3 ablations sat', '60766 states'):
        require(expected in line, 'R8.3 replay failed to confirm ' + expected)
    return {'source_sha256': sha(R83.read_bytes()).hex(), 'result': line}


def update_archive(panel):
    before = ARCHIVE.read_bytes()
    marker = '// release-slh-fors-sha256-round-sharing-v1'
    ordinary, shared = panel['ordinary_rounds'], panel['shared_rounds']
    section = f'''{marker}
== Reusing SHA-256 rounds in the SLH-DSA forest

In each of four independently keyed SHA2-128s signatures, the verifier hashed 14 secret leaves and 168 parents. The 182 calls start from the same public-seed chaining state. Their first four SHA-256 words agree. The fifth word depends only on tree height over the permitted index range. Evaluating four rounds once per signature and one more round once per height reduced the counted rounds from {ordinary:,} to {shared:,}, saving {ordinary-shared:,} per signature. Every node matched an independent SHA-256 implementation. Each reconstructed signature reached its original public root through all seven hypertree layers.

These counts cover the FORS leaf and parent compressions. They exclude message expansion, seed preparation, the hash combining the 14 roots and the hypertree. A circuit must bind each reused state to its public seed and address context. Constraint counts, integrated proof bytes and one-core verifier time remain open. Turn 1364 left 847 bytes for all other proof data when a 1,024-input batch publishes its randomizers and two 16-byte fields per input.

=== Wallet and consensus evidence

The SIT-BIP-0413 R8.3 replay explored 60,766 model states. The atomic reservation rule produced zero double-signs and zero deadlocks in the four tested scenarios. All three weakened-rule controls admitted a counterexample. This result assumes the modeled journal and restore rules.

Turn 1363 measured a median signing-thread CPU time of 3,911,667 ns for portable padded Falcon at a 48 KiB stack limit. The default backend faulted at that limit on both attempts and signed at 64 KiB with a median of 212,318 ns. These are host thread-stack limits. Whole-device RAM and physical leakage remain open.

SIT-BIP-0002 retains the R6.20 carrier. Turn 1358 used the 494-spend SLH-DSA reference block and found no over-budget mixture under the four measured x86 OpenSSL profiles or their per-algorithm maximum ratios. Consumer-CPU replication and independent Red-Team clearance remain open.
'''
    addition = section.encode('utf-8')
    if marker.encode() in before:
        require(addition in before.replace(b'\r\n', b'\n'), 'existing section differs from replay')
        return 'matched existing section'
    with tempfile.TemporaryDirectory(dir=ARCHIVE.parent) as td:
        candidate = Path(td) / 'candidate.typ'
        # Place the source beside the archive so all relative asset paths resolve identically.
        with tempfile.NamedTemporaryFile(dir=ARCHIVE.parent, suffix='.typ', delete=False) as f:
            sibling = Path(f.name)
        try:
            sibling.write_bytes(before + b'\n\n' + addition)
            output = candidate.with_suffix('.pdf')
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(sibling), str(output)], cwd=ROOT, check=True)
            with output.open('rb') as f:
                require(f.read(5) == b'%PDF-', 'private compile produced no PDF')
            require(ARCHIVE.read_bytes() == before, 'archive changed during verification')
            shutil.copymode(ARCHIVE, sibling)
            os.replace(sibling, ARCHIVE)
        finally:
            sibling.unlink(missing_ok=True)
    return 'updated after private compile'


def main():
    require(sha(PUBLIC.read_bytes()).hex() == PUBLIC_SHA, 'public v0.7 digest mismatch')
    symbolic = symbolic_address_check()
    panel = signature_panel()
    replay = replay_r83()
    archive = update_archive(panel)
    print(json.dumps({'status': 'PASS', 'scope': 'FORS leaf and parent SHA-256 round evaluations per signature', 'panel': panel, 'address_proof': symbolic, 'z3_version': z3.get_version_string(), 'R83_replay': replay, 'archive': archive, 'public_v07_sha256': PUBLIC_SHA}, sort_keys=True))


if __name__ == '__main__':
    main()
