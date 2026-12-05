"""Measure a candidate SR-1 opening codec. Run from the repository with Python 3.

Each of three parties has the same ordered binary tree over repetitions. A
verifier receives one seed for a wholly opened subtree, one commitment hash
for a wholly hidden subtree, and descends into mixed subtrees. The challenge
hides one party per repetition. Leaf payloads here are deterministic test
views. This checks transport, not the MPC relation or Fiat-Shamir soundness.
"""
import hashlib
import itertools
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
ROUNDS = 383
WORD = 32
CAP = 29999
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
REPLAYS = {
    'release_slh128s_complete_fors_floor_z3.py': 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186',
    'release_fe1_reference_prefix_induction_z3.py': 'd04ea8f681fd715aca99c8e1dc15fe19e25fa5be7b926154b6bbdc32dbd8ba98',
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def h(tag, *pieces):
    return hashlib.sha256(b'Sitoshi/SR1/forest-test/v1\0' + tag + b'\0' + b''.join(pieces)).digest()


def split(lo, hi):
    # Build adjacent pairs first. The rightmost incomplete tree needs no padding.
    return lo + (1 << ((hi - lo - 1).bit_length() - 1))


def build_subtree(party, lo, hi, seed, nodes=None, opened=None):
    address = struct.pack('>BHH', party, lo, hi)
    if hi - lo == 1:
        payload = h(b'test-view', address, seed)
        root = h(b'leaf', address, seed, payload)
        if opened is not None:
            opened[party, lo] = seed
    else:
        mid = split(lo, hi)
        left = build_subtree(party, lo, mid, h(b'left', address, seed), nodes, opened)
        right = build_subtree(party, mid, hi, h(b'right', address, seed), nodes, opened)
        root = h(b'node', address, left, right)
    if nodes is not None:
        nodes[party, lo, hi] = (seed, root)
    return root


def fixture(index):
    nodes = {}
    roots = []
    for party in range(3):
        seed = h(b'public-test-seed', struct.pack('>IB', index, party))
        roots.append(build_subtree(party, 0, ROUNDS, seed, nodes))
    return nodes, h(b'forest', *roots)


def challenge(root):
    trits = []
    for counter in itertools.count():
        block = h(b'challenge', root, struct.pack('>I', counter))
        trits.extend(byte % 3 for byte in block if byte < 255)
        if len(trits) >= ROUNDS:
            return trits[:ROUNDS]


def encode(nodes, root, choices):
    parts = [root]

    def emit(party, lo, hi):
        hidden = choices[lo:hi].count(party)
        if hidden in (0, hi - lo):
            seed, commitment = nodes[party, lo, hi]
            parts.append(commitment if hidden else seed)
            return
        mid = split(lo, hi)
        emit(party, lo, mid)
        emit(party, mid, hi)

    for party in range(3):
        emit(party, 0, len(choices))
    return b''.join(parts)


def decode(packet, fixed_choices=None):
    # The normal path derives its own challenge. Fixed choices are used only
    # for a structural sizing control, independent of hash reachability.
    if len(packet) < WORD:
        raise ValueError('truncated root')
    root = packet[:WORD]
    choices = challenge(root) if fixed_choices is None else fixed_choices
    offset = WORD
    opened = {}

    def read(party, lo, hi):
        nonlocal offset
        selected = choices[lo:hi]
        all_hidden = all(c == party for c in selected)
        all_open = all(c != party for c in selected)
        if all_hidden or all_open:
            word = packet[offset:offset + WORD]
            if len(word) != WORD:
                raise ValueError('truncated opening')
            offset += WORD
            if all_hidden:
                return word
            return build_subtree(party, lo, hi, word, opened=opened)
        mid = split(lo, hi)
        return h(b'node', struct.pack('>BHH', party, lo, hi), read(party, lo, mid), read(party, mid, hi))

    roots = [read(p, 0, len(choices)) for p in range(3)]
    require(offset == len(packet), 'trailing opening data')
    require(h(b'forest', *roots) == root, 'commitment mismatch')
    return opened


def flat_packet(nodes, root, choices):
    return root + b''.join(nodes[p, i, i + 1][int(p == hidden)] for i, hidden in enumerate(choices) for p in range(3))


def count_words(choices):
    # Splitting one mixed node increases the number of frontier words by one.
    def mixed(lo, hi):
        if hi - lo == 1:
            return 0
        colors = len(set(choices[lo:hi]))
        mid = split(lo, hi)
        return (colors if colors > 1 else 0) + mixed(lo, mid) + mixed(mid, hi)
    return 3 + mixed(0, len(choices))


def proof():
    # Every ordered full binary tree has r-1 internal nodes. A two-leaf
    # interval mixes at most two party trees. A larger interval mixes at most
    # three. Cycling 0,1,2 in leaf order realizes both maxima simultaneously
    # on every interval of any common tree. Two-leaf intervals are disjoint.
    for n in range(1, 8):
        measured = max(count_words(x) for x in itertools.product(range(3), repeat=n))
        require(measured == 3 * n - n // 2, 'small exhaustive maximum')
    a, b = z3.Ints('hidden_left hidden_right')
    solver = z3.Solver()
    pair_mixed = z3.Sum([z3.If(z3.Xor(a == p, b == p), 1, 0) for p in range(3)])
    solver.add(a >= 0, a < 3, b >= 0, b < 3, pair_mixed != z3.If(a == b, 0, 2))
    require(solver.check() == z3.unsat, 'two-leaf accounting')
    pairs = z3.Int('disjoint_two_leaf_intervals')
    words = 3 + 2 * pairs + 3 * (ROUNDS - 1 - pairs)
    size = WORD * (1 + words)
    solver = z3.Solver()
    solver.add(pairs >= 0, 2 * pairs <= ROUNDS)
    best = WORD * (1 + 3 * ROUNDS - ROUNDS // 2)
    for claim in (size < best, size <= CAP):
        solver.push()
        solver.add(claim)
        require(solver.check() == z3.unsat, 'tree shape lower bound')
        solver.pop()
    solver.add(pairs == ROUNDS // 2, size == best)
    require(solver.check() == z3.sat, 'arithmetic boundary')
    return best


def measure(best):
    lengths = []
    for index in range(12):
        nodes, root = fixture(index)
        challenges = challenge(root)
        packet = encode(nodes, root, challenges)
        expected = {(p, i): nodes[p, i, i + 1][0] for i, hidden in enumerate(challenges) for p in range(3) if p != hidden}
        require(decode(packet) == expected, 'wrong opened seed set')
        require(len(packet) == WORD * (1 + count_words(challenges)) <= best, 'frontier count')
        flat = len(flat_packet(nodes, root, challenges))
        require(flat == WORD * (1 + 3 * ROUNDS), 'flat serialization')
        for damaged in (packet[:-1], packet + bytes(1), packet[:-1] + bytes([packet[-1] ^ 1])):
            try:
                decode(damaged)
            except ValueError:
                continue
            raise ValueError('damaged packet accepted')
        lengths.append(len(packet))
    cycle = [i % 3 for i in range(ROUNDS)]
    worst = encode(nodes, root, cycle)
    expected = {(p, i): nodes[p, i, i + 1][0] for i, hidden in enumerate(cycle) for p in range(3) if p != hidden}
    require(len(worst) == best and decode(worst, cycle) == expected, 'cyclic sizing witness')
    return {'flat_bytes': flat, 'derived_challenge_bytes': lengths, 'derived_packets_under_30000': sum(n <= CAP for n in lengths), 'worst_bytes': len(worst), 'worst_excess_over_cap': best - CAP, 'worst_saving_vs_flat': flat - best, 'cyclic_packet_sha256': digest(worst), 'damaged_packets_rejected': 3 * len(lengths)}


def replay():
    receipts = {}
    with tempfile.TemporaryDirectory() as tmp:
        mirror = Path(tmp)
        for directory in ('implementation', 'specs', 'benchmarks', 'site/data'):
            shutil.copytree(ROOT / directory, mirror / directory)
        for name, expected in REPLAYS.items():
            script = mirror / 'implementation/formal' / name
            require(digest(script.read_bytes()) == expected, 'replay source drift: ' + name)
            run = subprocess.run([sys.executable, str(script)], cwd=mirror, capture_output=True, text=True, timeout=300)
            if run.returncode:
                raise RuntimeError(name + '\n' + (run.stdout + run.stderr)[-3000:])
            require('PASS' in run.stdout, 'missing replay receipt: ' + name)
            receipts[name] = {'exit_code': run.returncode, 'source_sha256': expected}
    return receipts


def archive(metrics):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    old = draft.read_bytes()
    marker = '// sr1-seed-commitment-forest-v1'
    lengths = metrics['derived_challenge_bytes']
    section = f'''\n{marker}
== SR-1 recovery proof opening costs
Turn 1146 measured 3,140,293 bytes for an honest 224-repetition proof. Turn 1150 found that 383 repetitions are needed at the 112-bit target in the idealized grinding model. At that count the current circuit uses 5,283,150 bytes for its view bits alone, even with global bit packing. Full quantum soundness remains open.

A separate transport experiment accounts for two revealed seeds and one hidden commitment per repetition. It uses three binary trees with the same shape and round order, SHA-256, 32-byte seeds and a single 32-byte commitment root. The flat encoding measured {metrics['flat_bytes']:,} bytes. Across twelve deterministic hash-derived challenges, the tree encoding measured {min(lengths):,} to {max(lengths):,} bytes. The decoder recovered the exact opened seeds and reconstructed each root.

The best worst-case size in this tree family is {metrics['worst_bytes']:,} bytes. A repeating three-party challenge attains it in leaf order. Each disjoint pair of sibling leaves saves one 32-byte word in that case, and adjacent pairing attains the maximum number of pairs. The target permits 29,999 bytes for the entire proof. The experiment counts opening metadata with synthetic leaf views. A recovery proof must also carry the circuit data needed to verify real views. SR1-Q1 remains open.
'''
    block = section.encode('utf-8')
    if marker.encode() in old:
        require(old.count(marker.encode()) == 1 and block in old, 'existing archive receipt differs')
        return 'already present'
    staged = None
    try:
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as handle:
            staged = Path(handle.name)
            handle.write(old + block)
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'draft-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)], cwd=ROOT, check=True, timeout=180)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'draft compile output')
        shutil.copymode(draft, staged)
        require(draft.read_bytes() == old, 'archival draft changed during verification')
        os.replace(staged, draft)
        return 'updated'
    finally:
        if staged is not None:
            staged.unlink(missing_ok=True)


def main():
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    require(digest(public.read_bytes()) == V07, 'public v0.7 hash mismatch')
    metrics = measure(proof())
    receipts = replay()
    draft_status = archive(metrics)
    print(json.dumps({'status': 'PASS', 'rounds': ROUNDS, 'transport': metrics, 'z3_version': z3.get_version_string(), 'strictly_better_common_shape': 'unsat', 'formal_replays': receipts, 'source_sha256': digest(Path(__file__).read_bytes()), 'public_v07_sha256': V07, 'draft': draft_status}, sort_keys=True))


if __name__ == '__main__':
    main()
