"""Optimize the opened-seed field of a three-party recovery transcript.

One leaf represents each (party, repetition). Exactly one party per repetition
is hidden, independently and uniformly. The topology and labels are fixed before
challenge selection. A packet sends one 32-byte seed per maximal fully opened
subtree. Tree shape, labels and challenge are already known to the decoder.
The result concerns this field and model only. It gives no MPC soundness bound.
"""
import hashlib
import itertools
import json
import os
import random
import re
import statistics
import subprocess
import tempfile
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
ROUNDS = 219
SEED_BYTES = 32
BEGIN = '// BEGIN release-sr1-optimal-binary-seeds'
END = '// END release-sr1-optimal-binary-seeds'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def formal_checks():
    def result(name, *conditions):
        solver = z3.Solver()
        solver.add(*conditions)
        verdict = solver.check()
        check(verdict == z3.unsat, f'{name}: {verdict}')
        return name, str(verdict)

    a, b = z3.Ints('a b')
    left, right = z3.Bools('left right')
    bit = lambda flag: z3.If(flag, 1, 0)
    # Number of seeds exposed by two fully-open children decreases by one
    # exactly when their common parent is fully open. Partial children keep
    # all of their own frontier entries.
    child_roots_kept = bit(z3.And(left, z3.Not(right))) + bit(z3.And(right, z3.Not(left)))
    base, layer_bytes, signature_bytes = 16 + 14 * 13 * 16, (35 + 9) * 16, 7856
    offset = z3.Int('offset')
    relative = offset - base
    layer, slot = relative / layer_bytes, relative % layer_bytes
    return dict([
        result('balancing_two_repetition_counts_increases_product', a >= 0, b <= 3, a + 2 <= b,
               (2 - a) * (4 - b) <= (3 - a) * (3 - b)),
        result('parent_seed_saves_one_exactly_on_joint_open',
               child_roots_kept + bit(z3.And(left, right)) != bit(left) + bit(right) - bit(z3.And(left, right))),
        result('slh_hypertree_offsets_have_seven_exact_layers', offset >= base, offset < signature_bytes,
               z3.Or(layer < 0, layer >= 7, slot < 0, slot >= layer_bytes,
                     base + layer * layer_bytes + slot != offset)),
    ])


def best_layout(rounds):
    # With denominator 3**rounds a subtree containing c_i parties from each
    # repetition has open weight product_i(3-c_i). Moving a leaf from a
    # count at least two larger than another increases the pair product;
    # the full product is nondecreasing even when another factor is zero.
    # Thus balanced counts maximize the weight for a given subtree size.
    # Labeling leaves by repetition i mod rounds simultaneously attains
    # this maximum on EVERY contiguous subtree of EVERY ordered tree.
    n = 3 * rounds
    denominator = 3 ** rounds
    def weight(size):
        if size <= rounds:
            return 2 ** size * 3 ** (rounds - size)
        if size <= 2 * rounds:
            return 2 ** (2 * rounds - size)
        return 0

    # The packet starts with 2R disclosed leaves and saves one seed per
    # fully opened internal node. All child splits below are attainable.
    savings = [0] * (n + 1)
    splits = [0] * (n + 1)
    for size in range(2, n + 1):
        split = max(range(1, size // 2 + 1),
                    key=lambda k: (savings[k] + savings[size - k], k))
        splits[size] = split
        savings[size] = weight(size) + savings[split] + savings[size - split]
    return splits, Fraction(2 * rounds * denominator - savings[n], denominator)


def labeled_oracle(rounds):
    # Independent small-case check: optimize over actual subsets of labeled
    # leaves and enumerate challenges. Uses neither balanced counts nor the
    # interval assumption of the production dynamic program.
    n = 3 * rounds
    hidden_masks = [sum(1 << (p * rounds + r) for r, p in enumerate(parties))
                    for parties in itertools.product(range(3), repeat=rounds)]
    @lru_cache(None)
    def optimum(mask):
        if mask & (mask - 1) == 0:
            return 0
        first = mask & -mask
        best = 0
        subset = (mask - 1) & mask
        while subset:
            if subset & first:
                best = max(best, optimum(subset) + optimum(mask ^ subset))
            subset = (subset - 1) & mask
        return best + sum((mask & hidden) == 0 for hidden in hidden_masks)
    return Fraction(2 * rounds) - Fraction(optimum((1 << n) - 1), len(hidden_masks))


def children(seed):
    tag = b'Sitoshi/SR1/binary-seed-layout/fixture/v1'
    return tuple(hashlib.sha256(tag + bytes([side]) + seed).digest() for side in (0, 1))


def encode(root_seed, splits, hidden):
    packet = bytearray()
    opened = {}
    rounds = len(hidden)
    def visit(start, size, seed, ancestor_sent):
        if size == 1:
            if hidden[start % rounds] != start // rounds:
                opened[start] = seed
                if not ancestor_sent:
                    packet.extend(seed)
            return
        sent = ancestor_sent
        if not sent and all(hidden[i % rounds] != i // rounds for i in range(start, start + size)):
            packet.extend(seed)
            sent = True
        a, b = children(seed)
        k = splits[size]
        visit(start, k, a, sent)
        visit(start + k, size - k, b, sent)
    visit(0, 3 * rounds, root_seed, False)
    return bytes(packet), opened


def decode(packet, splits, hidden):
    # Build the hidden-position prefix sum independently and consume seed
    # fields left to right. Hidden leaves produce no bytes and no tape.
    rounds = len(hidden)
    prefix = [0]
    positions = {party * rounds + r for r, party in enumerate(hidden)}
    for i in range(3 * rounds):
        prefix.append(prefix[-1] + int(i in positions))
    offset = 0
    opened = {}
    stack = [(0, 3 * rounds, None)]
    while stack:
        start, size, seed = stack.pop()
        count = prefix[start + size] - prefix[start]
        if count == size:
            continue
        if count == 0 and seed is None:
            if offset + SEED_BYTES > len(packet):
                raise ValueError('truncated seed field')
            seed = packet[offset:offset + SEED_BYTES]
            offset += SEED_BYTES
        if size == 1:
            opened[start] = seed
            continue
        a, b = children(seed) if seed is not None else (None, None)
        k = splits[size]
        stack.extend([(start + k, size - k, b), (start, k, a)])
    if offset != len(packet):
        raise ValueError('trailing seed data')
    return opened


def panel():
    splits, mean = best_layout(ROUNDS)
    for r in (1, 2, 3):
        check(best_layout(r)[1] == labeled_oracle(r), f'labeled oracle mismatch at {r}')
    rng = random.Random(5011404)
    sizes = []
    for case in range(256):
        hidden = [rng.randrange(3) for _ in range(ROUNDS)]
        root = hashlib.sha256(b'public fixture root' + case.to_bytes(4, 'big')).digest()
        packet, reference = encode(root, splits, hidden)
        expected = {p * ROUNDS + r for r, h in enumerate(hidden) for p in range(3) if p != h}
        check(set(reference) == expected and decode(packet, splits, hidden) == reference, 'tape mismatch')
        check(0 < len(packet) <= 2 * ROUNDS * SEED_BYTES and len(packet) % SEED_BYTES == 0, 'size')
        if case == 0:
            for invalid in (packet[:-1], packet + bytes(1)):
                try:
                    decode(invalid, splits, hidden)
                except ValueError:
                    continue
                raise ValueError('decoder accepted malformed field length')
        sizes.append(len(packet))
    exact = mean * SEED_BYTES
    return {'rounds': ROUNDS, 'explicit_B': 2 * ROUNDS * SEED_BYTES, 'minimum_mean_B_exact': str(exact),
            'minimum_mean_B': float(exact), 'sample_packets': len(sizes), 'sample_mean_B': statistics.mean(sizes),
            'sample_median_B': statistics.median(sizes), 'sample_range_B': [min(sizes), max(sizes)],
            'oracle_repetitions': [1, 2, 3]}


def slh_replay():
    names = {'slhdsapuresha2128s', 'slhdsasha2128s'}
    mechanism = next(name for name in oqs.get_enabled_sig_mechanisms()
                     if re.sub('[^a-z0-9]', '', name.lower()) in names)
    fors = 14 * (1 + 12) * 16
    layer = (35 + 9) * 16
    with oqs.Signature(mechanism) as signer:
        key = signer.generate_keypair()
        check(len(key) == 32, 'SLH public key')
        for msg in (b'Sitoshi release replay A', b'Sitoshi release replay B'):
            sig = signer.sign(msg)
            check(signer.verify(msg, sig, key), 'SLH verify')
            check(len(sig) == 16 + fors + 7 * layer == 7856, 'SLH framing')
            check(len(sig[16 + fors + 6 * layer:]) == layer == 704, 'upper layer')
    return {'mechanism': mechanism, 'sig_B': 7856, 'FORS_B': fors, 'upper_layer_B': layer, 'messages': 2}


def release_hashes():
    manifest = (RELEASES / 'SHA256SUMS.txt').read_text().splitlines()
    checked = {}
    for version in range(1, 8):
        name = f'Sitoshi-PQ-BTC-v0.{version}.pdf'
        lines = [row for row in manifest if name in row]
        check(len(lines) == 1, f'manifest entry {name}')
        digest = hashlib.sha256((RELEASES / name).read_bytes()).hexdigest()
        check(digest in re.findall(r'\b[0-9a-fA-F]{64}\b', lines[0].lower()), f'hash {name}')
        checked[name] = digest
    check(checked['Sitoshi-PQ-BTC-v0.7.pdf'] == 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334', 'v0.7 archive pin')
    return checked


def archive(stats):
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    section = f'''{BEGIN}
== How much space can a binary seed tree save in SR-1?

With 219 independent uniform challenges, each repetition opens two of three tapes. Explicit disclosure takes 14,016 bytes. For a fixed full binary tree with one 32-byte seed per disclosed subtree, the smallest possible mean field is {stats['minimum_mean_B']:.3f} bytes (rounded). This includes neither challenge bytes nor neighboring transcripts. The independent decoder recovered every required tape in 256 serialized fixtures. The median packet was {stats['sample_median_B']:g} bytes, with a range of {stats['sample_range_B'][0]} to {stats['sample_range_B'][1]} bytes.

Every fully opened internal node saves one seed. For each subtree size, spreading its leaves as evenly as possible among repetitions maximizes the probability that it opens. Cycling repetition labels across the leaves attains that maximum in every subtree at once. An exact recurrence then selects the best split at every size. Exhaustive labeled-subset calculations agree for one, two and three repetitions. The result covers fixed binary trees under the stated challenge distribution. A complete SR-1 proof must also carry the neighboring transcripts. Those occupied 3,020,667 bytes in Turn 1398. Turn 1404 measured a median 8,480-byte seed packet on its own challenge panel.

== Wallet recovery and verification evidence

Turn 1446 tested the SIT-BIP-0413 R8.11 candidate with a 1,024-epoch opening cap relative to finalized funding and a 1,024-miss restore scan. It reported zero one-time-key reuses in 4,000 simulated rollback histories. Its salted shared escape leaf cost 7,963 WU in the spend fixture, versus 733 WU for the one-time path. Turn 1448's first-fresh-key thresholds apply to R8.10's six-miss scan. Fresh issuance under R8.11 needs its own check. Consensus sign-off and independent Red-Team clearance remain open.

The release replay verified two fresh SLH-DSA-SHA2-128s signatures under one public key. Each signature occupied 7,856 bytes, including a 704-byte final hypertree layer. Turn 1447 observed 114 upper-layer cache hits in 384 shared-key payments and zero in 384 distinct-key payments. The paired median speed ratio for full verification divided by cached verification was 1.0394 on the shared-key panel and 0.9990 on the distinct-key panel. The SIT-BIP-0002 charge continues to use the stock verifier anchor.
{END}'''
    check(text.count(BEGIN) == text.count(END) and text.count(BEGIN) <= 1, 'archive markers')
    if BEGIN in text:
        left, rest = text.split(BEGIN, 1)
        check(END in rest, 'archive marker order')
        candidate = left + section + rest.split(END, 1)[1]
    else:
        candidate = text.rstrip() + '\n\n' + section + '\n'
    with tempfile.TemporaryDirectory() as out:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as temp:
            source = Path(temp.name)
        try:
            source.write_bytes(candidate.encode('utf-8'))
            source.chmod(DRAFT.stat().st_mode & 0o777)
            pdf = Path(out) / 'private-proof.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)], cwd=ROOT, check=True)
            check(pdf.read_bytes().startswith(b'%PDF-'), 'private build')
            check(DRAFT.read_bytes() == original, 'archival draft changed during private build')
            if candidate != text:
                os.replace(source, DRAFT)
        finally:
            source.unlink(missing_ok=True)


if __name__ == '__main__':
    proofs = formal_checks()
    stats = panel()
    slh = slh_replay()
    hashes = release_hashes()
    archive(stats)
    print(json.dumps({'status': 'PASS', 'seed_field': stats, 'proofs': proofs, 'slh': slh,
                      'release_sha256': hashes, 'private_typst_build': True}, sort_keys=True))
