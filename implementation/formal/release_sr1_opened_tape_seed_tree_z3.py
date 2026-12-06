"""Reproduce the SR-1 wire ledger and certify a seed-disclosure experiment.

The native reference uses independent tape seeds. The experimental prover would
need to derive those seeds from a tree before committing its views. This program
measures that field separately. It does not rewrite an existing proof or assign
an end-to-end security level to the changed protocol.
"""
import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
ROUNDS = 219
LEAVES = 3 * ROUNDS
SEED_BYTES = 32
DOMAIN = b'Sitoshi/SR1/experimental-tape-tree/v1\x00'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
TITLE = '= BIP-32 master chain-code proof: opened tape seeds'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def replay(path):
    result = subprocess.run([sys.executable, str(ROOT / path)], cwd=ROOT,
                            capture_output=True, text=True, timeout=95)
    if result.returncode:
        raise RuntimeError(path + '\n' + (result.stdout + result.stderr)[-4000:])
    return result.stdout


def reports(text):
    decoder = json.JSONDecoder()
    position = 0
    while True:
        start = text.find('{', position)
        if start < 0:
            return
        try:
            obj, length = decoder.raw_decode(text[start:])
        except ValueError:
            position = start + 1
            continue
        yield obj
        position = start + length


def records(obj):
    if isinstance(obj, dict):
        yield obj
        for value in obj.values():
            yield from records(value)
    elif isinstance(obj, list):
        for value in obj:
            yield from records(value)


def native_ledger():
    output = replay('implementation/consensus/sr1_chaincode_pruned_mith.py')
    rows = [row for report in reports(output) for row in records(report)
            if row.get('mode') == 'pruned' and 'proof_bytes' in row]
    require(rows, 'missing fresh native pruned proof measurement')
    fields = ('header_bytes', 'hidden_commitment_bytes', 'opened_tape_seed_bytes',
              'explicit_input_share_bytes', 'neighbor_transcript_bytes')
    for row in rows:
        require(sum(row[k] for k in fields) == row['proof_bytes'], 'wire ledger mismatch')
        require(row['neighbor_transcript_bytes'] == 3020667, 'native transcript changed')
        require(row['opened_tape_seed_bytes'] == 2 * ROUNDS * SEED_BYTES, 'seed field changed')
        require(len(row['rejection_controls']) >= 4, 'missing native verifier controls')
    return [{k: row[k] for k in (*fields, 'proof_bytes', 'proof_sha256')} for row in rows]


def solver_check(name, constraints, expected):
    solver = z3.Solver()
    solver.set(timeout=5000)
    solver.add(*constraints)
    result = str(solver.check())
    require(result == expected, name + ' returned ' + result)
    return result


def formal_checks():
    # For k distinct parties from one repetition, all k are open with
    # probability (3-k)/3. Moving one leaf from a to b balances occupancy.
    a, b = z3.Ints('occupancy_a occupancy_b')
    domain = [a <= 3, b >= 0, a >= b + 2]
    before = (3 - a) * (3 - b)
    after = (4 - a) * (2 - b)
    return {
        'balancing_two_round_occupancies_fails_to_improve_local_product':
            solver_check('exchange', domain + [after <= before], 'unsat'),
        'repeated_round_can_cost_disclosure_bytes':
            solver_check('exchange control', [a == 2, b == 0, after > before], 'sat'),
    }


def layout(spread):
    # A contiguous interval of the spread ordering visits every round once
    # before it visits any round again. This balances every subtree at once.
    if spread:
        return [(i % ROUNDS, i // ROUNDS) for i in range(LEAVES)]
    return [divmod(i, 3) for i in range(LEAVES)]


def intervals(lo, hi):
    if hi - lo > 1:
        yield lo, hi
        mid = (lo + hi) // 2
        yield from intervals(lo, mid)
        yield from intervals(mid, hi)


def expectation(order, certify):
    # Start with two explicit leaves per round. Each fully open internal
    # subtree merges its two child seeds into one and saves one seed.
    expected = Fraction(2 * ROUNDS)
    for lo, hi in intervals(0, LEAVES):
        counts = Counter(r for r, _ in order[lo:hi])
        histogram = Counter(counts.values())
        probability = Fraction(1)
        for k, count in histogram.items():
            probability *= Fraction(3 - k, 3) ** count
        if certify:
            q, extra = divmod(hi - lo, ROUNDS)
            bound = Fraction(3 - q, 3) ** (ROUNDS - extra)
            if extra:
                bound *= Fraction(2 - q, 3) ** extra
            require(probability == bound, 'subtree misses the occupancy upper bound')
        expected -= probability
    return expected * SEED_BYTES


def children(seed, node):
    data = DOMAIN + node.to_bytes(4, 'big') + seed
    expanded = hashlib.shake_256(data).digest(2 * SEED_BYTES)
    return expanded[:SEED_BYTES], expanded[SEED_BYTES:]


def build(seed, node, lo, hi, tree):
    tree[node] = seed
    if hi - lo > 1:
        mid = (lo + hi) // 2
        left, right = children(seed, node)
        build(left, 2 * node, lo, mid, tree)
        build(right, 2 * node + 1, mid, hi, tree)


def encode(tree, opened):
    prefix = [0]
    for bit in opened:
        prefix.append(prefix[-1] + int(bit))
    packet = bytearray()

    def visit(node, lo, hi):
        count = prefix[hi] - prefix[lo]
        if count == hi - lo:
            packet.extend(tree[node])
        elif count:
            mid = (lo + hi) // 2
            visit(2 * node, lo, mid)
            visit(2 * node + 1, mid, hi)
    visit(1, 0, LEAVES)
    return bytes(packet)


def decode(packet, order, hidden):
    # Independent traversal. Only the public challenges, layout and packet
    # are available. A disclosed seed may expand only through open leaves.
    result = {}
    cursor = 0

    def visit(node, lo, hi, seed=None):
        nonlocal cursor
        if seed is None:
            flags = [party != hidden[r] for r, party in order[lo:hi]]
            if not any(flags):
                return
            if all(flags):
                if cursor + SEED_BYTES > len(packet):
                    raise ValueError('truncated tape packet')
                seed = packet[cursor:cursor + SEED_BYTES]
                cursor += SEED_BYTES
        if hi - lo == 1:
            r, party = order[lo]
            require(party != hidden[r] and seed is not None, 'closed leaf disclosed')
            result[(r, party)] = seed
            return
        left, right = (None, None) if seed is None else children(seed, node)
        mid = (lo + hi) // 2
        visit(2 * node, lo, mid, left)
        visit(2 * node + 1, mid, hi, right)
    visit(1, 0, LEAVES)
    require(cursor == len(packet), 'trailing tape bytes')
    return result


def leaf_nodes(node, lo, hi):
    if hi - lo == 1:
        yield node
        return
    mid = (lo + hi) // 2
    yield from leaf_nodes(2 * node, lo, mid)
    yield from leaf_nodes(2 * node + 1, mid, hi)


def panel(order, challenges, spread):
    # Public deterministic fixture roots make exact replay possible. A live
    # prover would use a fresh secret root for every independent proof.
    expected = expectation(order, spread)
    nodes = list(leaf_nodes(1, 0, LEAVES))
    sizes = []
    digest = hashlib.sha256()
    for index, hidden in enumerate(challenges):
        tree = {}
        root = hashlib.sha256(b'SR1 tape fixture' + index.to_bytes(4, 'big')).digest()
        build(root, 1, 0, LEAVES, tree)
        opened = [p != hidden[r] for r, p in order]
        reference = {key: tree[n] for key, n, use in zip(order, nodes, opened) if use}
        packet = encode(tree, opened)
        require(len(reference) == 2 * ROUNDS, 'reference coverage')
        require(decode(packet, order, hidden) == reference, 'tape seed mismatch')
        if index == 0:
            for bad in (packet[:-1], packet + bytes(1)):
                try:
                    decode(bad, order, hidden)
                except ValueError:
                    pass
                else:
                    raise ValueError('malformed length accepted')
            changed = bytes([packet[0] ^ 1]) + packet[1:]
            require(decode(changed, order, hidden) != reference, 'mutation control')
        sizes.append(len(packet))
        digest.update(len(packet).to_bytes(4, 'big') + packet)
    return {'panels': len(sizes), 'min_bytes': min(sizes), 'median_bytes': statistics.median(sizes),
            'max_bytes': max(sizes), 'expected_bytes': float(expected),
            'exact_expected_bytes': str(expected), 'packet_series_sha256': digest.hexdigest()}


def release_hashes():
    folder = ROOT / 'specs/releases'
    manifest = (folder / 'SHA256SUMS.txt').read_text().splitlines()
    hashes = {}
    for n in range(1, 8):
        name = f'Sitoshi-PQ-BTC-v0.{n}.pdf'
        digest = hashlib.sha256((folder / name).read_bytes()).hexdigest()
        rows = [line for line in manifest if name in line]
        require(len(rows) == 1 and re.search(r'\b' + digest + r'\b', rows[0], re.I), name)
        hashes[name] = digest
    return hashes


def archive(grouped, spread):
    original = DRAFT.read_bytes()
    entry = (TITLE + '\n\n'
        'Turn 1398 measured 3,050,943 bytes for a proof of the master chain-code relation. '
        'The neighboring transcripts took 3,020,667 bytes and the opened tape seeds took 14,016 bytes. '
        'The number of explicit input shares depends on the challenge. The chain code still needs a binding to the funded output.\n\n'
        'In a separate seed-disclosure experiment, the verifier reconstructed all 438 opened seeds in each of 128 paired challenges. '
        f'The median packet measured {grouped["median_bytes"]:g} bytes with the three parties of each repetition adjacent '
        f'and {spread["median_bytes"]:g} bytes with leaves ordered by party and then repetition. '
        'For independent uniform challenges, the latter ordering minimizes expected packet length on the tested binary tree. '
        'Each subtree distributes its leaves as evenly as possible across repetitions, maximizing the probability that one seed opens the entire subtree. '
        'These packet sizes exclude the commitments and circuit transcripts. An integrated prover, independent full-proof verifier, and security analysis of correlated tape generation remain open.\n')
    encoded = entry.encode()
    if TITLE.encode() in original:
        require(encoded in original.replace(b'\r\n', b'\n'), 'existing archival section differs')
        return 'already present'
    with tempfile.TemporaryDirectory() as out:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
            candidate = Path(tmp.name)
        try:
            candidate.write_bytes(original.rstrip(b'\r\n') + b'\n\n' + encoded)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(out) / 'draft.pdf')], check=True, cwd=ROOT, timeout=60)
            shutil.copymode(DRAFT, candidate)
            require(DRAFT.read_bytes() == original, 'archival draft changed during compilation')
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated after private compilation'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    formal = formal_checks()
    native = native_ledger()
    pricing = replay('specs/drafts/sit_bip_0002_r6_26_1_slh_anchor_identity.py')
    require('PASS: R6.26.1' in pricing, 'missing stock SLH anchor replay verdict')
    rng = random.Random(14001398)
    challenges = [[rng.randrange(3) for _ in range(ROUNDS)] for _ in range(128)]
    grouped = panel(layout(False), challenges, False)
    spread = panel(layout(True), challenges, True)
    require(Fraction(spread['exact_expected_bytes']) < Fraction(grouped['exact_expected_bytes']), 'no ordering gain')
    hashes = release_hashes()
    result = {'z3': formal, 'z3_version': z3.get_version_string(), 'native_pruned_replay': native,
              'r6261_stock_slh_replay': 'PASS', 'explicit_seed_bytes': 2 * ROUNDS * SEED_BYTES,
              'round_major': grouped, 'party_major': spread, 'release_hashes': hashes,
              'security_scope': 'Tree disclosure and reconstruction only. Fiat-Shamir integration, seed-tree pseudorandomness in the protocol and funded-output binding remain open.'}
    result['archive'] = archive(grouped, spread) if args.archive else 'verification only'
    print(json.dumps(dict(status='PASS', **result), sort_keys=True))


if __name__ == '__main__':
    main()
