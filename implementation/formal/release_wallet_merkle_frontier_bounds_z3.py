"""Check wallet-held Merkle proof bounds on the T2584 17-transaction tree.

Default: replay T2584, check the mathematical model and print its receipt.
--archive: also compile a private draft and install its source after success.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
REFERENCE = ROOT / 'specs/drafts/sit_bip_0002_wallet_held_payment_proofs.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
N = 17
ALL = (1 << N) - 1
MARKER = '// release-wallet-merkle-frontier-bounds-1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def rows_in(value):
    if isinstance(value, list):
        for child in value:
            yield from rows_in(child)
    elif isinstance(value, dict):
        if {'positions', 'held_sibling_counts', 'two_way_payload_B'} <= value.keys():
            yield value
        else:
            for child in value.values():
                yield from rows_in(child)


def replay():
    result = subprocess.run([sys.executable, str(REFERENCE)], cwd=ROOT,
                            capture_output=True, text=True)
    require(result.returncode == 0, 'T2584 replay failed: ' + (result.stdout + result.stderr)[-2400:])
    decoder = json.JSONDecoder()
    records = {}
    start = 0
    while True:
        start = result.stdout.find('{', start)
        if start < 0:
            break
        try:
            obj, size = decoder.raw_decode(result.stdout[start:])
        except ValueError:
            start += 1
            continue
        start += size
        for row in rows_in(obj):
            pos = tuple(row['positions'])
            require(pos and pos == tuple(sorted(set(pos))) and 1 <= pos[0] <= pos[-1] < N,
                    'Invalid reference positions: ' + repr(pos))
            value = (tuple(row['held_sibling_counts']), row['two_way_payload_B']['held'])
            require(pos not in records or records[pos] == value, 'Conflicting reference rows')
            records[pos] = value
    controls = {tuple(range(1, 17)): ((0, 0), 263),
                tuple(range(1, 9)): ((2, 4), 447),
                (1, 3, 5, 7, 9, 11, 13, 16): ((3, 7), 575)}
    for pos, expected in controls.items():
        require(records.get(pos) == expected, 'T2584 control differs at ' + repr(pos))
    require((16,) in records, 'Missing position-16 reference case')
    return records


def topology():
    level = [1 << i for i in range(N)]
    pairs = []
    coinbase_siblings = []
    while len(level) > 1:
        coinbase_siblings.append(level[1])
        parents = []
        for i in range(0, len(level), 2):
            left = level[i]
            if i + 1 == len(level):
                # The right child duplicates the left. It carries no new leaf.
                parents.append(left)
            else:
                right = level[i + 1]
                pairs.append((left, right))
                parents.append(left | right)
        level = parents
    require(level == [ALL], 'Incorrect leaf coverage')
    return pairs, coinbase_siblings


PAIRS, CB_SIBLINGS = topology()


def counts(selected):
    known = selected | 1
    txid = sum(bool(side & ~known) for side in CB_SIBLINGS)
    witness = []
    for targets in (selected, known):
        count = 0
        for left, right in PAIRS:
            if (targets & left) and not (targets & right) and (right & ~known):
                count += 1
            if (targets & right) and not (targets & left) and (left & ~known):
                count += 1
        witness.append(count)
    return txid, witness[0], witness[1]


def hash_pair(left, right):
    return hashlib.sha256(hashlib.sha256(left + right).digest()).digest()


def hash_tree(leaves):
    levels = [leaves]
    while len(levels[-1]) > 1:
        row = levels[-1]
        levels.append([hash_pair(row[i], row[min(i + 1, len(row) - 1)])
                       for i in range(0, len(row), 2)])
    return levels


def materialize(tree, positions, targets):
    # Use indexed hashes independently of the mask formula. Build with the full
    # tree, then consume the serialized sibling tape using only wallet data.
    def walk(tape):
        known = {i: tree[0][i] for i in positions}
        active = set(targets)
        sent = bytearray()
        cursor = 0
        width = len(tree[0])
        depth = 0
        while width > 1:
            parents = {i // 2 for i in active}
            for parent in sorted(parents):
                for child in range(2 * parent, min(2 * parent + 2, width)):
                    if child in known:
                        continue
                    if tape is None:
                        known[child] = tree[depth][child]
                        sent.extend(known[child])
                    else:
                        known[child] = tape[cursor:cursor + 32]
                        require(len(known[child]) == 32, 'Short sibling tape')
                        cursor += 32
            next_known = {}
            for left in range(0, width, 2):
                right = min(left + 1, width - 1)
                if left in known and right in known:
                    next_known[left // 2] = hash_pair(known[left], known[right])
            known, active, width = next_known, parents, (width + 1) // 2
            depth += 1
        require(tape is None or cursor == len(tape), 'Trailing sibling bytes')
        return bytes(sent), known[0]
    tape, root = walk(None)
    require(walk(tape)[1] == root == tree[-1][0], 'Merkle reconstruction failed')
    if tape:
        changed = bytes([tape[0] ^ 1]) + tape[1:]
        require(walk(changed)[1] != root, 'Edited sibling retained the root')
    return len(tape) // 32


def check_z3():
    selected = z3.BitVec('payment_positions', N)
    def present(mask):
        return (selected & mask) != 0
    def cost(force_zero):
        charges = []
        for a, b in PAIRS:
            for active, side in ((a, b), (b, a)):
                active_hit = z3.Or(present(active), bool(force_zero and (active & 1)))
                side_hit = z3.Or(present(side), bool(force_zero and (side & 1)))
                unknown = ((~(selected | 1)) & side) != 0
                charges.append(z3.If(z3.And(active_hit, z3.Not(side_hit), unknown), 1, 0))
        return z3.Sum(charges)
    difference = cost(True) - cost(False)
    # At the first selected position i, the sibling opposite its subtree
    # covers 2**floor(log2(i)) leaves starting at the coinbase.
    expected = z3.IntVal(0)
    for i in range(16, 0, -1):
        expected = z3.If(present(1 << i), max(0, i.bit_length() - 2), expected)
    solver = z3.Solver()
    solver.set(timeout=30000)
    solver.add(selected != 0, (selected & 1) == 0)
    solver.push()
    solver.add(difference != expected)
    status = str(solver.check())
    require(status == 'unsat', 'Unproved witness-frontier identity: ' + status)
    solver.pop()
    solver.add(selected == 1 << 16, difference == 3)
    require(solver.check() == z3.sat, 'Missing last-position equality control')
    return {'difference_identity_counterexample': status, 'position_16_three_hash_difference': 'sat'}


def exhaustive(reference):
    extrema = {}
    samples = {sum(1 << i for i in pos) for pos in reference}
    for mask in range(2, ALL + 1, 2):
        k = mask.bit_count()
        tx, optional, forced = counts(mask)
        first = (mask & -mask).bit_length() - 1
        require(forced - optional == max(0, first.bit_length() - 2), 'Enumeration and identity differ')
        total = tx + optional
        if k not in extrema:
            extrema[k] = [total, mask, total, mask]
        bounds = extrema[k]
        if total < bounds[0]:
            bounds[0:2] = [total, mask]
        if total > bounds[2]:
            bounds[2:4] = [total, mask]
    for _, low_mask, _, high_mask in extrema.values():
        samples.update((low_mask, high_mask))
    tx_tree = hash_tree([hashlib.sha256(('tx-%d' % i).encode()).digest() for i in range(N)])
    wt_tree = hash_tree([bytes(32)] + [hashlib.sha256(('wt-%d' % i).encode()).digest() for i in range(1, N)])
    for mask in samples:
        selected = {i for i in range(1, N) if mask & (1 << i)}
        known = selected | {0}
        actual = (materialize(tx_tree, known, {0}), materialize(wt_tree, known, selected),
                  materialize(wt_tree, known, known))
        require(actual == counts(mask), 'Independent hash replay differs at ' + repr(sorted(selected)))
    compared = []
    for pos, (observed, payload) in sorted(reference.items()):
        tx, optional, forced = counts(sum(1 << i for i in pos))
        require(len(observed) == 2 and observed[0] >= tx and observed[1] >= optional,
                'Archived proof is smaller than modeled frontier at ' + repr(pos))
        modes = [name for name, value in [('payment targets', optional), ('coinbase and payment targets', forced)]
                 if observed == (tx, value)]
        compared.append({'positions': list(pos), 'archived_txid_witness': list(observed),
                         'archived_two_way_payload_B': payload, 'txid_frontier': tx,
                         'payment_witness_frontier': optional, 'coinbase_and_payment_witness_frontier': forced,
                         'matching_counts': modes})
    return {'nonempty_selections': (1 << 16) - 1, 'synthetic_hash_replay_selections': len(samples),
            'payment_target_total_siblings_min_max': {k: [v[0], v[2]] for k, v in sorted(extrema.items())},
            'reference_rows': compared}


def archive(receipt):
    prior = DRAFT.read_bytes()
    singleton = next(row for row in receipt['reference_rows'] if row['positions'] == [16])
    a, b = singleton['archived_txid_witness']
    lo, hi = receipt['payment_target_total_siblings_min_max'][8]
    section = f'''{MARKER}
== Wallet-held payment proofs on the 17-transaction fixture

Turn 2584 replayed a 263-byte two-way payload for a wallet holding all 16 signed payments. The adjacent and dispersed eight-payment examples used 447 and 575 bytes. These counts include the application request and reply. The wallet already has the signed transactions, their positions and a trusted valid-block header.

For payment 16 alone, the archived encoder supplied {a} transaction-tree and {b} witness-tree sibling hashes. In the separate frontier model, the coinbase transaction path takes four sibling hashes. Authenticating the final payment's witness takes one sibling hash when the verifier accepts the left subtree root. Requiring an explicit path from the fixed zero coinbase witness leaf takes four. Bitcoin's odd-node duplication supplies the repeated right-edge children locally.

The checker enumerated all 65,535 nonempty selections. Across the eight-payment selections the payment-target construction needs {lo} to {hi} sibling hashes in total. These are structural counts with independently supplied tree hashes. Hash reconstruction was checked on deterministic trees for each extremum and each archived example. Z3 proved the difference between the two witness target sets on this tree shape. Turn 2592's failed run supplies no measurements.

== Signer and relay evidence since the wallet-proof fixture

Turn 2586 measured a 17.787 ms median paired reduction in complete native reference signing with a 517-byte SLH-DSA cache across eight payments. Turn 2589 collected the 512-byte root payload during key derivation and measured 0.006390 ms median extra thread CPU time over root-only derivation in 24 paired rounds. Turn 2591's 163-byte prior-payment record saved 98.580 ms median paired time in Python top-path reconstruction. Physical signer latency remains open.

Turn 2588 replayed the 16-payment shared-field exchange. With zero setup traffic, 59 experimental replies and two ordinary fallbacks tie direct delivery on that fixture. Turn 2590 independently applied the same Falcon encodings to both delivery paths. Its stock compact exchange used 45,650 bytes against 45,414 for stock direct delivery. Signature trimming reduced those totals to 45,558 and 45,322 bytes. Both matched comparisons leave a 236-byte compact-route premium.

The R6.5 verifier-pricing veto remains open pending physical arm64, Apple M and riscv64 reports. The wallet and relay results change no consensus charge.
'''
    addition = section.encode('utf-8')
    if MARKER.encode() in prior:
        require(addition in prior, 'Existing archive section differs; review before editing')
        return 'already recorded'
    with tempfile.TemporaryDirectory(prefix='wallet-proof-private-') as tmp:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
            candidate = Path(out.name)
        try:
            candidate.write_bytes(prior.rstrip(b'\r\n') + b'\n\n' + addition)
            pdf = Path(tmp) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Private draft compilation failed')
            require(DRAFT.read_bytes() == prior, 'Archival source changed during verification')
            candidate.chmod(DRAFT.stat().st_mode & 0o777)
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'recorded after private compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(digest(PUBLIC.read_bytes()) == PUBLIC_SHA, 'Public v1.3 checksum mismatch')
    reference = replay()
    receipt = exhaustive(reference)
    receipt.update({'z3': check_z3(), 'T2584_source_sha256': digest(REFERENCE.read_bytes()),
                    'public_v1_3_sha256': PUBLIC_SHA, 'status': 'passed'})
    if args.archive:
        receipt['draft'] = archive(receipt)
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()
