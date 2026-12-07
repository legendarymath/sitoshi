"""Measure witness siblings for payment inclusion in a fixed, valid Bitcoin block.

Run without arguments for the verifier. --update-draft also previews and installs
an idempotent editorial addition. Neither mode builds a public release.
"""
import argparse
from collections import Counter
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
ZERO = bytes(32)
N = 17
WIDTHS = [N]
while WIDTHS[-1] > 1:
    WIDTHS.append((WIDTHS[-1] + 1) // 2)
HEIGHT = len(WIDTHS) - 1


def require(ok, message):
    if not ok:
        raise ValueError(message)


def hash256(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def levels_for(leaves):
    levels = [list(leaves)]
    while len(levels[-1]) > 1:
        row = levels[-1]
        levels.append([hash256(row[i] + row[min(i + 1, len(row) - 1)])
                       for i in range(0, len(row), 2)])
    return levels


def encode(levels, positions, open_zero):
    # Bottom-up encoder. Each entry represents a subtree containing a target.
    active = set(positions)
    if open_zero:
        active.add(0)
    records = []
    for height, row in enumerate(levels[:-1]):
        for index in sorted(active):
            peer = index ^ 1
            if peer < len(row) and peer not in active and (height, peer) != (0, 0):
                records.append((peer << height, row[peer]))
        active = {i // 2 for i in active}
    # Missing sibling subtrees are disjoint. Their left endpoints determine
    # the depth-first wire order without any transmitted indices.
    return b''.join(value for _, value in sorted(records))


def decode(payload, held, open_zero):
    # This reader knows only the tree size, the requested positions and their
    # locally held hashes. It has no access to the sender's Merkle tree.
    proof = io.BytesIO(payload)
    targets = dict(held)
    if open_zero:
        targets[0] = ZERO
    mask = sum(1 << i for i in targets)

    def visit(height, index):
        start = index << height
        if height == 0 and index == 0:
            return ZERO
        if not ((mask >> start) & ((1 << (1 << height)) - 1)):
            item = proof.read(32)
            require(len(item) == 32, 'truncated sibling')
            return item
        if height == 0:
            return targets[index]
        left = visit(height - 1, 2 * index)
        right_index = 2 * index + 1
        right = visit(height - 1, right_index) if right_index < WIDTHS[height - 1] else left
        return hash256(left + right)

    root = visit(HEIGHT, 0)
    require(proof.read(1) == b'', 'trailing proof bytes')
    return root


def symbolic_check():
    # Count transmitted siblings directly at each merge, including the
    # implicit zero leaf and Bitcoin's duplication of an unpaired last node.
    payments = [z3.Bool(f'held_{i}') for i in range(1, N)]

    def cost(open_zero):
        row = [z3.BoolVal(open_zero), *payments]
        terms = []
        for height in range(HEIGHT):
            parents = []
            for i in range(0, len(row), 2):
                left = row[i]
                if i + 1 == len(row):
                    parents.append(left)
                    continue
                right = row[i + 1]
                need_peer = left if False else z3.Xor(left, right)
                if height == 0 and i == 0:
                    need_peer = z3.And(left, z3.Not(right))
                terms.append(z3.If(need_peer, 1, 0))
                parents.append(z3.Or(left, right))
            row = parents
        return z3.Sum(terms)

    difference = cost(True) - cost(False)
    for first in range(1, N):
        solver = z3.Solver()
        solver.set(timeout=15000)
        solver.add(payments[first - 1], *[z3.Not(v) for v in payments[:first - 1]])
        expected = max(0, first.bit_length() - 2)
        solver.add(difference != expected)
        result = solver.check()
        require(result == z3.unsat, f'first payment {first}: {result}')


def check_wire():
    # Deterministic synthetic witness IDs. The archived mined-block receipt
    # supplies the independent count controls below, not these leaf bytes.
    leaves = [ZERO] + [hash256(b'Sitoshi wallet proof fixture' + bytes([i])) for i in range(1, N)]
    tree = levels_for(leaves)
    trusted_root = tree[-1][0]
    reserved = hash256(b'coinbase witness reserved value fixture')
    trusted_commitment = hash256(trusted_root + reserved)
    histogram = Counter()
    archived = {(16,): 4, (1, 16): 3, (1, 6, 11, 16): 6,
                tuple(range(1, 9)): 4, tuple(range(1, 17)): 0,
                (1, 3, 5, 7, 9, 11, 13, 16): 7}
    replayed = set()
    for bits in range(1, 1 << (N - 1)):
        positions = tuple(i for i in range(1, N) if bits & (1 << (i - 1)))
        held = {i: leaves[i] for i in positions}
        sizes = []
        for open_zero in (True, False):
            wire = encode(tree, positions, open_zero)
            root = decode(wire, held, open_zero)
            require(hash256(root + reserved) == trusted_commitment, f'commitment mismatch at {positions}')
            sizes.append(len(wire) // 32)
        if positions in archived:
            require(sizes[0] == archived[positions], f'T2595 mismatch at {positions}')
            replayed.add(positions)
        saving = sizes[0] - sizes[1]
        require(saving == max(0, positions[0].bit_length() - 2), 'wire count disagrees with formula')
        histogram[saving] += 1
    require(replayed == set(archived), 'missing archived examples')
    require(dict(histogram) == {0: 57344, 1: 7680, 2: 510, 3: 1}, 'unexpected distribution')
    held = {16: leaves[16]}
    wire = encode(tree, held, False)
    require(len(wire) == 32, 'payment 16 needs one opaque left subtree')
    for bad in (wire[:-1], wire + b'\x00'):
        try:
            decode(bad, held, False)
        except ValueError:
            continue
        raise ValueError('noncanonical proof length accepted')
    edited = bytes([wire[0] ^ 1]) + wire[1:]
    require(decode(edited, held, False) != trusted_root, 'changed sibling accepted')
    require(decode(wire, {16: leaves[1]}, False) != trusted_root, 'changed held payment accepted')
    return dict(sorted(histogram.items()))


def update_draft():
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    title = 'Payment-only witness proofs for locally held transactions'
    section = ('\n\n=== ' + title + '\n\n'
               'On the 17-transaction tree from Turn 2595, a wallet can authenticate its selected '
               'payments against the witness commitment while opening only their witness leaves. '
               'The wallet uses the known zero coinbase witness hash whenever that leaf is an immediate '
               'sibling. It accepts a single subtree hash when an entire branch contains no requested '
               'payment. Bitcoin duplicates an unpaired final node locally. The receiver derives the '
               'proof shape from the agreed transaction count and payment positions.\n\n'
               'The executable check reconstructed the same witness commitment with both encodings '
               'for all 65,535 nonempty selections on a synthetic tree. It reproduced the witness '
               'sibling counts in six archived examples. In 7,680 selections the payment-only proof '
               'saved 32 sibling bytes, in 510 it saved 64, and for payment 16 alone it saved 96. '
               'The other 57,344 selections had equal lengths. These figures count sibling hashes. '
               'The separate coinbase transaction proof, reserved value and transport framing are '
               'outside the comparison.\n\n'
               'This wallet check assumes a valid block and an authenticated coinbase commitment. '
               'A wallet that also requires an explicit opening of the zero coinbase witness leaf '
               'must request the earlier proof. The experiment supplies no physical verifier-pricing '
               'evidence for R6.5.\n')
    if title.encode() in original:
        require(original.count(section.encode()) == 1, 'existing archive entry differs')
        return 'already present'
    # Keep relative Typst imports in the draft directory and replace only
    # after a successful preview and a check for intervening editorial work.
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as tmp:
        candidate = Path(tmp.name)
    try:
        candidate.write_bytes(original + section.encode())
        shutil.copymode(draft, candidate)
        with tempfile.TemporaryDirectory() as preview:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                            str(Path(preview) / 'preview.pdf')], cwd=ROOT, check=True)
        require(draft.read_bytes() == original, 'archival source changed during preview')
        os.replace(candidate, draft)
    finally:
        candidate.unlink(missing_ok=True)
    return 'appended and preview compiled'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    symbolic_check()
    histogram = check_wire()
    result = {'status': 'passed', 'wallet_selections': sum(histogram.values()),
              'selections_by_sibling_hashes_saved': histogram, 'archived_examples_matched': 6,
              'payment_16_witness_sibling_bytes': {'opened_coinbase': 128, 'payment_only': 32},
              'z3_first_position_cases_unsat': 16,
              'scope': 'Fixed 17-transaction shape and authenticated commitment in a valid block. Synthetic digest replay. Sibling payload only.'}
    if args.update_draft:
        result['archival_draft'] = update_draft()
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
