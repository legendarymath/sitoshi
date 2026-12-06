'''Worst-case WOTS+ leaf generation for an SLH-DSA-128s top authentication path.

The persistent cache holds whole, position-labelled Merkle node values. The
wallet may combine children freely. Each uncached leaf needed by this path
costs one generation. No other operation supplies free sibling nodes. A path
query may use the signing leaf itself for free. Its siblings are disjoint from
that leaf. The public root is already known. We count neither parent hashes
nor elapsed time. Node numbers use the binary heap convention (root = 1).
'''
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.2.pdf'
PDF_SHA = '36bc8ea020a31376dfedcd37ecee1ec1f66e754369ef3c77696ecf5c2d3de158'
TITLE = '== SLH-DSA wallet cache size and worst-case leaf generation'
SECTION = '''== SLH-DSA wallet cache size and worst-case leaf generation

Turn 2179 captured 64 public nodes during top-tree generation on three fresh keys and checked six native payment paths. Each node occupies 16 bytes. For a wallet that persists whole Merkle nodes, 1,024 bytes is the minimum payload that guarantees at most seven regenerated WOTS+ leaves for every top authentication path. At this minimum, the wallet must store the 64 roots of the eight-leaf subtrees. Even 127 node slots have the same worst case. With 128 suitably placed nodes the worst case falls to three leaves.

To see the lower bound, divide the 512 leaves into 64 groups of eight. With fewer than 128 cached nodes, at least one group contains at most one. Choose a signing leaf below that node, or any leaf in the group if it is empty. Its seven siblings' worth of leaves inside the group must be generated. For the matching upper bound, cache each group root. The seven other leaves in the signing group supply its internal path, and the cached roots supply the upper path. The executable check also compares all nine authentication nodes at every leaf position with an independently built reference tree.

This bound counts regenerated leaves for one path with a cold working area. It assumes forward Merkle hashing and a persistent cache of raw node values. Parent hashing, storage framing, flash reads and device latency have separate costs. The formal gate reproduces the tree-work count. The host signing timings come from Turn 2174.
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def exclude(name, *conditions):
    solver = z3.Solver()
    solver.set(timeout=20000)
    solver.add(*conditions)
    result = solver.check()
    require(result == z3.unsat, f'{name}: {result}')
    return str(result)


def sibling_indices(leaf):
    while leaf > 1:
        yield leaf ^ 1
        leaf //= 2


def symbolic_tree(size):
    nodes = range(1, 2 * size)
    stored = {i: z3.Bool(f'cache_{size}_{i}') for i in nodes}
    cost = {}
    for i in reversed(nodes):
        rebuild = 1 if i >= size else cost[2 * i] + cost[2 * i + 1]
        cost[i] = z3.If(stored[i], 0, rebuild)
    paths = [z3.Sum([cost[j] for j in sibling_indices(i)]) for i in range(size, 2 * size)]
    return stored, paths


def count(stored, positions):
    return z3.Sum([z3.If(stored[i], 1, 0) for i in positions])


def formal_checks():
    results = {}
    for width in (16, 8, 4):
        groups = 512 // width
        stored, paths = symbolic_tree(width)
        # Dropping all work outside this group can only lower a path's cost.
        results[f'one_node_in_{width}_leaves'] = exclude(
            f'local width {width}', count(stored, stored) <= 1,
            *[cost < width - 1 for cost in paths])
        occupancy = [z3.Int(f'g_{width}_{i}') for i in range(groups)]
        # Disjoint subtrees. Entries above the group roots use budget too.
        results[f'fewer_than_{2 * groups}_entries'] = exclude(
            f'packing width {width}', z3.Sum(occupancy) < 2 * groups,
            *[n >= 2 for n in occupancy])

    stored, paths = symbolic_tree(16)
    # A query in one half requires the root of the other half. Hence each
    # eight-leaf group needs an entry at budget 64, leaving exactly one per
    # group. Test every possible placement within two neighbouring groups.
    left, right = [], []
    for i in range(2, 32):
        ancestor = i
        while ancestor > 3:
            ancestor //= 2
        (left if ancestor == 2 else right).append(i)
    results['empty_eight_leaf_group'] = exclude(
        'empty group', count(stored, left) == 0, *[p <= 7 for p in paths])
    results['minimum_cache_requires_both_group_roots'] = exclude(
        'unique minimum placement', count(stored, left) <= 1,
        count(stored, right) <= 1, z3.Or(z3.Not(stored[2]), z3.Not(stored[3])),
        *[p <= 7 for p in paths])
    return results


def leaf_value(i):
    return hashlib.sha256(b'leaf' + i.to_bytes(2, 'big')).digest()[:16]


def parent_value(left, right):
    return hashlib.sha256(b'parent' + left + right).digest()[:16]


def reference_levels():
    levels = [[leaf_value(i) for i in range(512)]]
    while len(levels[-1]) > 1:
        row = levels[-1]
        levels.append([parent_value(row[i], row[i + 1]) for i in range(0, len(row), 2)])
    return levels


def capture_cut(cut):
    saved = {}
    def build(i):
        if i >= 512:
            value = leaf_value(i - 512)
        else:
            value = parent_value(build(2 * i), build(2 * i + 1))
        if cut <= i < 2 * cut:
            saved[i] = value
        return value
    root = build(1)
    return root, saved


def reconstruct(saved, leaf):
    generated = 0
    def read(i):
        nonlocal generated
        if i in saved:
            return saved[i]
        if i >= 512:
            generated += 1
            return leaf_value(i - 512)
        return parent_value(read(2 * i), read(2 * i + 1))
    path = [read(i) for i in sibling_indices(512 + leaf)]
    return path, generated


def replay():
    # Deterministic 16-byte node fixtures exercise placement and path order.
    # The separately reported liboqs check used real signature bytes.
    levels = reference_levels()
    panels = []
    for budget, cut, expected in ((32, 32, 15), (63, 32, 15), (64, 64, 7),
                                  (127, 64, 7), (128, 128, 3)):
        root, saved = capture_cut(cut)
        require(root == levels[-1][0] and len(saved) == cut <= budget, 'capture')
        for leaf in range(512):
            actual, work = reconstruct(saved, leaf)
            reference = [row[(leaf >> level) ^ 1] for level, row in enumerate(levels[:-1])]
            require(actual == reference and work == expected, f'path {leaf}, budget {budget}')
        panels.append(dict(budget_nodes=budget, used_nodes=cut, payload_bytes=16 * cut,
                           paths_matched=512, worst_case_generated_leaves=expected))
    return panels


def verify_archive(update):
    original = DRAFT.read_bytes()
    if b'\r\n' in original:
        section = SECTION.replace('\n', '\r\n').encode()
        newline = b'\r\n'
    else:
        section = SECTION.encode()
        newline = b'\n'
    if TITLE.encode() in original:
        require(original.count(TITLE.encode()) == 1 and section in original, 'archival section differs')
        return 'already present'
    if not update:
        return 'check only'
    candidate = original + newline * 2 + section
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        preview = Path(f.name)
    try:
        preview.write_bytes(candidate)
        shutil.copymode(DRAFT, preview)
        with tempfile.TemporaryDirectory() as scratch:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(preview),
                            str(Path(scratch) / 'preview.pdf')], cwd=ROOT, check=True)
        require(DRAFT.read_bytes() == original, 'archive changed during verification')
        os.replace(preview, DRAFT)
        return 'updated'
    finally:
        preview.unlink(missing_ok=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(hashlib.sha256(PDF.read_bytes()).hexdigest() == PDF_SHA, 'v1.2 PDF digest')
    proofs = formal_checks()
    panels = replay()
    archive = verify_archive(args.archive)
    print(json.dumps(dict(status='PASS', z3=proofs, replay=panels, archive=archive,
                          public_v12_sha256=PDF_SHA, new_timing_measured=False), sort_keys=True))
