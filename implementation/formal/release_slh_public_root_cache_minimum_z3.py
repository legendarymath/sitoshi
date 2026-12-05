"""Exact worst-case authentication-path work for a wallet caching public subtree roots."""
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
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
SPONSOR_HASH = '423d9b990f41e57cf09be3d7b7a382cdf95fab12798c063b435650378e3463ac'
HEIGHT = 9
MAX_ROOTS = 16


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def frontier(height, limit):
    # Each state records the cost to rebuild the whole root and the worst cost
    # to build a path for a leaf inside it. A path excludes the selected leaf.
    # Keep a witness placement for every nondominated pair at each exact size.
    table = [{(1, 0): ()}, {(0, 0): ('',)}] + [{} for _ in range(limit - 1)]
    levels = [table]
    for _ in range(height):
        choices = [{} for _ in range(limit + 1)]
        for left_size, left in enumerate(table):
            for right_size, right in enumerate(table[:limit - left_size + 1]):
                size = left_size + right_size
                for (lc, la), lp in left.items():
                    for (rc, ra), rp in right.items():
                        path_cost = max(la + rc, ra + lc)
                        actions = [(size, lc + rc, False)]
                        if size < limit:
                            actions.append((size + 1, 0, True))
                        for count, cold, keep_root in actions:
                            pair = cold, path_cost
                            if pair in choices[count]:
                                continue
                            roots = tuple('0' + p for p in lp) + tuple('1' + p for p in rp)
                            choices[count][pair] = (('',) if keep_root else ()) + roots
        table = []
        for candidates in choices:
            kept = {}
            best_path = float('inf')
            for pair in sorted(candidates):
                if pair[1] < best_path:
                    kept[pair] = candidates[pair]
                    best_path = pair[1]
            table.append(kept)
        levels.append(table)
    return levels


def optimum(table, budget):
    return min((path_cost, count, roots) for count, states in enumerate(table[:budget + 1])
               for (_, path_cost), roots in states.items())


def small_tree_oracle(height, table):
    # A different formulation enumerates the individual sibling leaves. A leaf
    # is free precisely when a cached ancestor lies entirely on the sibling side.
    n = 1 << height
    stored = [None] + [z3.Bool(f'stored_{height}_{i}') for i in range(1, 2 * n)]
    counts = []
    for target in range(n, 2 * n):
        costs = []
        for leaf in range(n, 2 * n):
            if leaf == target:
                continue
            u, v = leaf, target
            covering = []
            while u != v:
                covering.append(stored[u])
                u //= 2
                v //= 2
            costs.append(z3.If(z3.Or(*covering), 0, 1))
        counts.append(z3.Sum(costs))
    for budget in range(min(6, n) + 1):
        predicted = optimum(table, budget)[0]
        solver = z3.Solver()
        solver.set(timeout=60000)
        solver.add(z3.Sum([z3.If(b, 1, 0) for b in stored[1:]]) <= budget)
        solver.add(*[c <= predicted for c in counts])
        require(solver.check() == z3.sat, ('unattainable oracle bound', height, budget))
        solver.add(*[c < predicted for c in counts])
        require(solver.check() == z3.unsat, ('unproved lower bound', height, budget))
    return min(6, n) + 1


def fixture_replay(roots):
    # An indexing fixture with 16-byte nodes. The digest is deliberately local
    # to the fixture. No timing or FIPS signature claim uses these hash calls.
    def digest(data):
        return hashlib.sha256(data).digest()[:16]

    def leaf_value(path):
        return digest(b'leaf' + path.encode('ascii'))

    def parent_value(left, right):
        return digest(b'node' + left + right)

    complete = {}
    for depth in range(HEIGHT, -1, -1):
        for index in range(1 << depth):
            path = format(index, f'0{depth}b') if depth else ''
            complete[path] = (leaf_value(path) if depth == HEIGHT else
                              parent_value(complete[path + '0'], complete[path + '1']))
    cache = {path: complete[path] for path in roots}

    def rebuild(path):
        if path in cache:
            return cache[path], 0
        if len(path) == HEIGHT:
            return leaf_value(path), 1
        left, lc = rebuild(path + '0')
        right, rc = rebuild(path + '1')
        return parent_value(left, right), lc + rc

    work = []
    for index in range(1 << HEIGHT):
        path = format(index, f'0{HEIGHT}b')
        value = leaf_value(path)
        leaves = 0
        while path:
            left_child = path[-1] == '0'
            path = path[:-1]
            sibling, cost = rebuild(path + ('1' if left_child else '0'))
            value = parent_value(value, sibling) if left_child else parent_value(sibling, value)
            leaves += cost
        require(value == complete[''], ('authentication path', index))
        work.append(leaves)
    return max(work)


def sponsor_replay():
    # Serialize the incremental parts of an ordinary key-path input. Counts of
    # inputs stay in the one-byte CompactSize range. Marker and flag pre-exist.
    def incremental_weight(signature_size):
        stripped_input = bytes(32) + bytes(4) + b'\x00' + bytes(4)
        witness = bytes([1, signature_size]) + bytes(signature_size)
        return 4 * len(stripped_input) + len(witness)

    default = incremental_weight(64)
    explicit = incremental_weight(65)
    first, second = z3.Ints('first_sighash_byte second_sighash_byte')
    solver = z3.Solver()
    solver.add(first >= 0, first <= 1, second >= 0, second <= 1)
    total = 2 * default + (explicit - default) * (first + second)
    solver.push()
    solver.add(total > 462)
    require(solver.check() == z3.unsat, '462 WU cap')
    solver.pop()
    solver.add(total > 461)
    require(solver.check() == z3.sat, '461 WU control')
    require((2 * default, default + explicit, 2 * explicit) == (460, 461, 462), 'Core weight replay')
    dataset = ROOT / 'benchmarks/reserve_r61_independent_sponsors.json'
    availability = 'prior Turn 1024 receipt only'
    if dataset.is_file():
        require(sha256(dataset) == SPONSOR_HASH, 'Turn 1024 dataset digest mismatch')
        availability = 'local dataset matched Turn 1024 SHA-256'
    return {'two_default_wu': 2 * default, 'mixed_wu': default + explicit,
            'two_explicit_wu': 2 * explicit, 'core_receipt': availability}


def archive(result):
    rows = result['budgets']
    minimum = result['minimum_roots_for_31']
    marker = '// release-slh-public-root-cache-minimum-v1'
    summary = ', '.join(f"{row['budget_bytes']} B gives {row['worst_sibling_leaves']}" for row in rows)
    section = '\n'.join([marker, '== Public cache size and SLH-DSA authentication paths', '',
        f'For the 512-leaf top tree of SLH-DSA-SHA2-128s, {minimum} stored public subtree roots ({16 * minimum} bytes) are necessary and sufficient to regenerate at most 31 sibling leaves for every signing position in the subtree-root cache model. The count excludes the selected WOTS+ leaf, the transient path buffer, indexing metadata and signature generation.', '',
        'Worst-case sibling leaves by public cache budget, in bytes: ' + summary + '. The search permits nested roots and unequal subtree sizes. Each placement used for these figures reconstructed the fixture root at all 512 positions. Exact enumeration retains the cost of rebuilding a whole subtree and the maximum cost of a path within it. An independent Z3 encoding checks the smaller trees.', '',
        'Turn 1022 measured paired median signing savings of 16.489 ms and 16.365 ms with its 256-byte cache on two host keys. Eight 7,856-byte signatures matched byte for byte. The leaf counts above do not predict physical-wallet latency.', '',
        'For the frozen SIT-BIP-0412 R6.1 candidate, two Taproot sponsor inputs add 460 WU with two default signatures, 461 WU with mixed signatures and 462 WU with two explicit signatures. Turn 1024 mined the explicit pair in both orders on Bitcoin Core 28. The escrow was a key-path fixture. SIT-BIP-0412 and SIT-BIP-0413 remain under review at this checkpoint.',
        '// end release-slh-public-root-cache-minimum-v1', ''])
    original = DRAFT.read_bytes()
    addition = section.encode('utf-8')
    if marker.encode() in original:
        require(addition in original, 'archive marker already has different content')
        return 'already recorded'
    candidate = None
    try:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
            candidate = Path(f.name)
            f.write(original + b'\n\n' + addition)
        with tempfile.TemporaryDirectory() as tmp:
            preview = Path(tmp) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(preview)], check=True)
            require(preview.read_bytes().startswith(b'%PDF-'), 'draft preview')
        require(DRAFT.read_bytes() == original, 'archival draft changed during typesetting')
        shutil.copymode(DRAFT, candidate)
        os.replace(candidate, DRAFT)
    finally:
        if candidate is not None:
            candidate.unlink(missing_ok=True)
    return 'typeset and recorded'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    require(sha256(public) == PUBLIC_HASH, 'public v0.7 digest')
    levels = frontier(HEIGHT, MAX_ROOTS)
    oracle_cases = sum(small_tree_oracle(h, levels[h]) for h in (1, 2, 3))
    full = levels[-1]
    minimum = next(k for k in range(MAX_ROOTS + 1) if optimum(full, k)[0] <= 31)
    rows = []
    for budget in sorted({0, 4, 8, 12, 15, 16, minimum - 1, minimum}):
        cost, count, roots = optimum(full, budget)
        require(len(set(roots)) == count, 'placement cardinality')
        require(fixture_replay(roots) == cost, ('full-tree replay', budget))
        rows.append({'budget_bytes': 16 * budget, 'stored_roots': count,
                     'worst_sibling_leaves': cost, 'root_paths': list(roots)})
    require(optimum(full, 0)[0] == 511, 'uncached baseline')
    require(fixture_replay(tuple(format(i, '04b') for i in range(16))) == 31,
            'Turn 1022 uniform-cache geometry')
    result = {'status': 'PASS', 'minimum_roots_for_31': minimum, 'budgets': rows,
              'small_tree_z3_budget_cases': oracle_cases, 'positions_per_placement': 512,
              'sit_bip_0412': sponsor_replay(), 'public_v07_sha256': PUBLIC_HASH,
              'scope': 'Immutable complete public subtree roots; equal leaf costs; all signing positions. Hash fixtures check indexing. Host time, firmware RAM and leakage require measurements.'}
    if args.archive:
        result['archive'] = archive(result)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
