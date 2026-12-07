"""Recover a small unordered script tree from known leaf hashes and its direct root."""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from functools import cache
from pathlib import Path

from z3 import Int, Or, Solver, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
REFERENCE = ROOT / 'specs/drafts/sit_bip_0002_wallet_tree_topology_backup.py'
PROFILES = {8: [1, 2, 3, 4, 6, 6, 6, 6], 9: [1, 2, 3, 4, 5, 7, 7, 7, 7]}
MARK = '// release-wallet-lost-topology-root-search-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def tagged(tag, payload):
    prefix = digest(tag)
    return digest(prefix + prefix + payload)


BRANCH = hashlib.sha256(digest(b'TapBranch') * 2)


def branch(a, b):
    state = BRANCH.copy()
    state.update(a + b if a < b else b + a)
    return state.digest()


def replay_reference():
    run = subprocess.run([sys.executable, str(REFERENCE)], cwd=ROOT, check=True, capture_output=True, text=True)
    report = json.loads(run.stdout.strip())
    require(report['status'] == 'passed', 'T2613 replay status')
    fixtures = {row['leaves']: row for row in report['funded_fixtures']}
    for n, depths in PROFILES.items():
        row = fixtures[n]
        require(row['topology_B'] == 3 and row['depths'] == depths and row['exact_controls_restored'] == n, 'T2613 funded fixture')
    return {str(n): fixtures[n]['funded_script_hex'] for n in PROFILES}


@cache
def tree_count(n):
    # Adding a labeled leaf to a tree of n-1 leaves gives one attachment
    # above each existing node, including its root. Erasing that leaf inverts it.
    return 1 if n == 1 else (2 * n - 3) * tree_count(n - 1)


@cache
def splits(mask):
    # Exactly one child contains the least label. This fixes the child order.
    first = mask & -mask
    rest = mask ^ first
    sub = rest
    result = []
    while sub:
        result.append((mask ^ sub, sub))
        sub = (sub - 1) & rest
    return tuple(result)


def prove_indexing():
    index = Int('local_index')
    cases = set()
    for n in range(2, 10):
        total = 0
        for left, right in splits((1 << n) - 1):
            a, b = tree_count(left.bit_count()), tree_count(right.bit_count())
            total += a * b
            cases.add((a, b))
        require(total == tree_count(n), 'split count differs from leaf insertion count')
    for a, b in sorted(cases):
        solver = Solver()
        solver.add(index >= 0, index < a * b)
        q, r = index / b, index % b
        solver.add(Or(q < 0, q >= a, r < 0, r >= b, q * b + r != index))
        require(solver.check() == unsat, 'split index escaped its child ranges')
    return len(cases)


def tree_at(mask, index):
    require(0 <= index < tree_count(mask.bit_count()), 'rank outside tree family')
    if mask.bit_count() == 1:
        return mask.bit_length() - 1
    for left, right in splits(mask):
        width = tree_count(right.bit_count())
        length = tree_count(left.bit_count()) * width
        if index < length:
            a, b = divmod(index, width)
            return tree_at(left, a), tree_at(right, b)
        index -= length
    raise AssertionError('rank was not covered')


def witness_paths(tree, leaves):
    # Independent serializer for both the funding fixture and the recovered tree.
    if isinstance(tree, int):
        return leaves[tree], {tree: ()}
    a, paths_a = witness_paths(tree[0], leaves)
    b, paths_b = witness_paths(tree[1], leaves)
    parent = tagged(b'TapBranch', b''.join(sorted((a, b))))
    return parent, {**{k: v + (b,) for k, v in paths_a.items()}, **{k: v + (a,) for k, v in paths_b.items()}}


def recover_fixture(n):
    # Distinct OP_RETURN fixture scripts. Recovery uses only their leaf hashes.
    scripts = [bytes([0x6a, 1, i]) for i in range(n)]
    leaves = [tagged(b'TapLeaf', bytes([0xc0, len(s)]) + s) for s in scripts]
    require(len(set(leaves)) == n, 'duplicate leaves')
    tree = ((n - 4, n - 3), (n - 2, n - 1))
    for label in reversed(range(n - 4)):
        tree = (label, tree)
    target, expected_paths = witness_paths(tree, leaves)
    require(sorted(map(len, expected_paths.values())) == PROFILES[n], 'wrong fixture depths')
    absent = digest(b'Sitoshi absent root control' + bytes([n]))
    require(absent != target, 'control equals funding root')
    mask = (1 << n) - 1

    def enumerate_roots(group):
        if group.bit_count() == 1:
            yield leaves[group.bit_length() - 1]
            return
        for left, right in splits(group):
            left_roots, right_roots = pool(left), pool(right)
            for a in left_roots:
                for b in right_roots:
                    yield branch(a, b)

    @cache
    def pool(group):
        return tuple(enumerate_roots(group))

    started = time.process_time()
    matches = []
    absent_hits = 0
    count = 0
    try:
        for count, candidate in enumerate(enumerate_roots(mask), start=1):
            if candidate == target:
                matches.append(count - 1)
            if candidate == absent:
                absent_hits += 1
    finally:
        pool.cache_clear()
    elapsed = time.process_time() - started
    require(count == tree_count(n) and len(matches) == 1 and absent_hits == 0, 'full search or uniqueness check failed')
    rebuilt, paths = witness_paths(tree_at(mask, matches[0]), leaves)
    require(rebuilt == target and paths == expected_paths, 'restored path bytes differ')
    for label, path in paths.items():
        current = leaves[label]
        for sibling in path:
            current = branch(current, sibling)
        require(current == target, 'restored leaf does not open the target')
    return {'leaves': n, 'root_candidates': count, 'target_hits': len(matches), 'absent_root_hits': absent_hits, 'paths_recovered': len(paths), 'search_cpu_s': round(elapsed, 6)}


def archive(rows):
    import fcntl
    section = ('\n' + MARK + '\n== Restoring a lost wallet tree from its Merkle root\n\n'
               'Turn 2613 restored the spending paths of eight- and nine-leaf funded fixtures from three topology bytes. '
               'An independent recovery test discarded the topology field and kept all distinct leaf scripts and an independently authenticated tree root. '
               f'It compared all {rows[0]["root_candidates"]:,} candidate roots for eight leaves and all {rows[1]["root_candidates"]:,} for nine. '
               'Each search found exactly one matching tree, reproduced every original sibling path byte for byte, and found zero matches for a separate absent-root control. '
               'These counts cover unordered full binary trees on distinct labeled leaves. The search uses sorted TapBranch hashing. '
               'A wallet with only a tweaked Taproot output key would also need to check the output-key commitment for each candidate or obtain the authenticated tree root. '
               'The recovery test assumes the descriptor scripts survived and measures host computation. Physical signer performance and R6.5 verifier pricing remain open.\n')
    fd = os.open(DRAFT.parent, os.O_RDONLY)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        old = DRAFT.read_bytes()
        if MARK.encode() in old:
            require(section.encode() in old, 'archival entry differs')
            return 'already present'
        with tempfile.TemporaryDirectory(dir=DRAFT.parent) as temp:
            source = Path(temp) / 'preview.typ'
            # Preserve draft-relative imports by staging the source beside the draft.
            with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
                stage = Path(handle.name)
            try:
                stage.write_bytes(old + section.encode())
                shutil.copymode(DRAFT, stage)
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage), str(source.with_suffix('.pdf'))], cwd=ROOT, check=True)
                require(DRAFT.read_bytes() == old, 'draft changed during preview')
                os.replace(stage, DRAFT)
            finally:
                stage.unlink(missing_ok=True)
        return 'preview compiled and draft updated'
    finally:
        os.close(fd)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    replay = replay_reference()
    cases = prove_indexing()
    rows = [recover_fixture(n) for n in PROFILES]
    report = {'status': 'passed', 'T2613_replayed_funding_scripts': replay, 'z3_split_index_cases_unsat': cases, 'independent_direct_root_fixtures': rows, 'topology_backup_B': 0, 'scope': 'All distinct scripts and an authenticated Merkle root are available. Synthetic direct-root search; host process CPU time includes cache cleanup. No secret key recovery or physical verifier pricing.'}
    if args.archive:
        report['archival_draft'] = archive(rows)
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
