"""Recover public paths after one descriptor script is erased from a nine-leaf wallet."""
from functools import lru_cache, reduce
from hashlib import sha256
from operator import xor
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
REPLAYS = ('release_slh128s_single_word_batch_repair_z3.py', 'release_wallet_lost_topology_root_search_z3.py')
ALL = (1 << 9) - 1
EXPECTED_TREES = 2027025


def require(ok, message):
    if not ok:
        raise ValueError(message)


def tagged_prefix(name):
    tag = sha256(name).digest()
    return tag + tag


LEAF = tagged_prefix(b'TapLeaf')
BRANCH = tagged_prefix(b'TapBranch')


def leaf(script):
    require(len(script) < 253, 'fixture requires one-byte CompactSize')
    return sha256(LEAF + b'\xc0' + bytes([len(script)]) + script).digest()


def branch(a, b):
    return sha256(BRANCH + (a + b if a < b else b + a)).digest()


def parity(words):
    return reduce(xor, words, 0)


def complete(surviving_scripts, backup):
    require(len(backup) == 32 and len(surviving_scripts) == 8, 'requires one erasure from nine scripts')
    known = [leaf(s) for s in surviving_scripts]
    require(len(set(known)) == 8, 'repeated surviving digest')
    missing = parity(int.from_bytes(x, 'big') for x in [backup, *known]).to_bytes(32, 'big')
    require(missing not in known, 'reconstructed digest duplicates a survivor')
    return tuple(sorted([*known, missing]))


def check_erasure_identity():
    words = [z3.BitVec(f'leaf_{i}', 256) for i in range(9)]
    for i, word in enumerate(words):
        restored = parity(words) ^ parity(words[:i] + words[i + 1:])
        solver = z3.Solver()
        solver.set(timeout=15000)
        solver.add(restored != word)
        require(solver.check() == z3.unsat, f'erasure identity unproved for slot {i}')


def openings(tree, digests):
    if isinstance(tree, int):
        return digests[tree], {digests[tree]: ()}
    left, lp = openings(tree[0], digests)
    right, rp = openings(tree[1], digests)
    paths = {d: path + (right,) for d, path in lp.items()}
    paths.update({d: path + (left,) for d, path in rp.items()})
    return branch(left, right), paths


def find_trees(digests, targets):
    hits = {target: [] for target in targets}

    @lru_cache(None)
    def small(mask):
        return tuple(generate(mask))

    def generate(mask):
        if mask & (mask - 1) == 0:
            i = mask.bit_length() - 1
            yield digests[i], i
            return
        first = mask & -mask
        sub = (mask - 1) & mask
        while sub:
            if sub & first:
                a, b = sub, mask ^ sub
                if a.bit_count() > b.bit_count():
                    a, b = b, a
                lefts = small(a)
                rights = small(b) if b.bit_count() <= 4 else generate(b)
                for right, rt in rights:
                    for left, lt in lefts:
                        yield branch(left, right), (lt, rt)
            sub = (sub - 1) & mask

    count = 0
    for digest, tree in generate(ALL):
        count += 1
        if digest in hits:
            hits[digest].append(tree)
    require(count == EXPECTED_TREES, 'tree inventory mismatch')
    small.cache_clear()
    return hits, count


def run_fixture():
    scripts = tuple(b'\x20' + sha256(f'sitoshi-erasure-{i}'.encode()).digest() + b'\xac' for i in range(9))
    enrolled = tuple(map(leaf, scripts))
    backup = parity(int.from_bytes(d, 'big') for d in enrolled).to_bytes(32, 'big')
    shapes = [(((0, 1), (2, 3)), ((4, 5), (6, (7, 8)))), reduce(lambda a, b: (a, b), range(9))]
    fixtures = [openings(t, enrolled) for t in shapes]
    targets = {root for root, _ in fixtures}
    require(len(targets) == 2, 'funding fixture collision')
    # Each target stands for the 32-byte program of an independently supplied direct-root output.
    # Search can be shared only after each restore independently reconstructs the same multiset.
    cases = []
    for lost in range(9):
        survivors = scripts[:lost] + scripts[lost + 1:]
        cases.append((survivors, complete(survivors, backup)))
    pools = {pool for _, pool in cases}
    require(len(pools) == 1, 'erasure cases reconstructed different multisets')
    pool = pools.pop()
    hits, count = find_trees(pool, targets)
    checked = 0
    for root, expected_paths in fixtures:
        require(len(hits[root]) == 1, 'funded tree absent or ambiguous')
        actual_root, paths = openings(hits[root][0], pool)
        require(actual_root == root, 'funding root mismatch')
        for survivors, _ in cases:
            returned = {s: paths[leaf(s)] for s in survivors}
            require(len(returned) == 8, 'wrong number of returned scripts')
            for script, path in returned.items():
                d = leaf(script)
                require(path == expected_paths[d], 'sibling path differs from enrollment')
                require(reduce(branch, path, d) == root, 'path does not reopen funding output')
                checked += 1
    damaged = bytes([backup[0] ^ 1]) + backup[1:]
    bad_pool = complete(cases[0][0], damaged)
    bad_hits, bad_count = find_trees(bad_pool, targets)
    require(bad_count == count and not any(bad_hits.values()), 'damaged backup opened a fixture')
    try:
        complete(scripts[2:], backup)
    except ValueError:
        pass
    else:
        raise ValueError('two erasures admitted')
    require(checked == 144, 'incomplete path grid')
    return {'backup_B': len(backup), 'funded_trees': len(targets), 'erasures_per_tree': len(cases), 'surviving_paths_checked': checked, 'candidates_per_distinct_pool': count, 'distinct_pools_searched': 2, 'damaged_backup_root_matches': 0, 'z3_unsat_erasure_cases': 9}


def replay_archived(work):
    # The archived executables can edit the Typst source. Give both a private repository layout.
    for name in ('implementation', 'specs', 'benchmarks', 'site/data'):
        src = ROOT / name
        if src.exists():
            shutil.copytree(src, work / name, ignore=shutil.ignore_patterns('__pycache__', 'target'))
    for name in REPLAYS:
        subprocess.run([sys.executable, str(work / 'implementation/formal' / name)], cwd=work, check=True, timeout=300)


def update_archive(work, result):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    section = ('\n\n== Recovering surviving wallet paths after one script erasure\n\n'
               f'A nine-leaf wallet retained {result["backup_B"]} bytes by saving the bitwise XOR of its leaf hashes. With exactly one script erased, the eight surviving scripts and this field reconstructed the missing leaf hash. Z3 checked the identity at all nine positions for arbitrary 256-bit words. The erased script itself remains unavailable.\n\n'
               f'Two synthetic direct-root funding fixtures used different trees over the same nine distinct scripts. With zero saved topology bytes, the search examined {result["candidates_per_distinct_pool"]:,} candidates for the restored digest set. Each authenticated funding root selected a unique tree. Across 18 erasures, all {result["surviving_paths_checked"]} surviving paths matched their enrollment siblings byte for byte and reopened the funded root. A one-bit change to the backup produced zero matches on both fixtures. The benchmark shared a search across identical reconstructed digest sets.\n\n'
               'This wallet backup assumes the original leaf count and an independently authenticated direct-root output. Recovery returns public paths for scripts the wallet still has. Spending also requires the authorization for the chosen script.\n')
    marker = b'== Recovering surviving wallet paths after one script erasure'
    data = section.encode()
    if marker in original:
        require(original.count(marker) == 1 and data.strip() in original, 'conflicting archive entry')
        return 'already recorded'
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as f:
        staged = Path(f.name)
    try:
        staged.write_bytes(original + data)
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(work / 'preview.pdf')], cwd=ROOT, check=True, timeout=240)
        shutil.copymode(draft, staged)
        require(draft.read_bytes() == original, 'archive changed during preview compilation')
        os.replace(staged, draft)
    finally:
        staged.unlink(missing_ok=True)
    return 'preview compiled and section appended'


def main():
    check_erasure_identity()
    result = run_fixture()
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        replay_archived(work)
        result['archival_draft'] = update_archive(work, result)
    result.update(status='passed', archived_replays=list(REPLAYS), scope='Nine distinct known-at-enrollment scripts, one erasure, authenticated direct-root fixtures. Public path recovery only.')
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
