"""Bound the chance that the R7.9 joint opening alone fits 30 KiB.

Model the Turn 1273 encoding as a binary Merkle tree over 2^17 groups.
Each opened group supplies four base-field trace values and four degree-10
mask values. Count each distinct group and each frontier hash once. Omit
roots, framing, and every other proof component to favor the encoding.
The probability calculations concern one uniform query draw. They make
no assumption about an actual Fiat-Shamir transcript or a prover's retries.
"""
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
HEIGHT = 17
GROUPS = 1 << HEIGHT
QUERIES = 121
GROUP_BYTES = 4 * (4 + 40)
HASH_BYTES = 32
LIMIT = 30 * 1024
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
# Seed, distinct groups, separate opening bytes, joint opening bytes.
POD_ROWS = [(3701, 121, 92912, 57104), (3702, 121, 92464, 56880),
            (3703, 121, 93936, 57616), (3704, 121, 93808, 57552)]
REPLAYS = {
    'implementation/formal/release_slh128s_complete_fors_floor_z3.py':
        'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186',
    'specs/drafts/sit_bip_0501_r7_9_extension_mask_oracle.py':
        '2f8b5e27bd3e4c9e2fc317abc324697169781b229a7d0a224c7ad598418cbf57',
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_recorded_sizes():
    panels = []
    for seed, count, separate, joint in POD_ROWS:
        values = GROUP_BYTES * count
        hashes, remainder = divmod(joint - values, HASH_BYTES)
        assert remainder == 0 and hashes > 0
        assert separate == values + 2 * HASH_BYTES * hashes
        assert joint > LIMIT
        panels.append({'seed': seed, 'value_bytes': values, 'frontier_hashes': hashes,
                       'joint_bytes': joint, 'saved_bytes': separate - joint})
    return panels


def explicit_frontier(leaves, height):
    nodes = set(leaves)
    hashes = 0
    for _ in range(height):
        hashes += sum((node ^ 1) not in nodes for node in nodes)
        nodes = {node >> 1 for node in nodes}
    assert nodes == {0}
    return hashes


def frontier(levels):
    # Every occupied parent has two children. Each unoccupied child needs a hash.
    return sum(2 * left - right for left, right in zip(levels, levels[1:]))


def ceil_div(x, y):
    return (x + y - 1) // y


def minimum_levels(height, leaves, cut, buckets):
    # Minimum occupied nodes at each depth given the counts at cut and leaf.
    # These minima coexist: each adjacent count is between its parent count
    # and twice that count, so a binary subtree can realize the whole sequence.
    return [ceil_div(buckets, 1 << (cut - i)) if i < cut else
            max(buckets, ceil_div(leaves, 1 << (height - i)))
            for i in range(height + 1)]


def favorable_set_bound(height, leaves, hash_limit):
    # At depth d, any fitting set must lie in at most k buckets. Count all
    # leaf sets in each union of k buckets and permit overcount across unions.
    # Taking the smallest upper bound across cuts needs no independence.
    domain = 1 << height
    total = math.comb(domain, leaves)
    best, certificate = total, None
    for cut in range(1, height):
        buckets = 1 << cut
        capacity = domain // buckets
        first = ceil_div(leaves, capacity)
        lo, hi = first - 1, min(leaves, buckets) + 1
        while hi - lo > 1:
            probe = (lo + hi) // 2
            if frontier(minimum_levels(height, leaves, cut, probe)) <= hash_limit:
                lo = probe
            else:
                hi = probe
        if lo < first:
            return 0, (cut, lo)
        count = math.comb(buckets, lo) * math.comb(lo * capacity, leaves)
        if count < best:
            best, certificate = count, (cut, lo)
    return best, certificate


def check_small_trees():
    height = 3
    domain = 1 << height
    tested = 0
    for leaves in range(1, domain + 1):
        fixtures = []
        observed_min = {}
        for subset in itertools.combinations(range(domain), leaves):
            levels = [len({x >> (height - i) for x in subset}) for i in range(height + 1)]
            actual = explicit_frontier(subset, height)
            assert actual == frontier(levels)
            fixtures.append(actual)
            for cut in range(1, height):
                key = (cut, levels[cut])
                observed_min[key] = min(actual, observed_min.get(key, actual))
            tested += 1
        for (cut, buckets), actual in observed_min.items():
            assert frontier(minimum_levels(height, leaves, cut, buckets)) == actual
        for budget in range(-1, domain + 1):
            bound, _ = favorable_set_bound(height, leaves, budget)
            assert sum(h <= budget for h in fixtures) <= bound <= len(fixtures)
    assert tested == 255
    return tested


def prove_cut(cut, cap, hash_limit):
    levels = z3.IntVector('occupied', HEIGHT + 1)
    solver = z3.Solver()
    solver.add(levels[0] == 1, levels[HEIGHT] == QUERIES)
    for i in range(HEIGHT):
        solver.add(levels[i] <= levels[i + 1], levels[i + 1] <= 2 * levels[i])
    solver.add(frontier(levels) <= hash_limit)
    for condition, expected in [(levels[cut] == cap, z3.sat),
                                (levels[cut] > cap, z3.unsat)]:
        solver.push()
        solver.add(condition)
        assert solver.check() == expected
        solver.pop()


def whole_bits(numerator, denominator):
    # Largest b for which numerator / denominator <= 2^-b.
    assert 0 < numerator <= denominator
    bits = denominator.bit_length() - numerator.bit_length()
    if numerator << bits > denominator:
        bits -= 1
    assert numerator << bits <= denominator < numerator << (bits + 1)
    return bits


def sampling_bounds():
    # onto[m] counts ordered query words using every member of a fixed m-set.
    onto = [1] + [0] * QUERIES
    for _ in range(QUERIES):
        onto = [0] + [m * (onto[m] + onto[m - 1]) for m in range(1, QUERIES + 1)]
    total_words = GROUPS ** QUERIES
    counted_words = favorable_words = 0
    distinct_result = None
    for leaves in range(1, QUERIES + 1):
        total_sets = math.comb(GROUPS, leaves)
        hash_limit = (LIMIT - GROUP_BYTES * leaves) // HASH_BYTES
        favorable, cut = favorable_set_bound(HEIGHT, leaves, hash_limit)
        counted_words += total_sets * onto[leaves]
        favorable_words += favorable * onto[leaves]
        if leaves == QUERIES:
            assert cut is not None and 0 < favorable < total_sets
            prove_cut(*cut, hash_limit)
            distinct_result = {'cut_depth': cut[0], 'max_occupied_at_cut': cut[1],
                               'hash_budget': hash_limit,
                               'probability_upper_bound_bits': whole_bits(favorable, total_sets)}
    assert counted_words == total_words and 0 < favorable_words < total_words
    clustered = GROUP_BYTES * QUERIES + HASH_BYTES * explicit_frontier(range(QUERIES), HEIGHT)
    assert clustered <= LIMIT
    return {'distinct': distinct_result, 'iid_probability_upper_bound_bits':
            whole_bits(favorable_words, total_words), 'contiguous_control_bytes': clustered}


def replay_sources():
    # Several repository verifiers can write a dataset or preview when invoked.
    # Give the replays a disposable copy so their outputs stay out of other lanes.
    with tempfile.TemporaryDirectory() as directory:
        scratch = Path(directory)
        for name in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT / name, scratch / name, ignore=shutil.ignore_patterns('__pycache__'))
        for name, expected in REPLAYS.items():
            assert digest(scratch / name) == expected, name
            run = subprocess.run([sys.executable, name], cwd=scratch, capture_output=True,
                                 text=True, timeout=120)
            if run.returncode:
                raise RuntimeError(f'{name} exited {run.returncode}\n{(run.stdout + run.stderr)[-2400:]}')
    return dict(REPLAYS)


def archive(bounds):
    target = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = target.read_bytes()
    distinct = bounds['distinct']
    heading = '= SR-1 shared Merkle opening and the recovery size target'
    section = '\n\n' + heading + '\n\n' + (
        'Turn 1273 measured joint openings of 57,104, 56,880, 57,616 and 57,552 bytes for seeds 3701 through 3704. '
        'Each carried 21,296 bytes of trace and mask values. Sharing their authentication paths saved 35,584 to 36,320 bytes. '
        'Even the smallest opening exceeded 30,720 bytes by 26,160 bytes before any other recovery-proof data.\n\n'
        f'For one uniformly drawn set of 121 distinct groups, the probability that this encoding fits 30,720 bytes is at most 2^(-{distinct["probability_upper_bound_bits"]}). '
        f'With 121 independent uniform draws and repeated groups transmitted once, the upper bound is 2^(-{bounds["iid_probability_upper_bound_bits"]}). '
        f'The distinct-group budget allows {distinct["hash_budget"]} authentication hashes. Z3 verified that any fitting tree occupies at most {distinct["max_occupied_at_cut"]} buckets at depth {distinct["cut_depth"]}. '
        f'A contiguous control fits in {bounds["contiguous_control_bytes"]} bytes. These bounds concern one draw in the specified binary tree. Fiat-Shamir query selection, commitment ordering, seed linkage and complete proof size remain open.\n\n'
        'Turn 1274 separately checked fixed numerical openings. A one-row change required 484 trace-mask coefficients across 121 distinct groups and four coefficients when one group was repeated. The check matched all ten coordinates of the composition polynomial at 49,152 coefficient slots each. Full-transcript privacy remains under review.\n')
    addition = section.encode('utf-8')
    if heading.encode() in original:
        assert addition in original, 'existing archive section differs'
        return 'already recorded'
    with tempfile.TemporaryDirectory(dir=target.parent) as directory:
        # Keep the preview source beside the draft to preserve relative includes.
        with tempfile.NamedTemporaryFile(dir=target.parent, suffix='.typ', delete=False) as temp:
            preview = Path(temp.name)
        try:
            preview.write_bytes(original + addition)
            shutil.copymode(target, preview)
            pdf = Path(directory) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(preview), str(pdf)],
                           cwd=ROOT, check=True, timeout=90)
            assert pdf.read_bytes()[:5] == b'%PDF-'
            assert target.read_bytes() == original, 'draft changed during preview'
            os.replace(preview, target)
        finally:
            preview.unlink(missing_ok=True)
    return 'recorded after preview'


def main():
    assert digest(ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf') == PUBLIC_HASH
    panels = check_recorded_sizes()
    small = check_small_trees()
    bounds = sampling_bounds()
    replays = replay_sources()
    result = {'status': 'PASS', 'turn_1273_accounting': panels, 'sampling': bounds,
              'exhaustive_small_tree_subsets': small, 'source_replays': replays,
              'public_v07_sha256': PUBLIC_HASH, 'z3': z3.get_version_string(),
              'archive': archive(bounds)}
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
