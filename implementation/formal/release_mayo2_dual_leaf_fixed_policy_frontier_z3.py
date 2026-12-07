"""Compare optional Falcon/MAYO leaves with the cheaper uniform funding policy.

Run from any directory. The archived text is deterministic. Fresh signatures test
stock authorization framing. The 32-byte path charge comes from the T2662 Core
control. This verifier does not execute proposed tapscript rules.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from functools import lru_cache

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
N = 64
FALCON = 'Falcon-padded-512'
MAYO = 'MAYO-2'
MARKER = '// release-mayo2-dual-leaf-both-fixed-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def compact_size(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    raise ValueError('item exceeds fixture range')


def authorization(sig, key_or_ref):
    return b'\x02' + compact_size(len(sig)) + sig + compact_size(len(key_or_ref)) + key_or_ref


def stock_profile(name):
    message = hashlib.sha256(b'Sitoshi dual-leaf framing control v1').digest()
    with oqs.Signature(name) as signer:
        pk = signer.generate_keypair()
        sig = signer.sign(message)
        require(signer.verify(message, sig, pk), name + ' framing control failed')
    return len(authorization(sig, pk)), len(authorization(sig, b'\x00'))


def group_cost(profile, size):
    first, following = profile
    return first + (size - 1) * following


def replay_controls(falcon, mayo):
    # T2658 counts authorization items. T2662 measures complete transactions.
    for profile, full, referenced in ((falcon, 100480, 43906), (mayo, 203008, 18481)):
        require(N * profile[0] == full, 'T2658 repeated full disclosures differ')
        require(group_cost(profile, N) == referenced, 'T2658 reference control differs')
    fixed_f, fixed_m, dual_f, dual_m = 58921, 33496, 60969, 35544
    path_total = dual_f - fixed_f
    require(path_total == dual_m - fixed_m == 2048, 'T2662 unequal path charges')
    path, remainder = divmod(path_total, N)
    require(remainder == 0 and path == 32, 'T2662 path unit differs')
    delta = lambda size: group_cost(mayo, size) - group_cost(falcon, size)
    require(delta(N) == fixed_m - fixed_f, 'T2662 fixed-policy difference differs')
    fixed_cross = next(n for n in range(1, N + 1) if delta(n) < 0)
    dual_cross = next(n for n in range(1, N + 1) if delta(n) + path * n < 0)
    require((fixed_cross, dual_cross) == (5, 6), 'T2662 crossover differs')
    return path


def partition_bounds(falcon, mayo, path):
    delta = [0] + [group_cost(mayo, n) - group_cost(falcon, n) for n in range(1, N + 1)]

    @lru_cache(None)
    def bounds(inputs, keys):
        if keys == 1:
            saving = min(0, delta[inputs])
            return saving, saving
        candidates = []
        for size in range(1, inputs - keys + 2):
            low, high = bounds(inputs - size, keys - 1)
            choice = min(0, delta[size])
            candidates.append((low + choice, high + choice))
        return min(row[0] for row in candidates), max(row[1] for row in candidates)

    result = {}
    for keys in range(1, N + 1):
        # Each uniform policy pays one disclosure per key and a reference on every other input.
        fixed_difference = keys * (mayo[0] - falcon[0]) + (N - keys) * (mayo[1] - falcon[1])
        common = N * path - min(0, fixed_difference)
        low, high = bounds(N, keys)
        result[keys] = (common + low, common + high)
    require([k for k, (low, _) in result.items() if low < 0] == list(range(3, 56)), 'strict-win range differs')
    require(all(high >= 0 for _, high in result.values()), 'a key count guarantees a strict win')
    return result


def prove_frontier(falcon, mayo, path):
    slope = mayo[1] - falcon[1]
    intercept = mayo[0] - falcon[0] - slope
    require((intercept, slope) == (2031, -429), 'unexpected authorization grammar')
    # The first four group sizes favor Falcon. All larger groups favor MAYO.
    small = z3.IntVector('groups_at_sizes_1_to_4', 4)
    large, large_inputs = z3.Ints('large_groups large_inputs')
    keys = sum(small) + large
    small_inputs = sum((j + 1) * count for j, count in enumerate(small))
    constraints = [count >= 0 for count in small] + [large >= 0, large_inputs >= 5 * large, large_inputs <= N * large, small_inputs + large_inputs == N]
    # Every feasible (large, large_inputs) can be realized by giving each group
    # five inputs and assigning the remainder to one of those groups.
    falcon_advantage = sum((intercept + slope * (j + 1)) * count for j, count in enumerate(small))
    mayo_advantage = -intercept * large - slope * large_inputs
    delta_fixed = intercept * keys + slope * N
    dual_vs_falcon = N * path - mayo_advantage
    vs_best = dual_vs_falcon - z3.If(delta_fixed < 0, delta_fixed, 0)
    lemmas = {
        'gain_against_both_requires_each_side_to_repay_the_path': (vs_best < 0) != z3.And(falcon_advantage > N * path, mayo_advantage > N * path),
        'outside_3_to_55_no_strict_win': z3.And(z3.Or(keys < 3, keys > 55), vs_best < 0),
    }
    for label, counterexample in lemmas.items():
        solver = z3.Solver()
        solver.add(*constraints, counterexample)
        require(solver.check() == z3.unsat, 'unproved lemma ' + label)
    # Independent constructive checks for both existential statements. These
    # check actual integer partitions, including the two endpoints of the range.
    def difference(sizes):
        values = [intercept + slope * n for n in sizes]
        return N * path + sum(min(0, v) for v in values) - min(0, sum(values))
    for k in range(1, N + 1):
        q, r = divmod(N, k)
        require(difference([q + 1] * r + [q] * (k - r)) >= 0, 'balanced counterexample missing')
        if 3 <= k <= 55:
            require(difference([N - k + 1] + [1] * (k - 1)) < 0, 'concentrated witness missing')
    return list(lemmas)


def signed_example(sizes, path):
    require(sum(sizes) == N and min(sizes) >= 1, 'invalid signed partition')
    totals = {FALCON: 0, MAYO: 0}
    selected = 0
    first_index = 0
    for size in sizes:
        costs = {}
        for name in totals:
            with oqs.Signature(name) as signer:
                pk = signer.generate_keypair()
                with oqs.Signature(name) as verifier:
                    cost = 0
                    for offset in range(size):
                        index = first_index + offset
                        message = hashlib.sha256(b'Sitoshi dual-leaf payment fixture v1' + bytes(sizes) + bytes([index])).digest()
                        sig = signer.sign(message)
                        require(verifier.verify(message, sig, pk), 'stock verification failed')
                        cost += len(authorization(sig, pk if offset == 0 else bytes([first_index])))
                costs[name] = cost
                totals[name] += cost
        selected += min(costs.values())
        first_index += size
    dual = selected + N * path
    return {'group_sizes': sizes, 'verified_signatures': 2 * N, 'dual_minus_fixed_Falcon_WU': dual - totals[FALCON], 'dual_minus_fixed_MAYO_WU': dual - totals[MAYO], 'dual_minus_cheaper_fixed_WU': dual - min(totals.values())}


def check_manifest():
    rows = (RELEASES / 'SHA256SUMS.txt').read_text().splitlines()
    digests = {}
    for row in rows:
        if not row.strip() or row.lstrip().startswith('#'):
            continue
        name = re.search(r'Sitoshi-PQ-BTC-v\d+\.\d+\.pdf', row)
        digest = re.search(r'(?<![0-9a-fA-F])[0-9a-fA-F]{64}(?![0-9a-fA-F])', row)
        require(name and digest and name.group() not in digests, 'malformed or duplicate release manifest row')
        digests[name.group()] = digest.group().lower()
    files = {p.name for p in RELEASES.glob('Sitoshi-PQ-BTC-v*.pdf')}
    require(files == set(digests) and 'Sitoshi-PQ-BTC-v1.3.pdf' in files, 'manifest coverage differs')
    for name, digest in digests.items():
        require(hashlib.sha256((RELEASES / name).read_bytes()).hexdigest() == digest, name + ' hash mismatch')
    return len(files)


def archive(section):
    before = DRAFT.read_bytes()
    section_bytes = section.encode('utf-8')
    if MARKER.encode() in before:
        require(before.count(MARKER.encode()) == 1 and section_bytes in before, 'existing section differs')
        return 'identical section already archived'
    pending = before.rstrip(b'\r\n') + b'\n\n' + section_bytes + b'\n'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.both-fixed-', suffix='.typ', delete=False) as handle:
        preview = Path(handle.name)
    try:
        preview.write_bytes(pending)
        with tempfile.TemporaryDirectory() as directory:
            pdf = Path(directory) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(preview), str(pdf)], cwd=ROOT, check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'missing Typst preview')
        require(DRAFT.read_bytes() == before, 'draft changed during preview')
        shutil.copymode(DRAFT, preview)
        os.replace(preview, DRAFT)
    finally:
        preview.unlink(missing_ok=True)
    return 'preview compiled and section archived'


def main():
    falcon, mayo = stock_profile(FALCON), stock_profile(MAYO)
    path = replay_controls(falcon, mayo)
    bounds = partition_bounds(falcon, mayo, path)
    lemmas = prove_frontier(falcon, mayo, path)
    examples = [signed_example([5] * 12 + [4], path), signed_example([52] + [1] * 12, path)]
    require([e['dual_minus_fixed_Falcon_WU'] for e in examples] == [680, -18229], 'T2663 signed controls differ')
    require([e['dual_minus_cheaper_fixed_WU'] for e in examples] == [1733, -17176], 'two-policy signed boundary differs')
    manifest_count = check_manifest()
    section = '\n'.join([MARKER, '== When two spending paths beat both fixed policies', '', 'Consider 64 inputs with one signature per input. Each key is disclosed once, and later inputs using it carry a one-byte reference. A wallet that enrolls both algorithms pays 32 extra witness bytes on every input for the Merkle sibling. The full payment therefore needs 2,048 WU of savings to break even.', '', 'For a group of n inputs sharing one key, fixed MAYO-2 costs 2,031 minus 429 times n WU more than fixed padded Falcon-512. Groups of up to four favor Falcon. Groups of five or more favor MAYO-2. To beat both uniform funding policies, the savings from choosing Falcon in the small groups and the savings from choosing MAYO-2 in the large groups must each exceed 2,048 WU.', '', 'Across 64 inputs, a distribution that beats both fixed policies exists for every key count from 3 through 55. Every key count also admits a distribution where keeping both leaves fails to save weight. With 13 keys, twelve groups of five and one of four cost 1,733 WU more than the cheaper fixed policy. One group of 52 and twelve singletons saved 17,176 WU against the cheaper fixed policy. Fixed MAYO-2 was the cheaper uniform choice in both examples.', '', 'The comparison assumes equal-length leaf scripts, one shared algorithm choice per key group and the witness framing measured in Turns 2658 and 2662. The signed replay verifies stock signatures on synthetic digests and checks the two fixed-Falcon differences from Turn 2663. The result covers serialized witness weight. Consensus activation and R6.5 timing remain under review.'])
    draft_status = archive(section)
    print(json.dumps({'status': 'passed', 'uniform_fixed_comparators': [FALCON, MAYO], 'strict_win_possible_key_counts_inclusive': [3, 55], 'guaranteed_strict_win_key_counts': [], 'partition_bounds_WU_by_key_count': bounds, 'z3_unsat': lemmas, 'signed_examples': examples, 'manifest_pdfs_checked': manifest_count, 'draft': draft_status}, sort_keys=True))


if __name__ == '__main__':
    main()
