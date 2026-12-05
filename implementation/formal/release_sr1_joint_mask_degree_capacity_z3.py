"""Check joint mask capacity for two proposed SR-1 profiles. Run from repo root."""
import argparse
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
PRIOR = Path('implementation/formal/release_sr1_three_layer_mask_budget_z3.py')
EXTERNAL = Path('implementation/formal/release_slh128s_complete_fors_floor_z3.py')
EXTERNAL_HASH = 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186'
PUBLIC = Path('specs/releases/Sitoshi-PQ-BTC-v0.7.pdf')
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
TITLE = 'Joint degree and mask capacity for SR-1 recovery'
TRACE = 32768
DIMENSION = 36864
DOMAIN = 262144
GROUP_SIZE = 64


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_replay(root, relative):
    result = subprocess.run([sys.executable, str(relative)], cwd=root, capture_output=True, text=True, timeout=900)
    if result.returncode:
        raise RuntimeError(f'{relative} exited {result.returncode}\n{result.stdout[-2500:]}\n{result.stderr[-2500:]}')
    return result.stdout


def prior_result(output):
    decoder = json.JSONDecoder()
    for line_start in output.splitlines(keepends=True):
        candidate = line_start.lstrip()
        if candidate.startswith('{'):
            try:
                obj, _ = decoder.raw_decode(candidate)
            except ValueError:
                continue
            if isinstance(obj, dict) and 'degrees' in obj and obj.get('status') == 'PASS':
                return obj
    # Some runners indent the JSON or follow it with a human-readable PASS line.
    for start in range(len(output)):
        if output[start] == '{':
            try:
                obj, _ = decoder.raw_decode(output, start)
            except ValueError:
                continue
            if isinstance(obj, dict) and 'degrees' in obj and obj.get('status') == 'PASS':
                return obj
    raise ValueError('Turn 1253 did not emit passing per-degree measurements')


def replay_sources():
    require(digest(ROOT / PUBLIC) == PUBLIC_HASH, 'public v0.7 checksum mismatch')
    require(digest(ROOT / EXTERNAL) == EXTERNAL_HASH, 'external replay source differs from Turn 1253')
    # Historical runners may update a draft. Confine their normal entry points to a private checkout.
    with tempfile.TemporaryDirectory(prefix='sr1-capacity-replay-') as tmp:
        stage = Path(tmp)
        for folder in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT / folder, stage / folder, ignore=shutil.ignore_patterns('__pycache__', 'target', '.git'))
        previous = prior_result(run_replay(stage, PRIOR))
        nested = previous.get('repository_replays', {}).get(EXTERNAL.as_posix(), {})
        if nested.get('exit') == 0 and nested.get('source_sha256') == EXTERNAL_HASH:
            external_mode = 'executed by Turn 1253 replay'
        else:
            run_replay(stage, EXTERNAL)
            external_mode = 'executed directly'
    return previous['degrees'], {'three_layer_source_sha256': digest(ROOT / PRIOR), 'external_source_sha256': EXTERNAL_HASH, 'external_exit': 0, 'external_replay': external_mode, 'public_v07_sha256': PUBLIC_HASH}


def occupancy(groups, width, draws, replacement):
    """Ordered point sequences classified by the number of groups they touch."""
    points = groups * width
    require(0 <= draws and (replacement or draws <= points), 'invalid sample size')
    counts = [1]
    total = 1
    for used in range(draws):
        updated = [0] * (min(used + 1, groups) + 1)
        for occupied, sequences in enumerate(counts):
            if sequences == 0:
                continue
            old_points = occupied * width - (0 if replacement else used)
            require(old_points >= 0, 'negative transition weight')
            updated[occupied] += sequences * old_points
            if occupied < groups:
                updated[occupied + 1] += sequences * (groups - occupied) * width
        total *= points - (0 if replacement else used)
        require(sum(updated) == total, 'occupancy mass lost')
        counts = updated
    return counts, total


def occupancy_controls():
    for groups, width, draws in ((1, 2, 2), (3, 2, 4), (2, 3, 6)):
        points = range(groups * width)
        for replacement in (False, True):
            counts, total = occupancy(groups, width, draws, replacement)
            observed = [0] * len(counts)
            sequences = itertools.product(points, repeat=draws) if replacement else itertools.permutations(points, draws)
            for sequence in sequences:
                observed[len({point // width for point in sequence})] += 1
            require(observed == counts and sum(observed) == total, 'exhaustive sampling control failed')


def power_two_bound(numerator, denominator):
    require(0 < numerator <= denominator, 'invalid probability')
    bits = denominator.bit_length() - numerator.bit_length()
    if numerator << bits > denominator:
        bits -= 1
    require((numerator << bits) <= denominator < (numerator << (bits + 1)), 'power-of-two certificate failed')
    return bits


def capacity_witness(rank, occupied, expected):
    masks = z3.Int('independent_mask_coefficients')
    solver = z3.Solver()
    solver.add(masks >= rank * occupied, TRACE + masks <= DIMENSION)
    actual = solver.check()
    require(actual == expected, f'capacity check at {occupied} groups returned {actual}')
    return str(actual)


def check_profile(degree, queries, rows):
    by_paths = {row['paths']: row for row in rows}
    rank = by_paths[1]['independent_base_coordinates']
    require(rank == {9: 43, 10: 46}[degree], 'one-group rank changed')
    for paths in (2, 64, queries):
        require(by_paths[paths]['independent_base_coordinates'] == rank * paths, 'disjoint-group calibration changed')
    # On disjoint groups an unrestricted trace can interpolate arbitrary base values.
    # Keeping just one path per group gives a lower bound on the visible rank.
    require(GROUP_SIZE * queries <= TRACE, 'trace interpolation hypothesis fails')
    cap = DIMENSION - TRACE
    maximum = cap // rank
    fits = capacity_witness(rank, maximum, z3.sat)
    exceeds = capacity_witness(rank, maximum + 1, z3.unsat)
    groups, remainder = divmod(DOMAIN, GROUP_SIZE)
    require(remainder == 0 and queries <= groups, 'invalid group geometry')
    distributions = {}
    for replacement in (True, False):
        counts, total = occupancy(groups, GROUP_SIZE, queries, replacement)
        passing = sum(counts[:maximum + 1])
        common = math.gcd(passing, total)
        name = 'with_replacement' if replacement else 'without_replacement'
        distributions[name] = {'probability_at_or_below_capacity_numerator': passing // common, 'denominator': total // common, 'inverse_probability_floor_log2': power_two_bound(passing, total)}
    return {'degree': degree, 'queries': queries, 'rank_per_group': rank, 'maximum_groups_passing_dimension_test': maximum, 'first_excess_groups': maximum + 1, 'first_excess_rank': rank * (maximum + 1), 'z3_at_maximum': fits, 'z3_at_successor': exceeds, 'ideal_sampler': distributions}


def archive(profiles):
    marker = '\n== ' + TITLE + '\n'
    lines = [marker, 'Turn 1244 measured a trace length of 32,768 and a tested dimension of 36,864. For a mask added as the trace vanishing polynomial times a random polynomial, this dimension allows at most 4,096 independent base-field coefficients. A quotient constraint can tighten that ceiling.', '']
    for row in profiles:
        wr = row['ideal_sampler']['with_replacement']['inverse_probability_floor_log2']
        wor = row['ideal_sampler']['without_replacement']['inverse_probability_floor_log2']
        lines += [f"For the degree-{row['degree']} challenge fixture, one path contributes rank {row['rank_per_group']} per disjoint group. At {row['first_excess_groups']} groups the rank reaches {row['first_excess_rank']}, above the mask ceiling. For {row['queries']} uniform point draws, the probability of staying at or below {row['maximum_groups_passing_dimension_test']} groups is at most 2^(-{wr}) with replacement and 2^(-{wor}) without replacement.".replace('2^(', 'two to the power ('), '']
    lines += ['The calculation keeps one calibrated path per occupied group. An unrestricted trace has enough coefficients to interpolate all retained groups. The rank test is necessary for full-image masking in this model. The probabilities describe ideal query sampling for fixed folds. A privacy claim for seed-derived traces requires their actual image and the transcript sampling rule. SR1-F14 remains open.', '']
    block = '\n'.join(lines).encode()
    original = DRAFT.read_bytes()
    if block in original:
        return 'already current'
    require(marker.encode() not in original, 'existing archive section differs from replay')
    with tempfile.TemporaryDirectory(prefix='sr1-capacity-preview-') as tmp:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
            candidate = Path(stream.name)
        try:
            candidate.write_bytes(original + block)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp) / 'preview.pdf')], check=True, timeout=240)
            os.chmod(candidate, stat.S_IMODE(DRAFT.stat().st_mode))
            require(DRAFT.read_bytes() == original, 'archival draft changed during preview')
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'appended after Typst preview'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    occupancy_controls()
    measurements, provenance = replay_sources()
    profiles = [check_profile(degree, queries, measurements[str(degree)]) for degree, queries in ((9, 166), (10, 146))]
    archived = archive(profiles) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'mask_coefficient_ceiling': DIMENSION - TRACE, 'profiles': profiles, 'replays': provenance, 'archive': archived, 'z3_version': z3.get_version_string(), 'scope': 'Necessary full-image dimension check for the calibrated disjoint path maps, unrestricted degree-bounded traces and uniform point sampling. Production transcript privacy, proof size and verifier time remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
