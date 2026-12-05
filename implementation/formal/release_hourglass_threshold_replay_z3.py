"""Audit the numerical threshold used to interpret Hourglass canary counts.

Run from any directory. --record adds the verified comparison to the archival
Typst draft after a successful render. The public release is read-only.
"""
import argparse
from functools import lru_cache
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
R10 = Path('specs/drafts/sit_bip_0401_r10_canary_gate.py')
MIGRATION = Path('implementation/formal/migration_race_z3.py')
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_HASH = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
YEAR = 365 * 144
WINDOW = 2016
TARGET = 0.001


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay(rel, scratch):
    # Mirror the script's repo-relative location so benchmark outputs stay in scratch.
    path = scratch / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(ROOT / rel, path)
    (scratch / 'benchmarks').mkdir(exist_ok=True)
    proc = subprocess.run([sys.executable, str(path)], cwd=scratch, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
    if proc.returncode:
        raise RuntimeError(f'{rel} failed\n{proc.stdout[-3000:]}')
    if not proc.stdout.strip():
        raise ValueError(f'{rel} emitted no replay evidence')
    return proc.stdout


def reach_six(h):
    # Start after the first over-cap block. A tie continues. An honest lead ends
    # this race. Five further extension blocks take the original block to depth six.
    @lru_cache(None)
    def visit(needed, lead):
        if lead < 0:
            return 0
        if needed == 0:
            return 1
        return h * visit(needed - 1, lead + 1) + (1 - h) * visit(needed, lead - 1)
    return visit(5, 1)


def ballot_tail(h):
    # First passage from lead +1 to -1 after k extensions takes 2k+2 draws.
    # Losing before depth six partitions into the disjoint cases k=0,...,4.
    loss = 0
    for k in range(5):
        paths = math.comb(2 * k + 2, k) // (k + 1)
        loss += paths * h ** k * (1 - h) ** (k + 2)
    return 1 - loss


def prove_tail():
    h = z3.Real('extension_share')
    diff = z3.simplify(reach_six(h) - ballot_tail(h), som=True)
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(h >= 0, h <= 1, diff != 0)
    result = solver.check()
    if result != z3.unsat:
        raise AssertionError(f'ballot/recurrence discrepancy query: {result}')
    five = reach_six(Fraction(5, 100))
    ten = reach_six(Fraction(10, 100))
    assert five == Fraction('0.0000340936130859375')
    assert ten == Fraction('0.0008960878')
    assert reach_six(Fraction(0)) == 0 and reach_six(Fraction(1)) == 1
    return {'disagreement': str(result), 'tail_at_5pct': str(five), 'tail_at_10pct': str(ten)}


def annual(h, convention):
    # This comparison sets the triggering share and extension share equal.
    # Both conventions approximate opportunities as independent and can overlap
    # races in calendar time. Neither is a renewal model of a running network.
    p = reach_six(h)
    if convention == 'mean_trigger_count':
        return -math.expm1((YEAR * h) * math.log1p(-p))
    if convention == 'independent_block_trials':
        return -math.expm1(YEAR * math.log1p(-h * p))
    raise ValueError(convention)


def root_bracket(convention):
    lo, hi = 0.0, 0.1
    assert annual(lo, convention) < TARGET < annual(hi, convention)
    for _ in range(47):
        mid = (lo + hi) / 2
        if annual(mid, convention) <= TARGET:
            lo = mid
        else:
            hi = mid
    assert annual(lo, convention) <= TARGET < annual(hi, convention)
    return lo, hi


def last_passing_count(h):
    # Invert the same one-sided 95% binomial test at a given share. At this
    # step the observation probability is assumed equal to h (full pickup).
    mass = math.exp(WINDOW * math.log1p(-h))
    cdf = mass
    for k in range(WINDOW):
        next_mass = mass * (WINDOW - k) * h / ((k + 1) * (1 - h))
        next_cdf = cdf + next_mass
        if cdf <= 0.05 < next_cdf:
            return {'k': k, 'cdf_k': cdf, 'cdf_k_plus_one': next_cdf}
        mass, cdf = next_mass, next_cdf
    raise AssertionError('no passing-count boundary found')


def comparison(convention, printed_share):
    lo, hi = root_bracket(convention)
    lower_cutoff, upper_cutoff = last_passing_count(lo), last_passing_count(hi)
    assert lower_cutoff['k'] == upper_cutoff['k']
    return {'share_bracket': [lo, hi], 'cutoff': lower_cutoff,
            'annual_at_printed_r10_share': annual(printed_share, convention),
            'annual_at_5pct': annual(0.05, convention),
            'annual_at_10pct': annual(0.10, convention)}


def record(text, scratch):
    start = '// BEGIN release_hourglass_threshold_replay_z3\n'
    end = '// END release_hourglass_threshold_replay_z3\n'
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    entry = start + text + '\n' + end
    if start in source or end in source:
        if source.count(start) != 1 or source.count(end) != 1 or entry not in source:
            raise ValueError('review the existing archival entry before replacing it')
        candidate = source
    else:
        candidate = source.rstrip('\n') + '\n\n' + entry
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', suffix='.typ',
                                     dir=DRAFT.parent, delete=False) as handle:
        temp = Path(handle.name)
    try:
        temp.write_bytes(candidate.encode('utf-8'))
        output = scratch / 'archive-preview.pdf'
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp), str(output)], check=True)
        assert output.read_bytes().startswith(b'%PDF-')
        rendered_source_hash = sha(temp)
        if DRAFT.read_bytes() != original:
            raise RuntimeError('archival draft changed during render')
        if temp.read_bytes() != original:
            shutil.copymode(DRAFT, temp)
            os.replace(temp, DRAFT)
        assert sha(DRAFT) == rendered_source_hash
        return rendered_source_hash
    finally:
        temp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    assert sha(PDF) == PUBLIC_HASH
    assert PUBLIC_HASH in (PDF.parent / 'SHA256SUMS.txt').read_text()
    with tempfile.TemporaryDirectory() as directory:
        scratch = Path(directory)
        migration = replay(MIGRATION, scratch)
        r10 = replay(R10, scratch)
        match = re.search(r'h\*\s*=\s*([0-9.]+),\s*k_max\s*=\s*(\d+)/(\d+)', r10)
        if not match:
            raise ValueError('R10 replay did not emit the published gate summary: ' + r10[-1200:])
        printed = float(match[1])
        assert (printed, int(match[2]), int(match[3])) == (0.0192, 28, WINDOW)
        published_cutoff = last_passing_count(printed)
        assert published_cutoff['k'] == 28
        proof = prove_tail()
        mean = comparison('mean_trigger_count', printed)
        blocks = comparison('independent_block_trials', printed)
        source_lines = (ROOT / R10).read_text().splitlines()
        bindings = [f'{i}: {line.strip()}' for i, line in enumerate(source_lines, 1)
                    if re.search(r'^\s*(?:def\s+\w*(?:hstar|h_star)\w*\(|(?:hstar|h_star)\s*=)', line, re.I)]
        report = {'z3': z3.get_version_string(), 'source_sha256': sha(Path(__file__)),
                  'migration_replay': {'script_sha256': sha(ROOT / MIGRATION),
                                       'output_tail': migration.strip()[-400:]},
                  'r10_script_sha256': sha(ROOT / R10), 'r10_gate_output': match[0],
                  'r10_threshold_bindings': bindings, 'r10_at_printed_share': published_cutoff,
                  'race_identity': proof, 'annual_target': TARGET, 'blocks_per_year': YEAR,
                  'mean_trigger_count': mean, 'independent_block_trials': blocks,
                  'public_v01_sha256': PUBLIC_HASH}
        if args.record:
            entry = ('== Hourglass activation threshold replay\n\n'
                     'The accepted R10 script reports a 1.92% threshold. Its one-sided 95% '
                     'binomial test accepts at most 28 inclusions in 2,016 trials at that printed share. '
                     'Turn 144 stopped at its threshold replay and was reverted.\n\n'
                     'For a fork starting one block ahead, with ties allowed to continue, the exact '
                     'probability of reaching six confirmations at a 5% extension share is '
                     '0.0000340936130859375. Z3 verified equality of the state recurrence and the '
                     'first-passage count for every extension share from zero to one.\n\n'
                     'The following calculation sets the share starting forks equal to the share '
                     'extending them and assumes independent opportunities across 52,560 blocks. '
                     f'Using the mean number of starts gives annual risk {mean["annual_at_printed_r10_share"]:.8f} '
                     f'at the printed R10 share. The one-in-a-thousand risk boundary occurs at '
                     f'{100 * mean["share_bracket"][0]:.6f}% and admits {mean["cutoff"]["k"]} canary inclusions. '
                     f'Giving each block an independent chance to start a fork gives '
                     f'{100 * blocks["share_bracket"][0]:.6f}% and {blocks["cutoff"]["k"]} inclusions. '
                     'These illustrative cutoffs assume full canary pickup. Deployment review still '
                     'requires a justified relation between pickup, fork starts and parent validation. '
                     'The Hourglass deployment veto remains open.\n\n'
                     'For SIT-BIP-0002, the Turn 145 native ML-DSA run measured median verification '
                     'times of 16,166 ns with a shared key buffer, 16,243 ns with byte-identical copies '
                     'and 16,364 ns with independent keys. Its median paired copied-to-shared time '
                     'ratio was 0.999961 across six passes. The measured 1,315-byte relay saving '
                     'from Turn 58 remains the quantified benefit of that reference encoding.')
            report['archival_source_sha256'] = record(entry, scratch)
        print(json.dumps(report, indent=2))
        print('PASS migration and R10 replays, symbolic race identity, annual threshold brackets and count boundaries')


if __name__ == '__main__':
    main()
