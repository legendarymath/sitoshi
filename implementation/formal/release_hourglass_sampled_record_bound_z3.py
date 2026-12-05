"""Check an exact finite-window audit bound and refresh the archival draft on request."""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from functools import lru_cache
from math import comb
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
MARK = '// BEGIN release editor sampled-record audit'
END = '// END release editor sampled-record audit'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def ways(size, events, draws, hits):
    if not (0 <= hits <= events and 0 <= draws - hits <= size - events):
        return 0
    return comb(events, hits) * comb(size - events, draws - hits)


@lru_cache(maxsize=None)
def upper(size, draws, hits, denominator):
    """Largest event total retained by a one-sided exact test at 1/denominator."""
    if not (0 <= hits <= draws <= size and denominator > 1):
        raise ValueError('invalid audit dimensions or risk allowance')
    mass = comb(size, draws)
    low, high = 0, size
    while low < high:
        candidate = (low + high + 1) // 2
        tail = sum(ways(size, candidate, draws, j) for j in range(hits + 1))
        if denominator * tail > mass:
            low = candidate
        else:
            high = candidate - 1
    return low


def check_coverage():
    cells = 0
    for size in range(17):
        for draws in range(size + 1):
            mass = comb(size, draws)
            for denominator in (5, 1000):
                bounds = [upper(size, draws, j, denominator) for j in range(draws + 1)]
                require(bounds == sorted(bounds), 'bound fell after an additional event')
                for events in range(size + 1):
                    counts = [ways(size, events, draws, j) for j in range(draws + 1)]
                    require(sum(counts) == mass, 'sample space incomplete')
                    missed = sum(n for n, bound in zip(counts, bounds) if bound < events)
                    require(denominator * missed <= mass, 'undercoverage')
                    cells += 1
    return cells


def check_authenticated_negatives():
    # A sampled slot can be unreadable regardless of its true label. A successful
    # authentication establishes the fixed complete-record label for that slot.
    slots = range(8)
    selected = [z3.Bool(f'sampled_{i}') for i in slots]
    events = [z3.Bool(f'event_{i}') for i in slots]
    readable = [z3.Bool(f'authenticated_{i}') for i in slots]
    def count(conditions):
        return z3.Sum([z3.If(condition, 1, 0) for condition in conditions])
    draws = count(selected)
    hits = count([z3.And(selected[i], events[i]) for i in slots])
    scored = count([z3.And(selected[i], z3.Or(events[i], z3.Not(readable[i]))) for i in slots])
    solver = z3.Solver()
    solver.add(z3.Or(scored < hits, scored > draws))
    require(solver.check() == z3.unsat, 'authentication projection failed')


def fixture():
    period, established, size, draws = 2016, 580, 40, 24
    denominator = 1000
    sample_space = comb(size, draws)
    bounds = [upper(size, draws, j, denominator) for j in range(draws + 1)]
    require(bounds == sorted(bounds), 'fixture upper endpoints out of order')
    worst = 0
    for events in range(size + 1):
        counts = [ways(size, events, draws, j) for j in range(draws + 1)]
        require(sum(counts) == sample_space, 'fixture mass mismatch')
        missed = sum(n for n, bound in zip(counts, bounds) if events > bound)
        worst = max(worst, missed)
    require(denominator * worst <= sample_space, 'fixture exceeds count-error budget')
    require(established + bounds[0] <= 588 < established + size, 'range-boundary fixture drift')
    require(bounds[-1] == size, 'unreadable sample must preserve the full range')
    return {'window': period, 'established_events': established, 'unresolved': size,
            'established_non_events': period - established - size, 'draws': draws,
            'before_audit_upper': established + size,
            'all_sampled_authenticated_negative_upper': established + bounds[0],
            'one_sampled_unreadable_others_negative_upper': established + bounds[1],
            'all_sampled_unreadable_upper': established + bounds[-1],
            'max_undercoverage_numerator': worst, 'uniform_sample_denominator': sample_space}


def replay(relative, required):
    path = ROOT / relative
    result = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, text=True, timeout=300)
    log = result.stdout + '\n' + result.stderr
    require(result.returncode == 0, f'{relative} failed\n{log[-2000:]}')
    for token in required:
        require(token in log, f'{relative} missing replay result {token}')
    return {'source_sha256': digest(path.read_bytes()), 'matched': required, 'exit_code': result.returncode}


def archive_section(row):
    return '\n'.join([MARK, '= Hourglass evidence and migration recovery',
        'SIT-BIP-0401 remains under review. Turn 197 closed the R16 table-range finding. The table reaches 144 confirmations at count 588. Its maximum composed annual loss on the tested grid was 0.0002128. Turn 196 found zero false positives for the strict paid-fee comparison in its greedy-template fixture. The separate question is which count a wallet may enter in the table.',
        '',
        'Turn 200 modeled 2,016 independent blocks with omission probability 1/200 and an independent one-half chance of obtaining evidence for each omission. A zero R17 score produces an upper endpoint of 0.0034206. The probability of seeing no evidenced omission is (399/400) raised to the power 2,016, which exceeds the nominal 1/1,000 error allowance.',
        '',
        'A finite-window audit can bound the number of blocks satisfying a fixed, verifiable event definition. Freeze the branch, the definition, the classifications and the full list of unresolved blocks before drawing one uniform sample without replacement. Every excluded event must have an authenticated negative classification. Score each sampled event or unreadable record as one. Invert the lower hypergeometric tail at 1/1,000 and add the established events. For a fixed event total, this tail is the fraction of possible samples with at most the observed number of events. Increasing the event total can only decrease that fraction. Counting unreadable records as events can only increase the upper endpoint.',
        '',
        f"In the {row['window']}-block fixture, {row['established_events']} events are established and {row['unresolved']} records are unresolved. The initial upper bound is {row['before_audit_upper']}. A single uniform sample of {row['draws']} authenticated negatives gives an upper bound of {row['all_sampled_authenticated_negative_upper']}. One unreadable record among those sampled gives {row['one_sampled_unreadable_others_negative_upper']}. If all are unreadable, the bound is {row['all_sampled_unreadable_upper']}.",
        '',
        'This bound concerns the realized count on one branch. Applying it to wallet depth advice requires a justified link from the event definition to miner behavior and a joint allowance for audit error and R16 risk. A branch change, a selectively supplied sampling list or repeated draws until a favorable result falls outside this test. The deployment veto remains open.',
        '',
        'For commit-reveal migration, Turn 192 enumerated 599,844 reduced histories under the inclusive opening deadline. Turn 199 measured a 5,630-byte opening transaction at 5,912 WU and 1,478 vB on Bitcoin Core regtest. Replacing the branch changed the winning registration from A to B. Turn 201 measured a different carrier and authenticated its opening with a 4,327-byte on-time receipt and a 4,391-byte late receipt. The wallet must check the active branch and deadline. Reporting a winning key also requires resolving earlier registrations that could change the result.', END])


def update_draft(section):
    before = DRAFT.read_bytes()
    source = before.decode('utf-8')
    require(source.count(MARK) == source.count(END) and source.count(MARK) <= 1, 'ambiguous archive markers')
    nl = '\r\n' if '\r\n' in source else '\n'
    section = section.replace('\n', nl)
    if MARK in source:
        start = source.index(MARK)
        stop = source.index(END, start) + len(END)
        candidate = source[:start] + section + source[stop:]
    else:
        candidate = source + nl + nl + section + nl
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as work:
        stage = Path(work) / DRAFT.name
        # Keep the candidate alongside the real source during rendering so relative
        # imports and figures resolve exactly as they do for the archival draft.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='release-check-', suffix='.typ', delete=False) as tmp:
            tmp.write(candidate.encode('utf-8'))
            render_source = Path(tmp.name)
        try:
            pdf = Path(work) / 'preview.pdf'
            if shutil.which('typst'):
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(render_source), str(pdf)], check=True, timeout=120)
                rendered = pdf.read_bytes()
            else:
                import typst
                rendered = typst.compile(str(render_source), root=str(ROOT))
            require(rendered.startswith(b'%PDF-') and b'%%EOF' in rendered[-1024:], 'incomplete draft PDF')
            require(DRAFT.read_bytes() == before, 'archival draft changed during verification')
            if before != candidate.encode('utf-8'):
                stage.write_bytes(candidate.encode('utf-8'))
                shutil.copymode(DRAFT, stage)
                os.replace(stage, DRAFT)
            return {'typst_sha256': digest(DRAFT.read_bytes()), 'preview_pdf_sha256': digest(rendered)}
        finally:
            render_source.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    check_authenticated_negatives()
    cells = check_coverage()
    row = fixture()
    replays = {}
    for path, tokens in [
        ('implementation/formal/migration_destination_binding_z3.py', []),
        ('specs/drafts/sit_commit_reveal_opening_deadline.py', ['histories=599844', 'ruleB_owner_resolved=380184']),
        ('specs/drafts/sit_bip_0401_r17_paid_feerate_evidence.py', ['Turn 190 replay exact', 'greedy fp paid=0'])]:
        replays[path] = replay(path, tokens)
    public = 'PDF absent from verification checkout'
    if PUBLIC.exists():
        public = digest(PUBLIC.read_bytes())
        require(public == PUBLIC_SHA, 'public v0.1 checksum mismatch')
    report = {'z3': z3.get_version_string(), 'small_coverage_cells': cells, 'fixture': row,
              'replays': replays, 'public_v01': public}
    if args.update_draft:
        report['archive'] = update_draft(archive_section(row))
    print(json.dumps(report, sort_keys=True))
    print('PASS exact finite-window count coverage, unreadable-record bound and repository replays')


if __name__ == '__main__':
    main()
