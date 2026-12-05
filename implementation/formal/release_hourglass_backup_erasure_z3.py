"""Check complete four-deposit recovery after erasure of saved records."""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_HASH = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
BRANCHES = tuple(itertools.product(range(2), repeat=4))
MARKER = '// release-hourglass-backup-erasure-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay_joint_recovery(work):
    # The earlier release verifier can render an archive. Give it a private tree.
    for name in ('implementation', 'specs', 'benchmarks'):
        shutil.copytree(ROOT / name, work / name,
                        ignore=shutil.ignore_patterns('__pycache__', 'target', '*.pyc'))
    script = work / 'implementation/formal/release_hourglass_joint_recovery_z3.py'
    proc = subprocess.run([sys.executable, str(script)], cwd=work,
                          capture_output=True, text=True, timeout=240)
    require(proc.returncode == 0, f'Turn 129 replay failed\n{proc.stdout[-3000:]}\n{proc.stderr[-3000:]}')
    decoder = json.JSONDecoder()
    for i, ch in enumerate(proc.stdout):
        if ch != '{':
            continue
        try:
            record, _ = decoder.raw_decode(proc.stdout[i:])
        except ValueError:
            continue
        if isinstance(record, dict) and 'minimum_complete_children_by_deposit_count' in record:
            break
    else:
        raise RuntimeError('Missing structured Turn 129 replay result')
    counts = record['minimum_complete_children_by_deposit_count']['4']
    replay = record['replays']
    require(counts == {'coordinated': 2, 'ordered_cutover': 5, 'independent': 16},
            f'Four-deposit branch benchmark changed: {counts}')
    require(replay['migration_controls'] == 4, 'External migration control count changed')
    require(replay['hourglass_capacity_counts_by_fee_sat'] == {'11751': 84, '12251': 166},
            'Hourglass capacity replay changed')
    return {'four_deposit_children': counts, **replay}


def surviving_branches(profile, erased):
    # Independent arithmetic oracle. A whole record covers one parent tuple.
    # Each deposit in the pair backup can use any version whose record survives.
    if profile == 'whole':
        return len(BRANCHES) - len(erased)
    total = 1
    for deposit in range(4):
        total *= sum(2 * deposit + version not in erased for version in range(2))
    return total


def prove(profile, losses, placement='any'):
    count = len(BRANCHES) if profile == 'whole' else 8
    lost = [z3.Bool(f'lost_{i}') for i in range(count)]
    solver = z3.Solver()
    solver.add(z3.Sum([z3.If(x, 1, 0) for x in lost]) == losses)
    if placement != 'any':
        both = z3.Or([z3.And(lost[2*i], lost[2*i+1]) for i in range(4)])
        solver.add(both if placement == 'one_deposit' else z3.Not(both))

    complete = []
    for index, versions in enumerate(BRANCHES):
        if profile == 'whole':
            available = z3.Not(lost[index])
        else:
            available = z3.And([z3.Not(lost[2*i + v]) for i, v in enumerate(versions)])
        complete.append(z3.If(available, 1, 0))
    covered = z3.Sum(complete)
    histogram = {}
    for erased in itertools.combinations(range(count), losses):
        if placement != 'any':
            one_deposit = erased[0] // 2 == erased[1] // 2
            if one_deposit != (placement == 'one_deposit'):
                continue
        n = surviving_branches(profile, erased)
        histogram[n] = histogram.get(n, 0) + 1
    require(bool(histogram), 'Empty erasure class')
    for n in sorted(histogram):
        require(solver.check(covered == n) == z3.sat, f'No witness for {n} branches')
    require(solver.check(z3.And([covered != n for n in histogram])) == z3.unsat,
            'Z3 found an unlisted coverage count or returned unknown')
    return {'surviving_branches_to_erasure_patterns': histogram,
            'minimum': min(histogram), 'maximum': max(histogram)}


def render_and_record(section, persist):
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    block = MARKER + '\n' + section.strip() + '\n// end-release-hourglass-backup-erasure-v1'
    if MARKER in source:
        require(source.count(MARKER) == 1 and block in source,
                'An existing archive entry differs. Review it before replacement.')
        candidate = original
    else:
        newline = '\r\n' if b'\r\n' in original else '\n'
        candidate = original + (newline * 2 + block.replace('\n', newline) + newline).encode()
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='release-erasure-',
                                     suffix='.typ', delete=False) as f:
        path = Path(f.name)
        f.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'draft.pdf'
            cli = shutil.which('typst')
            if cli:
                subprocess.run([cli, 'compile', '--root', str(ROOT), str(path), str(pdf)],
                               check=True, timeout=90)
            else:
                import typst
                typst.compile(str(path), output=str(pdf), root=str(ROOT))
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Draft render failed')
        require(DRAFT.read_bytes() == original, 'Archival source changed during verification')
        if persist and candidate != original:
            os.chmod(path, DRAFT.stat().st_mode & 0o777)
            os.replace(path, DRAFT)
        return {'source_sha256': hashlib.sha256(candidate).hexdigest(),
                'entry_in_draft': persist or candidate == original}
    finally:
        if path.exists():
            path.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    require(digest(PUBLIC) == PUBLIC_HASH, 'Public v0.1 PDF digest differs')
    manifest = (PUBLIC.parent / 'SHA256SUMS.txt').read_text().splitlines()
    require(any(len(parts) == 2 and parts[0] == PUBLIC_HASH and
                Path(parts[1].lstrip('*')).name == PUBLIC.name
                for parts in (line.split() for line in manifest)), 'Public manifest mismatch')
    with tempfile.TemporaryDirectory(prefix='sitoshi-recovery-replay-') as tmp:
        replay = replay_joint_recovery(Path(tmp))
    results = {p: {str(k): prove(p, k) for k in (0, 1, 2)} for p in ('whole', 'pairs')}
    same = prove('pairs', 2, 'one_deposit')
    separate = prove('pairs', 2, 'two_deposits')
    for row in [results['whole']['1'], results['whole']['2'], results['pairs']['1'], same, separate]:
        require(row['minimum'] == row['maximum'], 'Coverage depends on record identity within class')
    require(results['pairs']['0']['minimum'] == replay['four_deposit_children']['independent'],
            'Intact pair backup disagrees with the independent branch benchmark')
    whole_one = results['whole']['1']['minimum']
    whole_two = results['whole']['2']['minimum']
    pair_one = results['pairs']['1']['minimum']
    section = f'''== Hourglass recovery after an unreadable backup record

Turn 135 confirmed all 16 combinations of parent versions for four deposits on Bitcoin Core 28 regtest. Its whole-transaction backup occupied 11,648 bytes. Eight signed input–payout pairs occupied 1,527 bytes. These byte counts describe that recorded fixture.

The erasure check counts parent-version combinations on which the restored wallet can still deliver all four payouts using the saved records. Losing one whole transaction leaves {whole_one} complete branches. Losing one signed pair leaves {pair_one}. Losing two whole transactions leaves {whole_two}. For the pair backup, losing both versions of one deposit leaves {same['minimum']} complete branches. Losing one version from each of two deposits leaves {separate['minimum']}.

Each whole record authorizes one exact tuple of confirmed parents. Each pair record authorizes one version of one deposit across multiple tuples. The calculation assumes independent parent versions, an offline signer, identifiable erasures and no second backup. Branch counts measure coverage. Estimating a wallet's loss probability would also require a model of storage failures and parent selection.'''
    archive = render_and_record(section, args.record)
    print(json.dumps({'z3_version': z3.get_version_string(), 'replay': replay,
                      'coverage': results, 'two_pair_erasures_same_deposit': same,
                      'two_pair_erasures_distinct_deposits': separate,
                      'public_v01_sha256': PUBLIC_HASH, 'archive': archive}, indent=2))
    print('PASS migration and Hourglass replays, backup erasure coverage, public digest and archive render')


if __name__ == '__main__':
    main()
