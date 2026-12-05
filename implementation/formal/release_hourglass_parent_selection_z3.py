"""Verify the scope of the Hourglass R9 template result and record the receipt."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
R9 = Path('specs/drafts/sit_bip_0401_r9_policy_first_staging.py')
MIGRATION = Path('implementation/formal/migration_destination_binding_z3.py')
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
V01 = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
MARK = '// release-editor: hourglass-r9-parent-selection'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def replay(tree, path, accept):
    run = subprocess.run([sys.executable, str(tree / path)], cwd=tree,
                         capture_output=True, text=True, timeout=180)
    require(run.returncode == 0, f'{path} failed\n{run.stderr[-3000:]}\n{run.stdout[-1000:]}')
    decoder = json.JSONDecoder()
    output = run.stdout
    for start, char in enumerate(output):
        if char not in '[{':
            continue
        try:
            value, _ = decoder.raw_decode(output, start)
        except ValueError:
            continue
        if accept(value):
            return value
    raise RuntimeError(f'{path} did not reproduce the expected structured receipt')


def migration_ok(value):
    if not isinstance(value, list):
        return False
    rows = [r for r in value if isinstance(r, dict) and r.get('wait_blocks') == 12
            and r.get('key_recovery_delay_blocks') == 0]
    actual = {(r.get('bind_every_spend'), r.get('query'), r.get('result')) for r in rows}
    return actual == {(False, 'committed_destination', 'sat'), (False, 'different_destination', 'sat'),
                      (True, 'committed_destination', 'sat'), (True, 'different_destination', 'unsat')}


def r9_ok(value):
    if not isinstance(value, dict) or value.get('turn130_tail_matches') is not True:
        return False
    checks = value.get('z3', {})
    return (isinstance(checks, dict) and checks.get('invalid_block_from_pre_policy_miner') == 'sat'
            and checks.get('invalid_block_from_stage_p_or_enforcing_miner') == 'unsat'
            and checks.get('stage_p_template_fills_cap_exactly') == 'sat'
            and abs(value['turn130_p_depth_ge_6_at_h05'] - 0.00003409) < 0.00000001)


def replay_repository():
    # Historical scripts can write receipts. Replay them in a private repository tree.
    with tempfile.TemporaryDirectory() as temp:
        tree = Path(temp)
        for name in ('implementation', 'benchmarks', 'specs'):
            shutil.copytree(ROOT / name, tree / name, ignore=shutil.ignore_patterns('__pycache__', '*.pyc'))
        replay(tree, MIGRATION, migration_ok)
        r9 = replay(tree, R9, r9_ok)
        return {'migration_controls': 4, 'r9_source_sha256': sha((tree / R9).read_bytes()),
                'r9_replayed_depth_tail_at_5pct': r9['turn130_p_depth_ge_6_at_h05']}


def parent_selection():
    # Condition on a known, uniquely longest pre-policy tip with one over-cap ancestor.
    # Each new child is below the cap. All miners see both branches before discovery.
    old, stage, enforcing = z3.Reals('old stage enforcing')
    base = [old >= 0, stage >= 0, enforcing >= 0, old + stage + enforcing == 1]
    parent_ok, child_ok = z3.Bools('parent_cap_valid child_cap_valid')
    stage_screens_ancestry = z3.Bool('stage_screens_ancestry')

    def share(decisions):
        return z3.Sum([z3.If(ok, weight, 0) for ok, weight in zip(decisions, (old, stage, enforcing))])

    # Old miners apply the modeled baseline rules. Stage P always filters the child.
    # Enforcing miners apply the cap to the whole candidate chain.
    selected_share = share((True, z3.And(child_ok, z3.Or(parent_ok, z3.Not(stage_screens_ancestry))),
                            z3.And(parent_ok, child_ok)))
    outcomes = {}

    def check(name, facts, expected):
        solver = z3.Solver()
        solver.add(*base, *facts)
        result = solver.check()
        require(result == expected, f'{name}: expected {expected}, got {result}')
        outcomes[name] = str(result)
        return solver

    origin = [parent_ok, z3.Not(child_ok)]
    extension = [z3.Not(parent_ok), child_ok]
    check('over_cap_child_selectable_share_differs_from_old', origin + [selected_share != old], z3.unsat)
    check('template_only_extension_share_differs_from_old_plus_stage',
          extension + [z3.Not(stage_screens_ancestry), selected_share != old + stage], z3.unsat)
    check('ancestry_screened_extension_share_differs_from_old',
          extension + [stage_screens_ancestry, selected_share != old], z3.unsat)
    check('valid_parent_and_child_available_to_all', [parent_ok, child_ok, selected_share != 1], z3.unsat)
    fixture = [old == z3.Q(1, 100), stage == z3.Q(4, 100), enforcing == z3.Q(95, 100)]
    percentages = {}
    for label, facts in [('over_cap_child_on_valid_parent', origin),
                         ('valid_child_template_only', extension + [z3.Not(stage_screens_ancestry)]),
                         ('valid_child_ancestry_screened', extension + [stage_screens_ancestry])]:
        solver = check(label, fixture + facts, z3.sat)
        percent = solver.model().eval(100 * selected_share)
        require(percent.denominator_as_long() == 1, f'unexpected fractional percentage for {label}')
        percentages[label] = percent.numerator_as_long()
    require(list(percentages.values()) == [1, 5, 1], 'fixture values changed')
    return {'z3_queries': outcomes, 'eligible_hash_percent': percentages}


def render(source, pdf):
    if shutil.which('typst'):
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)], check=True, timeout=120)
    else:
        import typst
        typst.compile(str(source), output=str(pdf), root=str(ROOT))
    require(pdf.read_bytes().startswith(b'%PDF-'), 'archival render failed')


def archive(values, record):
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    entry = (MARK + '\n== Hourglass R9 and the next block\n'
             'Turn 133 verified that the Stage-P template builder applies the 1 BTC cap to its own block. '
             'A miner selecting a parent makes a second decision. Consider a pre-policy tip that is already '
             'the unique longest tip, contains an over-cap ancestor, and is visible to every miner. The next '
             'candidate block on that tip satisfies the cap.\n\n'
             'The formal fixture assigns 1% of hash power to pre-policy miners, 4% to Stage P and 95% to '
             'enforcing miners. On a valid parent, the share eligible to mine an over-cap candidate is '
             f"{values['over_cap_child_on_valid_parent']}%. Once the modeled over-cap tip leads, the share eligible "
             f"to extend it is {values['valid_child_template_only']}% when Stage P checks only its own template, "
             f"and {values['valid_child_ancestry_screened']}% when Stage P also screens the parent chain. "
             'These conditional shares assume miners choose the longest chain their rules permit. Applying '
             'the pre-policy share to every step of a reorg calculation requires a parent-selection rule '
             'and evidence that staged miners follow it. The deployment veto remains open.\n')
    if MARK in text:
        require(text.count(MARK) == 1 and entry in text, 'existing archive entry differs from verified text')
        candidate = original
    else:
        candidate = original + b'\n\n' + entry.encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='release-r9-', suffix='.typ', delete=False) as tmp:
        source = Path(tmp.name)
    try:
        source.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as temp:
            render(source, Path(temp) / 'archive.pdf')
        if record and candidate != original:
            require(DRAFT.read_bytes() == original, 'archival draft changed during verification')
            shutil.copymode(DRAFT, source)
            source.replace(DRAFT)
        if record:
            require(DRAFT.read_bytes() == candidate, 'archival write did not persist')
    finally:
        source.unlink(missing_ok=True)
    return {'rendered_source_sha256': sha(candidate), 'recorded': record}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true', help='record the checked result in the archival draft')
    args = parser.parse_args()
    digest = sha(PUBLIC.read_bytes())
    require(digest == V01, 'public v0.1 digest mismatch')
    replays = replay_repository()
    result = parent_selection()
    receipt = {'z3_version': z3.get_version_string(), 'replays': replays, **result,
               'public_v01_sha256': digest, 'archive': archive(result['eligible_hash_percent'], args.record)}
    print(json.dumps(receipt, indent=2))
    print('PASS migration and R9 replays, conditional parent selection, public digest and archival render')


if __name__ == '__main__':
    main()
