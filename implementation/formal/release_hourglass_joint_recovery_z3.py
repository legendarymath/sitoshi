"""Count fully signed joint recovery templates for specified parent-version policies."""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_DIGEST = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
TITLE = '= Joint recovery across an Hourglass version change'
POLICIES = ('coordinated', 'ordered_cutover', 'independent')


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def replay_repository():
    # Turn 125 runs the external migration controls and the original Hourglass fee check.
    script = ROOT / 'implementation/formal/release_hourglass_marker_scope_z3.py'
    run = subprocess.run([sys.executable, str(script)], cwd=ROOT, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
    require(run.returncode == 0, run.stdout[-4000:])
    decoder = json.JSONDecoder()
    for match in re.finditer(r'(?m)^[ \t]*\{', run.stdout):
        try:
            report, _ = decoder.raw_decode(run.stdout[match.end() - 1:])
        except ValueError:
            continue
        if 'marker_scope' in report and 'replays' in report:
            break
    else:
        raise RuntimeError('Turn 125 did not emit its structured receipt: ' + run.stdout[-1200:])
    checks = report['replays']
    require(checks['migration_controls'] == 4, 'migration control count changed')
    require(checks['hourglass_capacity_counts_by_fee_sat'] == {'11751': 84, '12251': 166},
            'Hourglass fee distribution changed')
    marker = report['marker_scope']
    require(marker['mined_v2_standard_and_fails_marker']['result'] == 'sat', 'v2 control changed')
    require(marker['mined_v4_passes_marker_and_fails_standard']['result'] == 'sat', 'v4 control changed')
    return checks


def prove_outpoint_binding(n):
    # Each deposit has two observed-or-assumed distinct parent IDs and a fixed output index.
    # Equality of ordered outpoints is necessary for using the identical signed child bytes.
    left = [z3.Bool(f'left_{i}') for i in range(n)]
    right = [z3.Bool(f'right_{i}') for i in range(n)]
    solver = z3.Solver()
    for i in range(n):
        v2, v4 = (z3.BitVec(f'id_{i}_{v}', 256) for v in (2, 4))
        solver.add(v2 != v4)
        solver.add(z3.If(left[i], v4, v2) == z3.If(right[i], v4, v2))
    solver.push()
    solver.add(z3.Or(*[a != b for a, b in zip(left, right)]))
    require(solver.check() == z3.unsat, 'one child matched different parent choices')
    solver.pop()
    require(solver.check() == z3.sat, 'identical parent choices should be possible')


def allowed_rows(n, policy):
    marked = [z3.Bool(f'marked_{i}') for i in range(n)]
    solver = z3.Solver()
    if policy == 'coordinated':
        solver.add(*[m == marked[0] for m in marked[1:]])
    elif policy == 'ordered_cutover':
        # Fixed parent order. A cut before position k uses v2 for the prefix, v4 thereafter.
        cut = z3.Int('cut')
        solver.add(cut >= 0, cut <= n)
        solver.add(*[m == (i >= cut) for i, m in enumerate(marked)])
    elif policy != 'independent':
        raise ValueError(policy)
    rows = set()
    while True:
        result = solver.check()
        if result == z3.unsat:
            return rows
        require(result == z3.sat, 'unknown parent-policy result')
        model = solver.model()
        row = tuple(z3.is_true(model.eval(m, model_completion=True)) for m in marked)
        rows.add(row)
        solver.add(z3.Or(*[m != value for m, value in zip(marked, row)]))


def check_cover(n, policy):
    rows = allowed_rows(n, policy)
    universe = list(itertools.product((False, True), repeat=n))
    # Independent finite oracle for the policy encoding, including both endpoints of a cutover.
    if policy == 'ordered_cutover':
        expected = {r for r in universe if tuple(sorted(r)) == r}
    elif policy == 'coordinated':
        expected = {r for r in universe if len(set(r)) == 1}
    else:
        expected = set(universe)
    require(rows == expected, 'policy enumeration differs from oracle')
    # Several signed variants for the same ordered outpoints add no version coverage.
    saved = {r: z3.Bool(f'saved_{i}') for i, r in enumerate(universe)}
    count = z3.Sum([z3.If(flag, 1, 0) for flag in saved.values()])
    solver = z3.Solver()
    solver.add(*[saved[r] for r in rows])
    minimum = len(rows)
    solver.push()
    solver.add(count < minimum)
    require(solver.check() == z3.unsat, 'a smaller backup covered every allowed outcome')
    solver.pop()
    solver.add(count == minimum)
    require(solver.check() == z3.sat, 'minimum unattainable')
    return minimum


def archive(counts, record):
    row = counts[4]
    entry = (TITLE + '\n\n'
             'Turn 123 confirmed both branches of a pre-signed recovery for one 50,000,000 sat deposit, '
             'each with a three-block relative delay. Turn 120 showed that changing the parent outpoint '
             'invalidated the saved recovery signature in its SIGHASH_ALL fixture.\n\n'
             'Consider a wallet that must recover four independent deposits in one already signed child. '
             'Each deposit has a version 2 and a version 4 parent with distinct transaction IDs. The child '
             'spends a fixed output from each parent in a fixed input order. Assume the wallet can '
             'pre-sign every allowed combination and both parent variants have otherwise spendable outputs. '
             f'If all parents use the same version, {row["coordinated"]} child templates suffice. '
             f'If parents confirm in a fixed order and change version at one cutover, {row["ordered_cutover"]} '
             f'are necessary and sufficient. If each parent version can be selected independently, the '
             f'minimum is {row["independent"]}. Each distinct ordered outpoint list requires its own child. '
             'These counts measure complete signed child transactions. Backup compression, signing time, '
             'and which version combinations miners will confirm require separate evidence.\n\n'
             'The deployment veto remains open. Core 28 mined the standard version 2 control in Turn 117 '
             'and the directly supplied version 4 control in Turn 116. Wallet preparation alone cannot '
             'establish which tagged withdrawals a legacy miner will select.\n')
    original = DRAFT.read_bytes()
    text = original.decode('utf-8').replace('\r\n', '\n')
    if TITLE in text:
        require(text.count(TITLE) == 1 and entry in text, 'existing archival section differs')
        candidate = original
    else:
        newline = '\r\n' if b'\r\n' in original else '\n'
        candidate = original + ('\n\n' + entry).replace('\n', newline).encode('utf-8')
    # Compile beside the draft to preserve the meaning of relative includes. Install only after success.
    with tempfile.TemporaryDirectory() as directory:
        pdf = Path(directory) / 'archival-preview.pdf'
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
            source = Path(stream.name)
        try:
            source.write_bytes(candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)],
                           cwd=ROOT, check=True, timeout=120)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'invalid archival render')
            require(DRAFT.read_bytes() == original, 'archival source changed during render')
            if record and candidate != original:
                shutil.copymode(DRAFT, source)
                os.replace(source, DRAFT)
        finally:
            if source.exists():
                source.unlink()
    return {'rendered_source_sha256': digest(candidate), 'recorded': DRAFT.read_bytes() == candidate}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    public_hash = digest(PUBLIC.read_bytes())
    require(public_hash == PUBLIC_DIGEST, 'public v0.1 digest mismatch')
    replay = replay_repository()
    counts = {}
    for n in range(1, 5):
        prove_outpoint_binding(n)
        counts[n] = {policy: check_cover(n, policy) for policy in POLICIES}
    require(set(counts[1].values()) == {2}, 'one-deposit branch control failed')
    receipt = {'z3_version': z3.get_version_string(), 'replays': replay,
               'minimum_complete_children_by_deposit_count': counts, 'public_v01_sha256': public_hash,
               'archive': archive(counts, args.record)}
    print(json.dumps(receipt, indent=2))
    print('PASS parent outpoint binding, child coverage minima, repository replays and archival render')


if __name__ == '__main__':
    main()
