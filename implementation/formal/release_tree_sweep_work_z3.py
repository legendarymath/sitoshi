"""Verify child-derivation accounting for SIT-BIP-0102 and replay its signed fixture."""
import argparse
import hashlib
import hmac
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from z3 import Ints, Solver, get_version_string, unsat


ROOT = Path(__file__).resolve().parents[2]
SWEEP = ROOT / 'implementation/crypto/sweep_opening_wire_choice.py'
MIGRATION = ROOT / 'implementation/formal/migration_destination_binding_z3.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
# inputs, openings including singletons, singleton WU, chosen WU, saved WU, child HMACs
FIELDS = ('inputs', 'heads', 'singleton_tx_WU', 'chosen_tx_WU', 'saved_WU', 'verifier_child_HMACs')
TURN56 = {
    'aligned_256': (256, 1, 54648, 46489, 8159, 510),
    'shifted_256': (256, 9, 54648, 46751, 7897, 494),
    'permuted_runs': (19, 5, 7714, 7268, 446, 28),
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def prove_forest_count():
    # Start with an empty forest. Add one revealed root as a leaf, or expand a
    # leaf into both children. These operations generate every finite full binary forest.
    n, roots, calls = Ints('leaves roots calls')
    def invariant(leaves, openings, derivations):
        return derivations == 2 * (leaves - openings)
    hypotheses = [n >= 0, roots >= 0, roots <= n, invariant(n, roots, calls)]
    queries = {
        'empty': [calls == 0, n == 0, roots == 0, ~invariant(n, roots, calls)],
        'add_opening': hypotheses + [~invariant(n + 1, roots + 1, calls)],
        'expand_both_children': hypotheses + [n >= 1, ~invariant(n + 1, roots, calls + 2)],
        'exceed_nonempty_bound': hypotheses + [roots >= 1, calls > 2 * n - 2],
    }
    results = {}
    for name, constraints in queries.items():
        solver = Solver()
        solver.add(*constraints)
        answer = solver.check()
        require(answer == unsat, f'{name}: {answer}')
        results[name] = str(answer)
    return results


def child(seed, direction):
    return hmac.digest(seed, bytes([direction]), 'sha256')


def check_traversal(height):
    # Independent fixture for traversal and order. The labels here are fixture-local.
    seed = hashlib.sha256(b'Sitoshi release traversal fixture').digest()
    pending = [(seed, height)]
    leaves = []
    calls = 0
    while pending:
        parent, remaining = pending.pop()
        if remaining == 0:
            leaves.append(parent)
            continue
        for direction in (1, 0):
            pending.append((child(parent, direction), remaining - 1))
            calls += 1
    path_calls = 0
    for index, observed in enumerate(leaves):
        expected = seed
        for bit in reversed(range(height)):
            expected = child(expected, (index >> bit) & 1)
            path_calls += 1
        require(observed == expected, f'leaf order or derivation differs at {index}')
    require(len(leaves) == 2 ** height and calls == 2 * (len(leaves) - 1), 'tree accounting')
    return {'leaves': len(leaves), 'single_expansion_calls': calls, 'separate_path_calls': path_calls}


def replay(path):
    proc = subprocess.run([sys.executable, str(path)], cwd=ROOT, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, timeout=120)
    require(proc.returncode == 0, f'{path.name} failed\n{proc.stdout[-3000:].decode(errors="replace")}')
    return proc.stdout


def result_rows(output):
    # The fixture also prints a PASS line and may print a liboqs banner.
    decoder = json.JSONDecoder()
    rows = {}
    def visit(value):
        if isinstance(value, list):
            for item in value:
                visit(item)
        elif isinstance(value, dict):
            if 'layout' in value and all(field in value for field in FIELDS):
                name = value['layout']
                row = tuple(value[field] for field in FIELDS)
                require(name not in rows or rows[name] == row, f'conflicting rows for {name}')
                rows[name] = row
            else:
                for item in value.values():
                    visit(item)
    data = output.decode()
    offset = 0
    while offset < len(data):
        if data[offset] in '{[':
            try:
                value, end = decoder.raw_decode(data, offset)
            except ValueError:
                pass
            else:
                visit(value)
                offset = end
                continue
        offset += 1
    for name, expected in TURN56.items():
        require(rows.get(name) == expected, f'Turn 56 mismatch for {name}: {rows.get(name)}')
    for name, (n, heads, baseline, chosen, saved, calls) in rows.items():
        require(1 <= heads <= n and calls == 2 * (n - heads), f'forest count for {name}')
        require(baseline - chosen == saved and saved >= 0, f'weight difference for {name}')
    return rows


def archive(note):
    original = DRAFT.read_bytes()
    addition = note.encode()
    if addition in original:
        return 'already present'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        candidate = Path(handle.name)
    try:
        candidate.write_bytes(original.rstrip(b'\r\n') + b'\n\n' + addition + b'\n')
        with tempfile.TemporaryDirectory() as directory:
            pdf = Path(directory) / 'draft.pdf'
            if shutil.which('typst'):
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)],
                               cwd=ROOT, check=True, timeout=30)
            else:
                import typst
                typst.compile(str(candidate), output=str(pdf), root=str(ROOT))
            require(pdf.read_bytes().startswith(b'%PDF-'), 'draft render produced no PDF')
        shutil.copymode(DRAFT, candidate)
        require(DRAFT.read_bytes() == original, 'archival draft changed during rendering')
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'rendered and appended'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    proofs = prove_forest_count()
    traversals = [check_traversal(h) for h in range(9)]
    rows = result_rows(replay(SWEEP))
    external = replay(MIGRATION)
    note = '''== Tree openings and verifier work

SIT-BIP-0102 lets a shared ML-DSA authority approve an ordered sweep. In the Turn 56 fixture, singleton fields for 256 deposits weighed 54,648 WU for the transaction. One aligned opening reduced this to 46,489 WU. The shifted layout took nine openings and weighed 46,751 WU. For 19 deposits in permuted runs, five openings reduced 7,714 WU to 7,268 WU. These measurements use synthetic prevouts and the proposed encoding. Compatibility with the Turn 17 encoder remains open.

An opening can cover a single deposit or a complete binary subtree. Count a singleton as one opening. With N covered deposits and H openings, a verifier that derives each child once performs exactly 2(N − H) child HMACs. Adding a root increases N and H together. Expanding a leaf into two children increases N by one and costs two HMACs. The signed fixture recorded 510, 494 and 28 child HMACs for the three layouts above. This bound covers seed expansion. The verifier must also match deposits and check the shared signature.

Turn 52 measured a 68-byte XMSS key including its parameter identifier and a 2,500-byte signature. Its interrupted signing reservation stayed consumed after reopening the same database. Recovery after loss of that database remains open. In the distinct-key SIT-BIP-0103 fixture, Turn 53 confirmed the reviewed four-input transaction at 1,134 WU with a 164,800-sat payment and a 1,200-sat fee. The wallet verified the detached ML-DSA approval. Consensus enforcement remains open.

At the Turn 56 checkpoint the public specification was v0.1, with 0/5 sign-off and an open Red-Team veto. The Turn 54 static-charge script was reverted after verification failed. Its proposed rule remains under review.'''
    edit = archive(note) if args.update_draft else 'verification only'
    print(json.dumps({'z3_version': get_version_string(), 'proofs': proofs, 'turn56_fields': FIELDS,
                      'sweep_rows': rows, 'traversals': traversals,
                      'migration_script_sha256': hashlib.sha256(MIGRATION.read_bytes()).hexdigest(),
                      'migration_output_sha256': hashlib.sha256(external).hexdigest(),
                      'sweep_script_sha256': hashlib.sha256(SWEEP.read_bytes()).hexdigest(),
                      'archival_edit': edit, 'draft_sha256': hashlib.sha256(DRAFT.read_bytes()).hexdigest()},
                     indent=2))
    print('PASS tree expansion, ordered leaves, signed sweep replay and migration destination binding')


if __name__ == '__main__':
    main()
