"""Check R5 payment scheduling against Z3 and an independent subset criterion."""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
CAP = 100_000_000
MILLION = 1_000_000
EDGES = tuple(itertools.combinations(range(4), 2))
PUBLIC_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
MIGRATION_SHA = '5e52846b6dcae9cdd4c455185051b600c8bf197b82948f9f26730b4ecaa2e59d'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def first_block_masks(debits, parents):
    # At total debit 2C, both blocks must be exactly full. An ancestor of an
    # included payment must also be included. Checking direct edges suffices.
    require(sum(debits) == 2 * CAP, 'two-cap fixture required')
    masks = []
    for mask in range(1 << len(debits)):
        included = {i for i in range(len(debits)) if mask & (1 << i)}
        if sum(debits[i] for i in included) != CAP:
            continue
        if all(child not in included or parent in included for parent, child in parents):
            masks.append(mask)
    return masks


def assignment_formula(debits, parents, blocks):
    # Direct encoding. Each signed payment occupies one integer-indexed block.
    lines = []
    for i in range(len(debits)):
        lines.append(f'(assert (and (<= 1 b{i}) (<= b{i} {blocks})))')
    for parent, child in parents:
        lines.append(f'(assert (<= b{parent} b{child}))')
    for block in range(1, blocks + 1):
        terms = ' '.join(f'(ite (= b{i} {block}) {value} 0)' for i, value in enumerate(debits))
        lines.append(f'(assert (<= (+ {terms}) {CAP}))')
    return lines


def scheduled(debits, parents, placements):
    return (len(placements) == len(debits)
            and all(placements[p] <= placements[c] for p, c in parents)
            and all(sum(d for d, b in zip(debits, placements) if b == block) <= CAP
                    for block in set(placements)))


def check_schedule():
    declarations = [f'(declare-const b{i} Int)' for i in range(4)]
    queries = []
    hist = {2: 0, 3: 0}
    debits = tuple(n * MILLION for n in (60, 60, 40, 40))
    for edge_mask in range(1 << len(EDGES)):
        parents = [edge for bit, edge in enumerate(EDGES) if edge_mask & (1 << bit)]
        masks = first_block_masks(debits, parents)
        hist[2 if masks else 3] += 1
        for blocks, expected in ((2, 'sat' if masks else 'unsat'), (3, 'sat')):
            queries.append((f'edges_{edge_mask}_blocks_{blocks}', assignment_formula(debits, parents, blocks), expected))
    chain = ((0, 1), (1, 2), (2, 3))
    require(scheduled(debits, (), (1, 2, 1, 2)), 'independent witness')
    require(not first_block_masks(debits, chain), 'chain should have no full first-block prefix')
    require(scheduled(debits, chain, (1, 2, 2, 3)), 'chain witness')
    for name, amounts, minimum in [('equal', (50, 50, 50, 50), 2), ('unequal', (40, 51, 54, 55), 3)]:
        values = tuple(x * MILLION for x in amounts)
        queries.append((name + '_below', assignment_formula(values, (), minimum - 1), 'unsat'))
        queries.append((name + '_minimum', assignment_formula(values, (), minimum), 'sat'))
    # For any finite DAG, process a topological order and start a new block
    # only when its first payment would overflow the preceding block. Each
    # adjacent pair then exceeds C. Four blocks would already exceed 2C.
    declarations.extend(f'(declare-const l{i} Int)' for i in range(4))
    queries.append(('four_greedy_blocks_at_total_2C', [
        *(f'(assert (and (> l{i} 0) (<= l{i} {CAP})))' for i in range(4)),
        f'(assert (> (+ l0 l1) {CAP}))', f'(assert (> (+ l2 l3) {CAP}))',
        f'(assert (<= (+ l0 l1 l2 l3) {2 * CAP}))'], 'unsat'))
    program = ['(set-logic QF_LIA)', *declarations]
    for _, clauses, _ in queries:
        program.extend(['(push 1)', *clauses, '(check-sat)', '(pop 1)'])
    run = subprocess.run(['z3', '-in', '-smt2'], input='\n'.join(program) + '\n',
                         text=True, capture_output=True, timeout=90, check=True)
    answers = run.stdout.split()
    require(len(answers) == len(queries), 'unexpected Z3 output: ' + run.stdout[:400])
    for (label, _, expected), answer in zip(queries, answers):
        require(answer == expected, f'{label}: expected {expected}, got {answer}')
    return {'z3': subprocess.check_output(['z3', '-version'], text=True).strip(),
            'solver_queries': len(queries), 'graphs_by_minimum_blocks': hist,
            'debits_sat': debits, 'independent_block_assignment': [1, 2, 1, 2],
            'chain_block_assignment': [1, 2, 2, 3], 'turn104_minimum_blocks': [2, 3],
            'four_greedy_blocks_at_total_2C': answers[-1]}


SECTION = '''// BEGIN release-hourglass-dependency-schedule
= Scheduling signed Hourglass payments

SIT-BIP-0401 R5 charges each transaction the positive part of its loss of tagged value. The sum may reach 100,000,000 sat per block. Turn 103 retained the per-transaction floor because removing transactions from a valid template cannot increase its charge. Miners must still retain the parents of every transaction they keep. In the corrected float example, tagged supply fell by 1 BTC. Deployment on Bitcoin Core, snapshot and disconnect handling, and competition for the allowance remain open.

For signed transactions totaling exactly 2 BTC of charge, a two-block schedule exists precisely when a subset totaling 1 BTC contains every unconfirmed parent it needs. Necessity follows because both blocks must be full. For sufficiency, place that subset in the first block and its complement in the second, with parents before children in each block. For a single chain, the first block must be a prefix.

Turn 104's four 0.50 BTC debits fit in two blocks. Its 0.40, 0.51, 0.54 and 0.55 BTC debits require three even when independent. The release check changes only parentage in a separate scheduling fixture. Independent debits of 0.60, 0.60, 0.40 and 0.40 BTC pair into two full blocks. Link them in that order through change outputs and the shortest schedule takes three blocks. The first block can take only the first 0.60 BTC debit.

Three blocks also suffice for any dependency graph with 2 BTC of total charge when each transaction fits alone. Take a topological order and fill each block until the next payment would exceed the cap. Each pair of adjacent blocks then carries more than 1 BTC. Four blocks would require more than 2 BTC across the first two and last two. This bound isolates the Hourglass cap. It assumes fixed debits, available ancestors, eligibility for same-block spending, and sufficient weight and other validation resources. It gives a feasible schedule without predicting confirmation time.

== Verification receipts through Turn 104

Turn 100's forward-only FIPS 205 pure SHA2-128s verifier consumed exactly 7,856 signature bytes and requested at most 16 bytes per read. Both off-by-one declared lengths failed before a read. These are host transport measurements. Hardware signing and mnemonic recovery remain open.

Turn 102 recorded 100 native timing batches. The host median valid and changed-message times, in microseconds per check, were 15.907 and 15.747 for ML-DSA-44, 34.326 and 34.211 for Falcon-padded-512, and 428.179 and 424.491 for SHA2-128s. Median paired valid-check ratios to fresh-key Schnorr were 0.439, 0.947 and 11.815 respectively. The Falcon result applies to the padded backend tested. Turn 58's ML-DSA reference input remains 2,658 serialized WU and 3,256 charged WU. The native timings cover the verifier call paths measured on that host. Worst-case block validation remains under review.

Turn 103's flow-aware heuristic matched the fee optimum on 74 of 200 synthetic pools. Weight-only selection exceeded the modeled constraints on 195 pools. Turn 101's standard-spend deployment finding and allowance competition remain under Red-Team review. The public release remains v0.1.
// END release-hourglass-dependency-schedule
'''


def record_section():
    before = DRAFT.read_bytes()
    section = SECTION.encode('utf-8')
    if b'// BEGIN release-hourglass-dependency-schedule' in before:
        require(before.count(section) == 1, 'existing archival section differs')
        candidate = before
    else:
        candidate = before + b'\n\n' + section
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as source:
        source.write(candidate)
        candidate_path = Path(source.name)
    try:
        with tempfile.TemporaryDirectory() as folder:
            pdf = Path(folder) / 'draft.pdf'
            if shutil.which('typst'):
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate_path), str(pdf)], check=True, timeout=90)
            else:
                import typst
                typst.compile(str(candidate_path), output=str(pdf), root=str(ROOT))
            require(pdf.read_bytes().startswith(b'%PDF-'), 'archival render missing')
        require(DRAFT.read_bytes() == before, 'archival source changed during render')
        if candidate != before:
            candidate_path.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(candidate_path, DRAFT)
        return digest(candidate)
    finally:
        if candidate_path.exists():
            candidate_path.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    result = check_schedule()
    migration = ROOT / 'implementation/formal/migration_destination_binding_z3.py'
    replay = subprocess.run([sys.executable, str(migration)], cwd=ROOT, capture_output=True, check=True, timeout=90)
    result['external_destination_binding_stdout_sha256'] = digest(replay.stdout)
    require(result['external_destination_binding_stdout_sha256'] == MIGRATION_SHA, 'Turn 104 migration replay mismatch')
    public_pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
    result['public_v01_sha256'] = digest(public_pdf.read_bytes())
    require(result['public_v01_sha256'] == PUBLIC_SHA, 'public v0.1 hash mismatch')
    if args.record:
        result['archival_typst_sha256'] = record_section()
    print(json.dumps(result, indent=2))
    print('PASS dependency scheduling, Turn 104 fixtures, external migration replay and public digest')


if __name__ == '__main__':
    main()
