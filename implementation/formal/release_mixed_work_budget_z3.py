"""Replay Turn 22 packing and check a three-scheme extension of its work meter.

Run directly for read-only verification. --update-draft also compiles and
installs the archival Typst edit. It never writes to specs/releases/.
"""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
WORK_LIMIT = 4_000_000
# Turn 24 PASS lines give honest checks per single-scheme block in that model.
# Key and signature lengths are for the exact encodings tested by the council.
SCHEMES = (
    ('ML-DSA-44', 1312, 2420, 1024),
    ('Falcon-padded-512', 897, 666, 2306),
    ('SLH-DSA-SHA2-128s', 32, 7856, 496),
)
PUBLIC_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
BEGIN = '// BEGIN release editor: mixed verification budget'
END = '// END release editor: mixed verification budget'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def records(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from records(child)
    elif isinstance(value, list):
        for child in value:
            yield from records(child)


def replay_packing():
    # Exact aggregate tuples printed for shared_with_fanout on Turn 22.
    # The first two rows recover the two transaction sizes at the SAME count.
    fields = ('transactions', 'verified_inputs', 'physical_WU', 'charged_WU', 'PQ_units', 'unfilled_physical_WU')
    inline = (97, 776, 3995042, 3995042, 2896032, 958)
    imputed = (97, 776, 3102157, 3995042, 2896032, 893843)
    separate = (124, 992, 3965644, 3965644, 3702144, 30356)
    receipt = ROOT / 'benchmarks/pq_block_work_meter.json'
    evidence = 'Turn 22 published RunPod output'
    if receipt.is_file():
        archived = [r for r in records(json.loads(receipt.read_text())) if all(k in r for k in fields)]
        for row in (inline, imputed, separate):
            require(any(tuple(r[k] for k in fields) == row for r in archived), f'Archive disagrees with Turn 22 row {row}')
        evidence += ' and repository JSON'
    full_wu, full_rem = divmod(inline[2], inline[0])
    compact_wu, compact_rem = divmod(imputed[2], imputed[0])
    require(full_rem == compact_rem == 0, 'Fixture does not repeat equal-size transactions')
    capacity = inline[2] + inline[5]
    checks_per_tx = 8
    work_per_tx = checks_per_tx * (1312 + 2420)
    for row, physical, charged, metered in ((inline, full_wu, full_wu, False), (imputed, compact_wu, full_wu, False), (separate, compact_wu, compact_wu, True)):
        count = capacity // charged
        if metered:
            count = min(count, WORK_LIMIT // work_per_tx)
        used = count * physical
        replay = (count, count * checks_per_tx, used, count * charged, count * work_per_tx, capacity - used)
        require(replay == row, f'Packing mismatch: expected {row}, computed {replay}')
    return {'evidence': evidence, 'case': 'shared_with_fanout', 'available_physical_WU': capacity, 'inline_tx_WU': full_wu, 'compact_tx_WU': compact_wu, 'replayed_rows': 3, 'separate_meter_first_binding_limit': 'weight' if capacity // compact_wu < WORK_LIMIT // work_per_tx else 'work'}


def prove_meter():
    # Relax counts to nonnegative reals. Infeasibility covers every integer mix
    # and every ordering, even before applying the physical block weight limit.
    counts = [z3.Real('checks_' + str(i)) for i in range(len(SCHEMES))]
    debits = [pk + sig for _, pk, sig, _ in SCHEMES]
    baselines = [h for _, _, _, h in SCHEMES]
    units = z3.Sum([n * d for n, d in zip(counts, debits)])
    normalized = z3.Sum([n / h for n, h in zip(counts, baselines)])
    solver = z3.SolverFor('QF_LRA')
    solver.add(*[n >= 0 for n in counts], units <= WORK_LIMIT)
    results = {}

    def check(label, constraint, expected):
        solver.push()
        solver.add(constraint)
        actual = solver.check()
        solver.pop()
        require(actual == expected, f'{label}: expected {expected}, got {actual}')
        results[label] = str(actual)

    for i, (name, _, _, h) in enumerate(SCHEMES):
        check(name + ' honest block feasible', z3.And(*[n == (h if j == i else 0) for j, n in enumerate(counts)]), z3.sat)
    check('mixed integer control feasible', z3.And(*[n == h // 3 for n, h in zip(counts, baselines)]), z3.sat)
    for p, q in ((6, 5), (111, 100)):
        check(f'normalized work above {p}/{q}', q * normalized > p, z3.unsat)
    # Independent rational bound: one unit buys at most 1/min(debit*h)
    # honest-block equivalents. Keep the exact fraction in the receipt.
    bound = Fraction(WORK_LIMIT, min(d * h for d, h in zip(debits, baselines)))
    require(bound < Fraction(111, 100), 'Exact arithmetic disagrees with the release bound')
    return {'z3_version': z3.get_version_string(), 'queries': results, 'relaxed_upper_bound': str(bound), 'normalization': dict(zip((s[0] for s in SCHEMES), baselines)), 'units_per_check': dict(zip((s[0] for s in SCHEMES), debits))}


def update_draft(packing, proof):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    prior = draft.read_bytes()
    source = prior.decode('utf-8')
    section = '\n'.join((BEGIN,
        '== Charging verification when inputs share a key',
        'Turn 22 used the same eight-input fanout workload for three ML-DSA-44 accounting rules. Inline keys fit 97 transactions and 776 checks. Charging the omitted bytes as weight also fit 97 transactions. Its physical weight fell from 3,995,042 to 3,102,157 WU. A separate 4,000,000-unit verification budget fit 124 transactions and 992 checks at 3,965,644 WU. In this workload the next transaction reached the weight limit first. The release check reproduced all three aggregate rows from the ' + packing['evidence'] + '.',
        '',
        'A candidate extension charges 3,732 units for each ML-DSA-44 verification, 1,563 for Falcon-padded-512, and 7,888 for SLH-DSA-SHA2-128s. Turn 24 measured honest reference counts of 1,024, 2,306, and 496 respectively in its byte model. For each algorithm, divide the number of checks by its reference count, then add the three fractions. Under the proposed budget, Z3 excludes any sum above 1.11. The exact continuous upper bound is ' + proof['relaxed_upper_bound'] + '. This result assumes that every signature verification incurs the full charge, including checks using referenced keys. It bounds normalized check counts. Block validation time, key lookup, and implementation of the meter across all three schemes still require measurement.',
        '',
        'SIT-BIP-0303 takes a different approach by imposing a minimum input debit. Turn 24 verified floors of 3,140 units for ML-DSA-44 and 1,331 for Falcon-padded-512 under its 1.2× target. Across four references the model retained 2,596 WU and 1,156 WU respectively. SLH-DSA-SHA2-128s met that target at its signature-length debit of 7,856 units. The Turn 21 reference rule disables references for this scheme. A council decision on charging rules remains open.',
        '',
        'SIT-BIP-0002 incorporates the typed oversized-operand rules R2.1–R2.4. The Turn 14 search found zero oversized bytes copied, hashed, or discarded unpaid within its five-opcode search. The Turn 20 accounting proof assumes every opcode and successful exit enforces the specified transitions. Turn 16 passed 63 hybrid signature-message vectors. Output-wide authorization still requires checking the outer output and every permitted path.',
        '',
        'SIT-BIP-0103 changes how many signatures the wallet needs. Turn 23 saved 115,878 WU at 32 inputs using 32 distinct Schnorr approvals and one shared ML-DSA approval. The fixture used authenticated prevouts and a synthetic transaction. Consensus integration and hardware signing remain under review.', END))
    if BEGIN in source or END in source:
        require(source.count(BEGIN) == source.count(END) == 1 and source.index(BEGIN) < source.index(END), 'Malformed archival section boundaries')
        left, tail = source.split(BEGIN, 1)
        _, right = tail.split(END, 1)
        updated = left + section + right
    else:
        updated = source.rstrip('\n') + '\n\n' + section + '\n'
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as handle:
        candidate = Path(handle.name)
    try:
        candidate.write_bytes(updated.encode('utf-8'))
        shutil.copymode(draft, candidate)
        with tempfile.TemporaryDirectory() as folder:
            pdf = Path(folder) / 'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Private compilation produced no PDF')
        require(draft.read_bytes() == prior, 'Draft changed during verification')
        if candidate.read_bytes() != prior:
            os.replace(candidate, draft)
    finally:
        candidate.unlink(missing_ok=True)
    return hashlib.sha256(draft.read_bytes()).hexdigest()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    packing = replay_packing()
    proof = prove_meter()
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
    digest = hashlib.sha256(public.read_bytes()).hexdigest()
    require(digest == PUBLIC_SHA, 'Public v0.1 digest mismatch')
    result = {'packing': packing, 'mixed_meter': proof, 'public_v01_sha256': digest}
    if args.update_draft:
        result['privately_compiled_draft_source_sha256'] = update_draft(packing, proof)
    print(json.dumps(result, indent=2))
