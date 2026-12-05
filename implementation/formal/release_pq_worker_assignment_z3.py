"""Check the four-worker assignment model and archive the Turn 581/582 receipts."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import NamedTemporaryFile, TemporaryDirectory

from z3 import If, Ints, Or, Solver, Sum, sat, unsat


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
MARKER = '// release-editor: host-signing-and-verification-turns-581-582'
# These are the published RunPod stdout values. A new timing sample can differ.
MEDIAN_NS = {
    'grouped_contiguous': '20452474.0',
    'grouped_round_robin': '7735394.5',
    'interleaved_contiguous': '7843550.5',
    'interleaved_round_robin': '7750542.0',
}


def assignments():
    grouped = [kind for kind in range(3) for _ in range(64)]
    interleaved = list(range(3)) * 64
    matrices = {}
    for order, sequence in [('grouped', grouped), ('interleaved', interleaved)]:
        for policy in ('contiguous', 'round_robin'):
            counts = [[0, 0, 0] for _ in range(4)]
            for position, kind in enumerate(sequence):
                worker = position // 48 if policy == 'contiguous' else position % 4
                counts[worker][kind] += 1
            if [sum(column) for column in zip(*counts)] != [64] * 3:
                raise ValueError('assignment lost an algorithm request')
            if any(sum(row) != 48 for row in counts):
                raise ValueError('assignment lost a worker request')
            matrices[f'{order}_{policy}'] = counts
    expected_grouped = [[48, 0, 0], [16, 32, 0], [0, 32, 16], [0, 0, 48]]
    for name, matrix in matrices.items():
        expected = expected_grouped if name == 'grouped_contiguous' else [[16, 16, 16]] * 4
        if matrix != expected:
            raise ValueError(f'{name} assignment differs from the specified layout')
    return matrices


def prove(matrices):
    costs = Ints('cost_a cost_b cost_c')
    domain = [cost > 0 for cost in costs]
    # Use arbitrary positive integer cost units. No timing samples enter the proof.
    fair_load = 16 * Sum(costs)
    checks = {}

    def check(label, predicate, expected):
        solver = Solver()
        solver.add(*domain, predicate)
        result = solver.check()
        if result != expected:
            detail = solver.model() if result == sat else result
            raise ValueError(f'{label}: expected {expected}, got {detail}')
        checks[label] = str(result)

    check('positive unequal algorithm costs exist', costs[0] < costs[1], sat)
    for name, rows in matrices.items():
        loads = [Sum([count * cost for count, cost in zip(row, costs)]) for row in rows]
        peak = loads[0]
        for load in loads[1:]:
            peak = If(load > peak, load, peak)
        check(name + ' total work is conserved', Sum(loads) != 4 * fair_load, unsat)
        if name == 'grouped_contiguous':
            unequal_costs = Or(costs[0] != costs[1], costs[1] != costs[2])
            check('unequal costs force the busiest contiguous worker above average',
                  (peak <= fair_load) & unequal_costs, unsat)
            check('equal costs attain the average',
                  (costs[0] == costs[1]) & (costs[1] == costs[2]) & (peak == fair_load), sat)
        else:
            check(name + ' gives every worker exactly one quarter of the work',
                  Or(*[load != fair_load for load in loads]), unsat)
    return checks


def archive_text():
    rows = [('Grouped', 'Contiguous', 'grouped_contiguous'),
            ('Grouped', 'Round-robin', 'grouped_round_robin'),
            ('Interleaved', 'Contiguous', 'interleaved_contiguous'),
            ('Interleaved', 'Round-robin', 'interleaved_round_robin')]
    cells = '\n'.join(f'  [{order}], [{policy}], [{MEDIAN_NS[key]}],'
                      for order, policy, key in rows)
    return f'''{MARKER}
== Host verification and Falcon provisioning after v0.4

Turn 582 timed four workers verifying 64 signatures from each of three algorithms. Each row gives the median wall time from the recorded RunPod benchmark.

#table(columns: 3,
  [Input order], [Worker assignment], [Median wall time (ns)],
{cells}
)

The assignment check counts jobs before assigning costs. With grouped input and contiguous chunks, the first worker receives 48 jobs of the first algorithm and the last receives 48 of the third. Each of the other three layouts gives every worker 16 jobs of each algorithm. If a job's cost is fixed by its algorithm, those three layouts divide total work equally. With grouped contiguous chunks and unequal algorithm costs, the busiest worker takes more than one quarter of the work. The model excludes scheduling overhead and variation between signatures. The table reports measured elapsed time on the tested host.

Turn 581 tested Falcon-padded-512 on guarded Linux thread stacks. For a worker given a provisioned key and for a worker that generated its own key before signing and verifying, 65,536 bytes was the smallest tested stack mapping on which all three trials verified. This measures a configured stack size. Falcon hardware qualification still requires peak RAM and leakage evidence from a physical signer.
'''


def archive():
    original = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in original else '\n'
    section = archive_text().replace('\n', newline).encode('utf-8')
    if MARKER.encode() in original:
        if original.count(MARKER.encode()) != 1 or section not in original:
            raise ValueError('existing archival section differs; review it before editing')
        candidate = original
    else:
        candidate = original + (newline * 2).encode() + section
    with NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        source = Path(handle.name)
    try:
        source.write_bytes(candidate)
        with TemporaryDirectory() as directory:
            pdf = Path(directory) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)],
                           cwd=ROOT, check=True)
            data = pdf.read_bytes()
            if not data.startswith(b'%PDF-') or not data.rstrip().endswith(b'%%EOF'):
                raise ValueError('private build did not produce a complete PDF')
        if DRAFT.read_bytes() != original:
            raise RuntimeError('draft changed during private compilation; retry against the new draft')
        if candidate != original:
            shutil.copymode(DRAFT, source)
            os.replace(source, DRAFT)
    finally:
        source.unlink(missing_ok=True)
    return hashlib.sha256(candidate).hexdigest()


def main():
    matrices = assignments()
    checks = prove(matrices)
    subprocess.run(['python3', 'implementation/formal/release_block_weight_archive_replay.py'],
                   cwd=ROOT, check=True)
    digest = archive()
    print(json.dumps({'result': 'PASS', 'assignment_counts': matrices, 'z3': checks,
                      'historical_turn_582_median_ns': MEDIAN_NS,
                      'timing_source': 'Turn 582 stdout; no new wall-time sampling',
                      'benchmark_replay': 'archived block weight and external and original proofs',
                      'private_build_source_sha256': digest}, sort_keys=True))


if __name__ == '__main__':
    main()
