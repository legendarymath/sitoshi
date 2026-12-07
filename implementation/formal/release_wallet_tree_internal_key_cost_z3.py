"""Replay T2612 and certify minimum serialized control-item cost for two headers."""
import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
from functools import lru_cache
from itertools import combinations_with_replacement
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
BENCH = ROOT / 'specs/drafts/sit_bip_0002_wallet_tree_control_item_cost.py'
COUNTS = (1600, 800, 400, 200, 100, 33, 20, 16, 16)
SHALLOW = (1, 2, 3, 4, 5, 7, 7, 7, 7)
DEEP = (1, 2, 3, 4, 5, 6, 7, 8, 8)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def objects(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from objects(child)
    elif isinstance(value, list):
        for child in value:
            yield from objects(child)


def replay_benchmark():
    run = subprocess.run([sys.executable, str(BENCH)], cwd=ROOT, text=True,
                         stdout=subprocess.PIPE, check=True, timeout=90)
    decoder = json.JSONDecoder()
    for pos in (0, *(i + 1 for i, char in enumerate(run.stdout) if char == '\n')):
        if run.stdout[pos:pos + 1] != '{':
            continue
        report, _ = decoder.raw_decode(run.stdout, pos)
        if report.get('status') != 'passed':
            continue
        for case in objects(report):
            if case.get('spend_counts') != list(COUNTS):
                continue
            require(case.get('tree_shapes_checked') == 1430, 'T2612 shape count changed')
            rows = [r for r in objects(case) if r.get('cap') == 8 and 'weighted_item_B' in r]
            require(len(rows) == 1, 'Missing or ambiguous T2612 cap-eight result')
            row = rows[0]
            require(row.get('depths_in_fixture_order') == list(SHALLOW), 'T2612 depths changed')
            require(row.get('weighted_item_B') == 207810, 'T2612 byte total changed')
            return row
    raise ValueError('No passing T2612 nine-leaf receipt')


@lru_cache(maxsize=None)
def tree_shapes(leaves):
    if leaves == 1:
        return ((0,),)
    return tuple(tuple(sorted(d + 1 for d in left + right))
                 for split in range(1, leaves)
                 for left in tree_shapes(split)
                 for right in tree_shapes(leaves - split))


def item_bytes(header, depth):
    # Materialize the witness element and its CompactSize length for this domain.
    item = bytes(header) + bytes(32 * depth)
    size = len(item)
    prefix = bytes([size]) if size < 253 else b'\xfd' + size.to_bytes(2, 'little')
    return len(prefix + item)


def verify():
    row = replay_benchmark()
    shapes = tree_shapes(9)
    # Positive spend counts and strictly increasing item sizes permit sorting the
    # largest counts onto the shortest paths. A full nine-leaf tree has depth <= 8.
    profiles = set(shapes)
    kraft = {p for p in combinations_with_replacement(range(1, 9), 9)
             if sum(1 << (8 - d) for d in p) == 256}
    require(len(shapes) == 1430 and profiles == kraft, 'Tree and Kraft enumerations differ')
    require(row.get('control_item_B_in_fixture_order') == [item_bytes(1, d) for d in SHALLOW],
            'Benchmark uses a different control-item layout')
    x = z3.Int('sixth_leaf_spends')
    results = {}
    for header in (1, 33):
        def cost(profile, count):
            weights = (*COUNTS[:5], count, *COUNTS[6:])
            return sum(w * item_bytes(header, d) for w, d in zip(weights, profile))

        a, b = cost(SHALLOW, x), cost(DEEP, x)
        best = z3.If(a <= b, a, b)
        solver = z3.Solver()
        solver.add(x >= 30, x <= 35)
        solver.add(z3.Or([cost(p, x) < best for p in sorted(profiles)]))
        require(solver.check() == z3.unsat, f'Global optimality failed for header {header}')
        deltas = [cost(DEEP, n) - cost(SHALLOW, n) for n in range(30, 36)]
        expected = [128, 96, 64, 32, 0, -32] if header == 1 else [4, -30, -64, -98, -132, -166]
        require(deltas == expected, 'Crossover differs from wire arithmetic')
        totals = [cost(p, 33) for p in (SHALLOW, DEEP)]
        require(totals == ([207810, 207842] if header == 1 else [309900, 309802]), 'Fixture total mismatch')
        results[str(header)] = {'depth_7_max_total_B': totals[0], 'depth_8_candidate_total_B': totals[1],
                                'deep_minus_shallow_B_at_counts_30_to_35': deltas,
                                'cheaper_profile_counterexample': 'unsat'}
    return {'status': 'passed', 'fixture': 'T2612 nine-leaf workload', 'modeled_spends': sum(COUNTS),
            'ordered_shapes': len(shapes), 'distinct_depth_profiles': len(profiles), 'fixed_header_B': results}


SECTION = '''== How the control item changes the least-cost recovery tree

The nine-leaf wallet fixture from Turn 2612 assigns 1,600, 800, 400, 200, 100, 33, 20, 16 and 16 spends to its leaves. For each modeled spend, the wallet pays for the fixed control header, one 32-byte sibling per level and the CompactSize prefix on the whole item. That prefix grows from one byte to three at depth eight with the fixture's one-byte header. With the 33-byte Taproot header, which includes the internal key, it grows at depth seven.

Both candidate trees put the five busiest paths at depths one through five. Putting the remaining four at depths 7, 7, 7 and 7 costs 207,810 bytes over the 3,185 fixture spends with the one-byte header. Putting them at 6, 7, 8 and 8 costs 207,842 bytes. Including the internal key reverses the choice. The same trees then cost 309,900 and 309,802 bytes, respectively.

The release verifier replayed the nine-leaf benchmark and matched all 1,430 ordered tree shapes against a separate enumeration using Kraft equality. With the sixth leaf assigned any integer count from 30 through 35 and all other counts held fixed, Z3 excluded a tree cheaper than both candidates under either layout. These totals count serialized control items for a synthetic workload. R6.5 verifier pricing remains under review pending physical Linux arm64, Apple M and riscv64 reports.
'''


def archive():
    old = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in old else '\n'
    section = SECTION.replace('\n', newline).encode('utf-8')
    if SECTION.splitlines()[0].encode() in old:
        require(section in old, 'Existing archive section differs')
        return 'already recorded'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='tree-cost-', suffix='.typ', delete=False) as tmp:
        source = Path(tmp.name)
    try:
        source.write_bytes(old + (newline * 2).encode() + section)
        with tempfile.TemporaryDirectory() as folder:
            pdf = Path(folder) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)],
                           cwd=ROOT, check=True, timeout=120)
            with pdf.open('rb') as stream:
                require(stream.read(5) == b'%PDF-', 'Preview missing PDF header')
        shutil.copymode(DRAFT, source)
        require(DRAFT.read_bytes() == old, 'Archival draft changed during preview')
        os.replace(source, DRAFT)
        return 'appended after preview compilation'
    finally:
        source.unlink(missing_ok=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    receipt = verify()
    if args.archive:
        receipt['archival_draft'] = archive()
    print(json.dumps(receipt, sort_keys=True))
