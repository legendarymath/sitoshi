"""Check SR-1H opening budgets against the wire lengths reported on Turn 1707."""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from functools import lru_cache
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
BITS = 120
ROW = 25519
EXPANSION_CAP = 77986064
STANDARD = 399580
SMALL = 29999
# (trees, serialized opening bytes from 1707, expanded bytes from 1700)
POD_ROWS = ((11, 283345, 548479867), (13, 334511, 208719901), (16, 411260, 77986064))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def wire(trees, width):
    # Fixed Turn 1707 layout: header, sibling seeds, two digests and one row per tree.
    return 12 + 16 * BITS + trees * (64 + width)


def balanced_leaves(trees):
    low, extra = divmod(BITS, trees)
    return (trees - extra) * ((1 << low) - 1) + extra * ((1 << (low + 1)) - 1)


@lru_cache(maxsize=None)
def minimum_leaves(bits, trees):
    # Enumerate the first tree's depth. The suffix is a smaller exact problem.
    if trees == 1:
        return (1 << bits) - 1
    return min((1 << depth) - 1 + minimum_leaves(bits - depth, trees - 1)
               for depth in range(1, bits - trees + 2))


def budget_query(cap, width_floor, expected, fixed=None):
    count, width = z3.Ints('count width')
    solver = z3.SolverFor('QF_LIA')
    solver.add(width >= width_floor)
    # At a fixed tree count all allocations have the same wire cost. At least one
    # allocation attains minimum_leaves, so this disjunction is exact for feasibility.
    solver.add(z3.Or(*[z3.And(count == t, wire(t, width) <= cap,
                               minimum_leaves(BITS, t) * width <= EXPANSION_CAP)
                       for t in range(1, BITS + 1)]))
    if fixed is not None:
        solver.add(count == fixed, width == width_floor)
    result = solver.check()
    require(result == expected, f'budget {cap}, width {width_floor}, trees {fixed}: {result}')
    return str(result)


def certificate():
    for t in range(1, BITS + 1):
        require(balanced_leaves(t) == minimum_leaves(BITS, t), f'depth minimum at {t}')
    for t, size, expanded in POD_ROWS:
        require(wire(t, ROW) == size, f'Turn 1707 wire at {t}')
        require(minimum_leaves(BITS, t) * ROW == expanded, f'Turn 1700 expansion at {t}')
    limits = []
    for cap, count, width in ((STANDARD, 16, 24789), (SMALL, 11, 2487)):
        feasible = budget_query(cap, width, z3.sat, fixed=count)
        one_more = budget_query(cap, width + 1, z3.unsat)
        size = wire(count, width)
        limits.append(dict(wire_cap=cap, trees=count, row_bytes=width,
                           wire_bytes=size, remaining_bytes=cap - size,
                           expanded_bytes=width * minimum_leaves(BITS, count),
                           endpoint=feasible, any_larger_row=one_more))
    # Independent fixed-width check: minimize expansion with only the wire cap enforced.
    candidates = [(ROW * minimum_leaves(BITS, t), t) for t in range(1, BITS + 1)
                  if wire(t, ROW) <= STANDARD]
    best, trees = min(candidates)
    require((best, trees) == (97610175, 15), 'full-width expansion endpoint')
    require(best > EXPANSION_CAP, 'full width unexpectedly fits both budgets')
    return dict(limits=limits, full_width_under_wire_cap=dict(trees=trees,
                row_bytes=ROW, wire_bytes=wire(trees, ROW), minimum_expanded_bytes=best))


def replay(filename):
    path = ROOT / 'implementation/formal' / filename
    run = subprocess.run([sys.executable, '-B', str(path)], cwd=ROOT,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
    require(run.returncode == 0, f'{filename} failed\n' + run.stdout[-2000:].decode(errors='replace'))
    return dict(file=filename, sha256=hashlib.sha256(path.read_bytes()).hexdigest(), exit=run.returncode)


def archive(result):
    standard, small = result['limits']
    full = result['full_width_under_wire_cap']
    marker = '// release-sr1h-serialized-opening-limits-v1'
    section = f'''{marker}
== Recovery witness size under two verifier budgets

Turn 1707 serialized synthetic VOLE openings for a 204,150-bit witness. The 11-, 13- and 16-tree records occupied 283,345, 334,511 and 411,260 bytes. The corresponding Turn 1700 expansion workloads were 548,479,867, 208,719,901 and 77,986,064 bytes. Expansion counts measure generator output. Turn 1707 measured median one-core verification of the 16-tree record at 191.215 ms with direct reconstruction and 200.216 ms with folding.

The sizing model fixes 120 challenge bits, 16 bytes per sibling seed, a 12-byte header, and 64 digest bytes plus one full correction row per tree. These charges reproduce all three recorded lengths. For depth d the verifier expands two to the power d minus one leaves. An exact depth enumeration and Z3 check cover all allocations into positive-depth trees under a budget of 77,986,064 expanded bytes.

At the measured row width of {ROW:,} bytes, the lowest expansion workload within the 399,580-byte allowance is {full['minimum_expanded_bytes']:,} bytes, using {full['trees']} trees. Meeting both budgets requires a row of at most {standard['row_bytes']:,} bytes. The 16-tree endpoint uses {standard['wire_bytes']:,} bytes and leaves zero bytes for the rest of the proof. For a complete record strictly below 30,000 bytes, the largest modeled row is {small['row_bytes']:,} bytes. Its 11-tree opening uses {small['wire_bytes']:,} bytes. Both endpoints describe opening layouts. A private recovery circuit at either width, a serialized payment-bound proof and full-verifier CPU remain open. SIT-BIP-0501 remains under review.
'''
    original = DRAFT.read_bytes()
    text = original.decode('utf-8').replace('\r\n', '\n')
    if marker in text:
        require(text.count(marker) == 1 and section in text, 'existing archive entry differs')
        return 'already recorded'
    with tempfile.TemporaryDirectory() as work:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
            candidate = Path(out.name)
        try:
            candidate.write_bytes(original + b'\n\n' + section.encode())
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                            str(Path(work) / 'draft.pdf')], cwd=ROOT, check=True, timeout=90)
            require(DRAFT.read_bytes() == original, 'draft changed during compile, retry against current text')
            candidate.chmod(DRAFT.stat().st_mode)
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'recorded after private compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    result = certificate()
    result['independent_replays'] = [replay(f) for f in (
        'release_mldsa44_hint_reference_crossover_z3.py', 'release_sr1_opened_view_byte_budget_z3.py')]
    result['archive'] = archive(result) if args.record else 'check only'
    result.update(status='PASS', z3=z3.get_version_string(), serialized_recovery_proof_bytes=None,
                  modeled_sizes_only=True, public_release_requested=False)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
