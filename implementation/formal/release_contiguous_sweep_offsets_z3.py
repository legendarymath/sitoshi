"""Check the Turn 56 opening-weight envelope for 256 consecutive deposits."""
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
COUNT = 256
WIDTHS = tuple(1 << depth for depth in range(COUNT.bit_length()))
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
MIGRATION = ROOT / 'implementation/formal/migration_destination_binding_z3.py'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_HASH = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
MIGRATION_HASH = '5e52846b6dcae9cdd4c455185051b600c8bf197b82948f9f26730b4ecaa2e59d'
# (singleton transaction WU, tree transaction WU, heads, child HMACs)
ALIGNED = (54648, 46489, 1, 510)
SHIFTED = (54648, 46751, 9, 494)
TITLE = '= Tree openings for 256 consecutive deposits'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def maximal_cover(start):
    end = start + COUNT
    cursor = start
    cover = []
    while cursor < end:
        width = next(w for w in reversed(WIDTHS) if cursor % w == 0 and cursor + w <= end)
        cover.append(width)
        cursor += width
    return cover


def opening_weight(cover):
    # Only the opening fields vary. Every input keeps one CompactSize length.
    # The payload lengths are 32 for a singleton, 33 for a subtree head and
    # zero for each continuation. Payload contents do not affect wire weight.
    fields = bytearray()
    for width in cover:
        size = 32 if width == 1 else 33
        fields.append(size)
        fields.extend(bytes(size))
        fields.extend(bytes(width - 1))
    return len(fields)


def cheapest_payload(start):
    # Independently try every legal first opening at each position, including
    # splitting a subtree even when a larger opening fits. Framing is constant.
    best = [0] * (COUNT + 1)
    for pos in range(COUNT - 1, -1, -1):
        costs = []
        for width in WIDTHS:
            if pos + width <= COUNT and (start + pos) % width == 0:
                head_bytes = 32 if width == 1 else 33
                costs.append(head_bytes + best[pos + width])
        best[pos] = min(costs)
    return best[0]


def check_offsets():
    singleton_wu = opening_weight([1] * COUNT)
    rows = []
    for start in range(COUNT):
        cover = maximal_cover(start)
        chosen_wu = opening_weight(cover)
        require(sum(cover) == COUNT, ('incomplete cover', start))
        require(chosen_wu == COUNT + cheapest_payload(start), ('nonminimal cover', start))
        saved = singleton_wu - chosen_wu
        calls = sum(2 * (width - 1) for width in cover)
        rows.append((saved, len(cover), calls))
    for receipt, row in ((ALIGNED, rows[0]), (SHIFTED, min(rows))):
        baseline, chosen, heads, calls = receipt
        require(row == (baseline - chosen, heads, calls), ('Turn 56 receipt', receipt, row))
    return rows


def solver_checks(rows):
    start = z3.Int('first_deposit_offset')
    # Count complete width-w aligned cells in [start, start + COUNT). A
    # complete parent removes both of its children from the maximal cover.
    # All candidate widths divide 256. Translation by 256 preserves alignment.
    def full(width):
        count = (start + COUNT) / width - (start + width - 1) / width
        return z3.If(count > 0, count, 0)

    heads = [full(w) - 2 * full(2 * w) for w in WIDTHS]
    head_count = z3.Sum(heads)
    covered = z3.Sum([w * n for w, n in zip(WIDTHS, heads)])
    saved = 32 * COUNT - 32 * heads[0] - 33 * (head_count - heads[0])
    low = SHIFTED[0] - SHIFTED[1]
    high = ALIGNED[0] - ALIGNED[1]
    solver = z3.Solver()
    solver.set(timeout=10000)
    solver.add(start >= 0, start < COUNT)
    results = {}

    def query(name, condition, expected):
        solver.push()
        solver.add(condition)
        actual = solver.check()
        if actual != expected:
            detail = solver.model() if actual == z3.sat else solver.reason_unknown() if actual == z3.unknown else actual
            raise ValueError((name, str(detail)))
        results[name] = str(actual)
        solver.pop()

    query('incomplete_or_negative_cover', z3.Or(covered != COUNT, *[n < 0 for n in heads]), z3.unsat)
    query('saving_outside_receipt_endpoints', z3.Or(saved < low, saved > high), z3.unsat)
    query('upper_endpoint_differs_from_aligned_case', (saved == high) != (start == 0), z3.unsat)
    query('lower_endpoint_differs_from_odd_offset_case', (saved == low) != (start % 2 == 1), z3.unsat)
    query('both_endpoints_reachable_high', saved == high, z3.sat)
    query('both_endpoints_reachable_low', saved == low, z3.sat)
    # Check every interior value against the independently serialized fields.
    for offset, (wire_saving, wire_heads, _) in enumerate(rows):
        value = z3.IntVal(offset)
        for expr, expected in ((saved, wire_saving), (head_count, wire_heads)):
            actual = z3.simplify(z3.substitute(expr, (start, value))).as_long()
            require(actual == expected, ('cell count vs serialization', offset, actual, expected))
    return results


def replay_external():
    run = subprocess.run([sys.executable, str(MIGRATION)], cwd=ROOT, capture_output=True, timeout=60)
    if run.returncode:
        raise RuntimeError(run.stderr.decode(errors='replace')[-3000:])
    observed = digest(run.stdout)
    require(observed == MIGRATION_HASH, ('external destination-binding stdout changed', observed))
    return observed


def render(source, output):
    cli = shutil.which('typst')
    if cli:
        subprocess.run([cli, 'compile', '--root', str(ROOT), str(source), str(output)], cwd=ROOT, check=True, timeout=60)
    else:
        import typst
        typst.compile(str(source), output=str(output), root=str(ROOT))
    with output.open('rb') as stream:
        require(stream.read(5) == b'%PDF-', 'draft render did not produce a PDF')


def archive(rows):
    smallest = min(row[0] for row in rows)
    largest = max(row[0] for row in rows)
    odd_count = sum(row[0] == smallest for row in rows)
    section = (TITLE + '\n\n'
        + f'For 256 consecutive tree-derived deposits spent in increasing index order, the Turn 56 opening format saves {smallest:,} to {largest:,} WU against singleton openings for the same deposits. An aligned start attains the upper endpoint. Every odd starting index attains the lower endpoint ({odd_count} of 256 offsets). A wallet can estimate this part of the fee from the deposit indices before it signs.\n\n'
        + f'Turn 56 measured {ALIGNED[0]:,} WU with singleton openings, {ALIGNED[1]:,} WU for its aligned tree transaction and {SHIFTED[1]:,} WU for its shifted transaction. The release check independently serializes the varying fields, finds the cheapest legal cover at every offset and checks both extrema with Z3. The comparison assumes one shared authority, a complete interval within one tree and otherwise identical transaction fields. Gaps, reordered inputs and the earlier Turn 17 encoding require separate measurements.\n')
    before = DRAFT.read_bytes()
    old_text = before.decode('utf-8').replace('\r\n', '\n')
    if TITLE in old_text:
        require(section in old_text, 'existing archival section differs from the checked result')
        return 'already present', digest(before)
    addition = ('\n\n' + section).encode('utf-8')
    if b'\r\n' in before:
        addition = addition.replace(b'\n', b'\r\n')
    candidate = before + addition
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stage:
        staged = Path(stage.name)
    try:
        staged.write_bytes(candidate)
        staged.chmod(DRAFT.stat().st_mode & 0o777)
        with tempfile.TemporaryDirectory() as temp:
            render(staged, Path(temp) / 'archive-check.pdf')
        require(DRAFT.read_bytes() == before, 'archival draft changed during rendering')
        staged.replace(DRAFT)
    finally:
        if staged.exists():
            staged.unlink()
    return 'rendered and appended', digest(candidate)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    rows = check_offsets()
    proofs = solver_checks(rows)
    external = replay_external()
    public_hash = digest(PUBLIC.read_bytes())
    require(public_hash == PUBLIC_HASH, 'published v0.1 digest mismatch')
    histogram = {}
    for saving, _, _ in rows:
        histogram[saving] = histogram.get(saving, 0) + 1
    edit, draft_hash = archive(rows) if args.update_draft else ('read only', digest(DRAFT.read_bytes()))
    print(json.dumps({'offsets': len(rows), 'offset_count_by_saving_WU': dict(sorted(histogram.items())), 'proofs': proofs, 'z3_version': z3.get_version_string(), 'migration_stdout_sha256': external, 'public_v01_sha256': public_hash, 'archival_edit': edit, 'archival_typst_sha256': draft_hash}, indent=2))
    print('PASS contiguous sweep opening weights, minimum covers, Z3 endpoints and migration replay')


if __name__ == '__main__':
    main()
