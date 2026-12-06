"""Measure authenticated transition-row openings for a candidate SR-1 trace layout.

Run from any directory with Python, z3-solver and Typst. The fixture is public.
No seed, private recovery trace, FRI proof or zero-knowledge masking is used.
"""
import bisect
import hashlib
import json
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
LOG_N = 18
LOG_STRIDE = 3
N = 1 << LOG_N
STRIDE = 1 << LOG_STRIDE
LANE = N // STRIDE
START = '// BEGIN release_sr1_trace_neighbor_openings_z3'
END = '// END release_sr1_trace_neighbor_openings_z3'


def digest(data):
    return hashlib.sha256(data).digest()


def u32(value):
    return struct.pack('>I', value)


def leaf(index, row):
    return digest(b'\x00' + u32(index) + row)


def branch(left, right):
    return digest(b'\x01' + left + right)


def position(index, reordered):
    if not reordered:
        return index
    step, lane = divmod(index, STRIDE)
    return lane * LANE + step


def prove_layout():
    x = z3.BitVec('logical_index', LOG_N)
    lane = lambda v: z3.Extract(LOG_STRIDE - 1, 0, v)
    step = lambda v: z3.Extract(LOG_N - 1, LOG_STRIDE, v)
    rotate = lambda v: z3.Concat(lane(v), step(v))
    p = rotate(x)
    inverse = z3.Concat(z3.Extract(LOG_N - LOG_STRIDE - 1, 0, p), z3.Extract(LOG_N - 1, LOG_N - LOG_STRIDE, p))
    claims = {'inverse': inverse == x,
              'next_including_wrap': rotate(x + STRIDE) == z3.Concat(lane(x), step(x) + 1)}
    results = {}
    for name, claim in claims.items():
        solver = z3.Solver()
        solver.add(z3.Not(claim))
        result = solver.check()
        if result != z3.unsat:
            raise RuntimeError((name, str(result)))
        results[name] = str(result)
    return results


def tree(rows, reordered):
    leaves = [None] * N
    for index, row in enumerate(rows):
        leaves[position(index, reordered)] = leaf(index, row)
    levels = [leaves]
    while len(levels[-1]) > 1:
        current = levels[-1]
        levels.append([branch(current[i], current[i + 1]) for i in range(0, len(current), 2)])
    return levels


def logical_rows(queries):
    return sorted(set(queries) | {(index + STRIDE) % N for index in queries})


def encode(rows, levels, queries, reordered):
    logical = logical_rows(queries)
    parts = [rows[index] for index in logical]
    frontier = {position(index, reordered) for index in logical}
    for level in levels[:-1]:
        missing = sorted({p ^ 1 for p in frontier} - frontier)
        parts.extend(level[p] for p in missing)
        frontier = {p // 2 for p in frontier}
    return b''.join(parts)


def verify(root, queries, reordered, wire):
    # Derive missing subtree coordinates by recursive interval splitting.
    # The encoder derives those coordinates bottom-up from sibling indices.
    logical = logical_rows(queries)
    if not logical or len(wire) % 32 or len(wire) < 32 * len(logical):
        return False
    known = {}
    for offset, index in enumerate(logical):
        physical = ((index & (STRIDE - 1)) << (LOG_N - LOG_STRIDE)) | (index >> LOG_STRIDE) if reordered else index
        known[physical] = leaf(index, wire[32 * offset:32 * (offset + 1)])
    positions = sorted(known)
    missing = []

    def visit(height, node, first, last):
        if first == last:
            missing.append((height, node))
        elif height:
            boundary = (2 * node + 1) << (height - 1)
            cut = bisect.bisect_left(positions, boundary, first, last)
            visit(height - 1, 2 * node, first, cut)
            visit(height - 1, 2 * node + 1, cut, last)

    visit(LOG_N, 0, 0, len(positions))
    if len(wire) != 32 * (len(known) + len(missing)):
        return False
    witnesses = {}
    for offset, key in enumerate(sorted(missing), start=len(known)):
        witnesses[key] = wire[32 * offset:32 * (offset + 1)]

    def rebuild(height, node):
        key = (height, node)
        if key in witnesses:
            return witnesses[key]
        if height == 0:
            return known[node]
        return branch(rebuild(height - 1, 2 * node), rebuild(height - 1, 2 * node + 1))

    return rebuild(LOG_N, 0) == root


def sample(panel, count):
    indices = set()
    counter = 0
    while len(indices) < count:
        raw = digest(b'Sitoshi public trace query v1' + u32(panel) + u32(counter))
        indices.add(int.from_bytes(raw[:4], 'big') % N)
        counter += 1
    return sorted(indices)


def measure():
    rows = [digest(b'Sitoshi public trace row v1' + u32(i)) for i in range(N)]
    cases = [(panel, count, sample(panel, count)) for count in (16, 32, 64) for panel in range(4)]
    cases.append((-1, 4, [0, STRIDE, N - STRIDE, N - 1]))
    records = {(panel, count): {'panel': panel, 'queries': count, 'distinct_rows': len(logical_rows(q))} for panel, count, q in cases}
    roots = {}
    for reordered, label in ((False, 'ordinary'), (True, 'lane_order')):
        levels = tree(rows, reordered)
        root = levels[-1][0]
        roots[label] = root.hex()
        for panel, count, queries in cases:
            wire = encode(rows, levels, queries, reordered)
            if not verify(root, queries, reordered, wire):
                raise ValueError(('honest opening rejected', label, panel, count))
            bad_row = bytes([wire[0] ^ 1]) + wire[1:]
            bad_path = wire[:-1] + bytes([wire[-1] ^ 1])
            if any(verify(root, queries, reordered, altered) for altered in (bad_row, bad_path, wire[:-32], wire + bytes(32))):
                raise ValueError(('invalid opening accepted', label, panel, count))
            if verify(root, queries, not reordered, wire):
                raise ValueError(('wrong layout accepted', label, panel, count))
            records[panel, count][label + '_bytes'] = len(wire)
        del levels
    for row in records.values():
        row['saved_bytes'] = row['ordinary_bytes'] - row['lane_order_bytes']
    return list(records.values()), roots


def check_archive():
    releases = ROOT / 'specs/releases'
    entries = {}
    for line in (releases / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        expected, filename = line.split(maxsplit=1)
        name = Path(filename.lstrip('*')).name
        actual = hashlib.sha256((releases / name).read_bytes()).hexdigest()
        if name in entries or actual != expected.lower():
            raise ValueError(('release manifest', name))
        entries[name] = actual
    if set(entries) != {p.name for p in releases.glob('Sitoshi-PQ-BTC-v*.pdf')} or not entries:
        raise ValueError('Release directory and manifest differ')
    return entries


def archive_note(records):
    lines = [START, '== Research measurements for SR-1 recovery', '',
             'Turn 1660 measured 9,270,799 bytes for a serialized proof at the first hardened child and 708.738067 ms for median verification on one host core. Turn 1665 independently produced a 9,272,399-byte child proof. Both exceeded the modeled 3,998,812-byte single-proof allowance. The 3,072,170-byte master chain-code proof fits that allowance but supplies no on-chain ownership anchor.', '',
             'The following experiment measures Merkle openings for a prospective trace verifier. The public fixture contains 262,144 rows of 32 bytes. A transition opens two rows eight positions apart, modulo the domain size. Both layouts open identical logical rows. The verifier receives the committed root, layout and query indices separately. The payload contains each distinct row once and all required sibling hashes.', '']
    for count in (16, 32, 64):
        paired = [r for r in records if r['queries'] == count and r['panel'] >= 0]
        differences = [r['saved_bytes'] for r in paired]
        lines.append(f'- {count} query pairs. Ordinary order used {min(r["ordinary_bytes"] for r in paired):,}–{max(r["ordinary_bytes"] for r in paired):,} bytes. Grouping rows by lane used {min(r["lane_order_bytes"] for r in paired):,}–{max(r["lane_order_bytes"] for r in paired):,} bytes. The paired difference (ordinary minus grouped) ranged from {min(differences):,} to {max(differences):,} bytes across four panels.')
    lines.extend(['', 'These payloads exclude the FRI layers, constraint evaluations, masking and Fiat–Shamir transcript. Full recovery-proof size and soundness remain open. This experiment changes zero consensus bytes.', END])
    return '\n'.join(lines)


def stage_note(original, records):
    text = original.decode('utf-8')
    note = archive_note(records)
    if START in text or END in text:
        if text.count(START) != 1 or text.count(END) != 1 or note not in text:
            raise ValueError('Existing benchmark section differs from the reproduced measurements')
        return 'already current'
    with tempfile.TemporaryDirectory() as out:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.sr1-openings-', suffix='.typ', delete=False) as handle:
            candidate = Path(handle.name)
        try:
            candidate.write_bytes(original + b'\n\n' + note.encode('utf-8') + b'\n')
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(out) / 'preview.pdf')], check=True)
            shutil.copymode(DRAFT, candidate)
            if DRAFT.read_bytes() != original:
                raise RuntimeError('Draft changed during measurement. Replay against the new draft.')
            candidate.replace(DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated private draft'


def main():
    original = DRAFT.read_bytes()
    manifest = check_archive()
    prior = Path(__file__).with_name('release_sr1_opened_view_byte_budget_z3.py')
    replay = subprocess.check_output([sys.executable, str(prior)], cwd=ROOT, text=True)
    previous = json.loads(replay.strip())
    if previous.get('status') != 'PASS' or previous['turn_1655']['remaining_bytes'] != 49313:
        raise RuntimeError('Turn 1663 transcript floor did not reproduce')
    checks = prove_layout()
    records, roots = measure()
    if check_archive() != manifest:
        raise RuntimeError('Release manifest changed during measurement')
    draft_status = stage_note(original, records)
    print(json.dumps({'status': 'PASS', 'layout_z3': checks, 'z3_version': z3.get_version_string(), 'turn_1663_residual_bytes': 49313, 'roots': roots, 'panels': records, 'wrap_control_panel': -1, 'public_pdf_hashes_checked': len(manifest), 'draft': draft_status, 'draft_sha256': hashlib.sha256(DRAFT.read_bytes()).hexdigest(), 'public_release': False, 'scope': 'Merkle transition openings over public fixture rows. Full recovery prover, zero knowledge, FRI soundness and device timings remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
