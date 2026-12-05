"""LMS shared-path wire budgets. Run directly for checks, add --record to update Typst."""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
HEIGHT = 10
LEAVES = 1 << HEIGHT
WORD = 32
HEADER = struct.Struct('>4sI')
# Leaf number, LM-OTS type, randomizer, 34 chain values, LMS type.
RECORD = struct.Struct('>II32s1088sI')
NATIVE = ROOT / 'implementation/consensus/lms_shared_root_multiproof.rs'
NATIVE_SHA = '7b39afaf35e05900d99a262b2309f2a20c9521e0432e9819fb85511d1d34d3d7'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
BUDGETS = (50000, 51200)


def require(condition, message):
    if not condition:
        raise RuntimeError(str(message))


def wire_size(count, siblings):
    return HEADER.size + RECORD.size * count + WORD * siblings


def sibling_positions(indices, height):
    active = set(indices)
    result = []
    for level in range(height):
        result.extend((level, i ^ 1) for i in sorted(active) if (i ^ 1) not in active)
        active = {i // 2 for i in active}
    require(active == {0}, 'selection outside tree or empty')
    return result


def extrema(count, height):
    # Each occupied parent has two child slots. Its empty slots need proof words.
    # A contiguous prefix minimizes occupied nodes at every height. Bit-reversed
    # allocation fills distinct branches before reusing one and maximizes them.
    packed = [(count + (1 << level) - 1) >> level for level in range(height + 1)]
    spread = [min(count, 1 << (height - level)) for level in range(height + 1)]
    return tuple(sum(2 * parent - child for child, parent in zip(row, row[1:])) for row in (packed, spread))


def independent_small_tree():
    for count in range(1, 9):
        observed = [len(sibling_positions(s, 3)) for s in itertools.combinations(range(8), count)]
        require((min(observed), max(observed)) == extrema(count, 3), ('small tree', count))


def fixture_tree():
    # Structural Merkle fixture. The opaque record fields do not represent signatures.
    level = [hashlib.sha256(b'L' + i.to_bytes(4, 'big')).digest() for i in range(LEAVES)]
    tree = [level]
    while len(level) > 1:
        level = [hashlib.sha256(b'I' + left + right).digest() for left, right in zip(level[::2], level[1::2])]
        tree.append(level)
    return tree


def encode(tree, indices):
    out = bytearray(HEADER.pack(b'SIZE', len(indices)))
    for i in sorted(indices):
        out.extend(RECORD.pack(i, 4, bytes(32), bytes(1088), 6))
    for level, i in sibling_positions(indices, HEIGHT):
        out.extend(tree[level][i])
    return bytes(out)


def recover_fixture_root(wire):
    magic, count = HEADER.unpack_from(wire)
    require(magic == b'SIZE' and 1 <= count <= LEAVES, 'header')
    offset = HEADER.size
    active = {}
    previous = -1
    for _ in range(count):
        q, ots_type, _, _, lms_type = RECORD.unpack_from(wire, offset)
        offset += RECORD.size
        require(previous < q < LEAVES and (ots_type, lms_type) == (4, 6), 'record')
        previous = q
        active[q] = hashlib.sha256(b'L' + q.to_bytes(4, 'big')).digest()
    for _ in range(HEIGHT):
        parents = {}
        for p in sorted({q // 2 for q in active}):
            children = []
            for q in (2 * p, 2 * p + 1):
                if q in active:
                    children.append(active[q])
                else:
                    word = wire[offset:offset + WORD]
                    require(len(word) == WORD, 'truncated frontier')
                    children.append(word)
                    offset += WORD
            parents[p] = hashlib.sha256(b'I' + b''.join(children)).digest()
        active = parents
    require(offset == len(wire), 'unexpected trailing bytes')
    return active[0]


def solver_certificate(budget, guaranteed, possible):
    occupied = z3.IntVector('occupied', HEIGHT + 1)
    solver = z3.Solver()
    for level, n in enumerate(occupied):
        solver.add(n >= 1, n <= LEAVES >> level)
    for child, parent in zip(occupied, occupied[1:]):
        solver.add(parent <= child, child <= 2 * parent)
    count = occupied[0]
    words = z3.Sum([2 * parent - child for child, parent in zip(occupied, occupied[1:])])
    size = wire_size(count, words)
    checks = {}
    def query(name, expected, *constraints):
        solver.push()
        solver.add(*constraints)
        answer = solver.check()
        solver.pop()
        require(answer == expected, (name, str(answer)))
        checks[name] = str(answer)
    query('any_smaller_or_equal_batch_exceeds', z3.unsat, count <= guaranteed, size > budget)
    query('next_batch_can_exceed', z3.sat, count == guaranteed + 1, size > budget)
    query('largest_fitting_batch_attainable', z3.sat, count == possible, size <= budget)
    query('any_larger_batch_fits', z3.unsat, count > possible, size <= budget)
    return checks


def boundary_cases(tree, counts):
    spread_order = [int(format(i, '010b')[::-1], 2) for i in range(LEAVES)]
    rows = {}
    for count in sorted(counts):
        row = {}
        for label, selection, words in zip(('packed', 'spread'), (range(count), spread_order[:count]), extrema(count, HEIGHT)):
            wire = encode(tree, selection)
            require(len(wire) == wire_size(count, words), (label, count, 'bytes'))
            require(recover_fixture_root(wire) == tree[-1][0], (label, count, 'root'))
            if words:
                changed = wire[:-1] + bytes([wire[-1] ^ 1])
                require(recover_fixture_root(changed) != tree[-1][0], 'altered sibling accepted')
            row[label] = {'siblings': words, 'bytes': len(wire)}
        rows[count] = row
    return rows


def replay_key_scope():
    script = ROOT / 'implementation/formal/release_ots_key_reference_scope_z3.py'
    result = subprocess.run([sys.executable, str(script)], cwd=ROOT, capture_output=True, text=True, check=True)
    for line in reversed(result.stdout.splitlines()):
        try:
            data = json.loads(line)
        except ValueError:
            continue
        if isinstance(data, dict) and data.get('admitted_key_counts_for_distinct_digests') == [16]:
            require(data.get('atomic_ledger_transition') == 'proved' and data.get('cached_digest_control') == 'passed', data)
            return data
    raise RuntimeError('missing one-time-key scope receipt: ' + result.stdout[-1200:])


def record(body):
    begin = '// BEGIN release-lms-leaf-selection-budget-v1'
    end = '// END release-lms-leaf-selection-budget-v1'
    original = DRAFT.read_bytes()
    old = original.decode('utf-8')
    block = begin + '\n' + body.strip() + '\n' + end
    if begin in old or end in old:
        require(old.count(begin) == old.count(end) == 1 and old.index(begin) < old.index(end), 'ambiguous archive section')
        updated = old[:old.index(begin)] + block + old[old.index(end) + len(end):]
    else:
        updated = old + '\n\n' + block + '\n'
    # Keep source-relative includes working and keep the proof PDF out of releases/.
    staged = None
    try:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
            staged = Path(f.name)
            f.write(updated.encode('utf-8'))
        with tempfile.TemporaryDirectory() as directory:
            pdf = Path(directory) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)], cwd=ROOT, check=True)
            with pdf.open('rb') as f:
                require(f.read(5) == b'%PDF-', 'draft compilation')
        require(DRAFT.read_bytes() == original, 'archival source changed during verification')
        if updated != old:
            staged.chmod(DRAFT.stat().st_mode)
            os.replace(staged, DRAFT)
    finally:
        if staged is not None:
            staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    require(hashlib.sha256(NATIVE.read_bytes()).hexdigest() == NATIVE_SHA, 'Turn 982 native source digest changed')
    independent_small_tree()
    tree = fixture_tree()
    full_shared = len(encode(tree, range(LEAVES)))
    full_raw = wire_size(LEAVES, HEIGHT * LEAVES)
    require((full_raw, full_shared) == (1486856, 1159176), 'Turn 982 whole-tree wire counts')
    scope = replay_key_scope()
    limits = {}
    counts = set()
    for budget in BUDGETS:
        guaranteed = max(k for k in range(1, LEAVES + 1) if wire_size(k, extrema(k, HEIGHT)[1]) <= budget)
        possible = max(k for k in range(1, LEAVES + 1) if wire_size(k, extrema(k, HEIGHT)[0]) <= budget)
        limits[budget] = {'every_selection': guaranteed, 'best_selection': possible, 'z3': solver_certificate(budget, guaranteed, possible)}
        counts.update((guaranteed, guaranteed + 1, possible, possible + 1))
    rows = boundary_cases(tree, counts)
    paragraphs = ['== How leaf selection changes an LMS batch', 'Turn 982 measured 1,486,856 bytes for 1,024 signatures with separate paths. Sharing paths under one enrolled root reduced the measured bundle to 1,159,176 bytes. Independent wire accounting reproduces both whole-tree totals.']
    for budget, limit in limits.items():
        g, p = limit['every_selection'], limit['best_selection']
        paragraphs.append(f'With a {budget:,}-byte budget, every selection of {g} distinct leaves fits. A spread selection of {g + 1} takes {rows[g + 1]["spread"]["bytes"]:,} bytes. Packing the leaves together fits {p} signatures in {rows[p]["packed"]["bytes"]:,} bytes. Even the smallest bundle of {p + 1} needs {rows[p + 1]["packed"]["bytes"]:,} bytes.')
    paragraphs.extend(['These bounds cover a height-10 tree with an 8-byte header, a 1,132-byte indexed record per signature and one 32-byte word per missing sibling. Leaf indices determine the sibling order. Z3 checked both boundaries and a structural decoder recovered the root from each boundary fixture. Messages, the enrolled public key and Bitcoin transaction framing are external. Turn 982 supplies the signature benchmark. The new measurements cover serialization and tree structure. Wallets still need durable one-time leaf allocation across restores.', 'SIT-BIP-0413 R4 remains under review. Turn 981 found that a full-scope sponsor signature leaves the owner without a stable parent transaction identifier for a pre-signed child. The owner full-scope control held in the tested model. The Red-Team veto remains open.'])
    if args.record:
        record('\n\n'.join(paragraphs))
    print(json.dumps({'status': 'PASS', 'native_source_sha256': NATIVE_SHA, 'whole_tree_bytes': {'raw': full_raw, 'shared': full_shared}, 'budgets': limits, 'boundary_serializations': rows, 'key_scope_replay': scope, 'archive': 'typeset and recorded' if args.record else 'check only', 'scope': 'Structural partial-tree encoding. Native timings and signature verification were not rerun.'}, sort_keys=True))


if __name__ == '__main__':
    main()
