"""Check aligned reads of the six literal upper siblings above the SLH-128s height-three cut."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.2.pdf'
PDF_HASH = '36bc8ea020a31376dfedcd37ecee1ec1f66e754369ef3c77696ecf5c2d3de158'
SWEEP = ROOT / 'benchmarks/pq_shared_sweep_with_deposit_checks.json'
SWEEP_HASH = '2b210ad825abd509b98b530f50e6273a8574bc3fe9e3084c1f375483ce194afd'
PAGE = 512
NODE = 16
POSITIONS = 64
MARK = '// release-slh128s-aligned-wallet-pages-v1'


def check(ok, message):
    if not ok:
        raise ValueError(message)


def required(position):
    # One-based binary heap. Nodes 64 through 127 are the height-three cut.
    return tuple(((POSITIONS + position) >> level) ^ 1 for level in range(6))


def placement_bounds():
    paths = [required(p) for p in range(POSITIONS)]
    seen = set()
    for level in range(6):
        siblings = [path[level] for path in paths]
        occupied = set(siblings)
        check(seen.isdisjoint(occupied), 'node address reused across levels')
        check(all(siblings.count(node) == 2**level for node in occupied), 'incorrect sibling multiplicity')
        seen.update(occupied)

    # Each selected position needs one sibling at each level. A single stored
    # node can serve at most 2**level of those positions. These necessary
    # conditions apply to arbitrary choices of page contents and positions.
    distinct = [z3.Int(f'distinct_{level}') for level in range(6)]
    proofs = {}
    for selected, minimum in ((16, 32), (17, 37)):
        solver = z3.Solver()
        for level, count in enumerate(distinct):
            solver.add(count >= 0, count <= POSITIONS >> level, selected <= count * 2**level)
        solver.add(z3.Sum(distinct) < minimum)
        result = solver.check()
        check(result == z3.unsat, f'page lower bound for {selected} returned {result}')
        witness = set().union(*(paths[p] for p in range(selected)))
        check(len(witness) == minimum, 'constructive upper bound disagrees')
        proofs[str(selected)] = {'minimum_distinct_siblings': minimum, 'below_minimum': str(result)}
    return proofs


def tree_hash(data):
    return hashlib.sha256(data).digest()[:NODE]


def parent(left, right):
    return tree_hash(b'parent/' + left + right)


def fixture(seed):
    # The placement is independent of hash values. This labeled tree tests
    # ordering and reconstruction; it does not implement the SLH signer.
    levels = [[tree_hash(b'cut/' + seed + bytes([p])) for p in range(POSITIONS)]]
    while len(levels[-1]) > 1:
        lower = levels[-1]
        levels.append([parent(lower[i], lower[i + 1]) for i in range(0, len(lower), 2)])
    values = {len(row) + i: value for row in levels for i, value in enumerate(row)}
    check(len(set(values.values())) == len(values), 'ambiguous fixture labels')
    return levels, values


def check_path(position, siblings, levels):
    value = levels[0][position]
    for row, sibling in zip(levels[:-1], siblings, strict=True):
        check(sibling == row[position ^ 1], 'serialized sibling mismatch')
        value = parent(sibling, value) if position & 1 else parent(value, sibling)
        position //= 2
    check(value == levels[-1][0], 'root mismatch')


def replay(name, layout, levels, values):
    # Each inner list is one page. Unused tail bytes model aligned storage.
    # The lookup tables depend only on public tree geometry and can be fixed in firmware.
    tables = []
    payload = bytearray()
    for nodes in layout:
        check(len(nodes) == len(set(nodes)) and len(nodes) <= PAGE // NODE, 'invalid page layout')
        tables.append({node: i * NODE for i, node in enumerate(nodes)})
        raw = b''.join(values[node] for node in nodes)
        payload.extend(raw.ljust(PAGE, b'\0'))
    calls = []
    with tempfile.TemporaryFile() as stream:
        stream.write(payload)
        stream.flush()
        for position in range(POSITIONS):
            pages_read = {}
            siblings = []
            for node in required(position):
                if name == 'grouped':
                    page = position // 16
                else:
                    page = next(i for i, table in enumerate(tables) if node in table)
                offset = tables[page][node]
                if page not in pages_read:
                    data = os.pread(stream.fileno(), PAGE, page * PAGE)
                    check(len(data) == PAGE, 'short aligned read')
                    pages_read[page] = data
                siblings.append(pages_read[page][offset:offset + NODE])
            check_path(position, siblings, levels)
            calls.append(len(pages_read))
    expected = 1 if name == 'grouped' else 3
    check(calls == [expected] * POSITIONS, f'unexpected read counts for {name}')
    return {'positions': len(calls), 'minimum_calls': min(calls), 'maximum_calls': max(calls),
            'total_pread_calls': sum(calls), 'returned_bytes_per_position': expected * PAGE,
            'node_payload_bytes': sum(map(len, layout)) * NODE, 'aligned_file_bytes': len(payload)}


def check_layouts():
    order = [node for level in range(6) for node in range(POSITIONS >> level, (2 * POSITIONS) >> level)]
    packed = [order[i:i + PAGE // NODE] for i in range(0, len(order), PAGE // NODE)]
    grouped = [sorted(set().union(*(required(p) for p in range(base, base + 16))))
               for base in range(0, POSITIONS, 16)]
    check(len(order) == 126 and list(map(len, grouped)) == [32] * 4, 'unexpected slot counts')
    check(set().union(*grouped) == set(order), 'layout lost a public node')
    receipts = []
    for seed in (b'first', b'second'):
        levels, values = fixture(seed)
        receipts.append({name: replay(name, layout, levels, values)
                         for name, layout in [('packed', packed), ('grouped', grouped)]})
    return receipts


def update_archive():
    addition = '''// release-slh128s-aligned-wallet-pages-v1
== One aligned read for six SLH-DSA upper siblings

A wallet using the height-three cut can group the 64 payment positions into four sets of 16. Each set needs 32 distinct public sibling hashes to serve all its positions. Storing those hashes together fills one aligned 512-byte page. The four pages hold 2,048 bytes of node payload. Packing each distinct hash once in ascending order of tree height uses 2,016 bytes and occupies the same four aligned pages. For each position the packed layout reads three pages and the grouped layout reads one. The requested six hashes occupy 96 bytes.

The bound applies when a payment retrieves all six sibling hashes literally from one page, with an empty read cache and no upper sibling supplied by another source. At each successive height a stored sibling can serve 1, 2, 4, 8, 16 or 32 positions. Serving 17 positions on one page would therefore require at least 37 distinct slots across the six heights. A page holds 32 slots. Four pages suffice and are the minimum for all 64 positions under this rule. The RunPod replay checked the ordered hashes and reconstructed root for every position in two labeled trees. The read counts describe Linux file requests. Flash-controller traffic, firmware latency and signer RAM remain unmeasured.
'''
    original = DRAFT.read_bytes()
    encoded = addition.encode('utf-8')
    if MARK.encode() in original:
        check(original.count(MARK.encode()) == 1 and encoded in original, 'archive marker content differs')
        return 'already present'
    candidate = original + b'\n\n' + encoded
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
        staged = Path(out.name)
    try:
        staged.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as temporary:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged),
                            str(Path(temporary) / 'preview.pdf')], cwd=ROOT, check=True)
        check(DRAFT.read_bytes() == original, 'draft changed during verification')
        staged.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
        os.replace(staged, DRAFT)
    finally:
        staged.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    digests = {}
    for path, expected in ((PDF, PDF_HASH), (SWEEP, SWEEP_HASH)):
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
        check(actual == expected, f'receipt digest differs for {path.name}')
        digests[path.name] = actual
    proofs = placement_bounds()
    receipts = check_layouts()
    # Replay the existing BIP-341 and Sitoshi digest gate before changing the draft.
    subprocess.run([sys.executable, str(ROOT / 'implementation/formal/release_bip341_four_midstates_z3.py')],
                   cwd=ROOT, check=True)
    archive = update_archive() if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'z3': proofs, 'aligned_reads_by_fixture': receipts,
                      'receipt_sha256': digests, 'archive': archive, 'physical_flash_measured': False}, sort_keys=True))


if __name__ == '__main__':
    main()
