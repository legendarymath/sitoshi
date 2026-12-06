import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
HEIGHTS = (19, 17, 15, 13, 11)
OWNERS = 12
FIXED_BYTES = 1 + 5 * 32 + 32 * 8
BINARY_PANEL = 2671860
MARKER = '// release-sr1-quaternary-query-budget-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sibling_count(indices, height):
    nodes = set(indices)
    require(nodes and all(0 <= x < 1 << height for x in nodes), 'leaf outside tree')
    total = 0
    for _ in range(height):
        total += sum((x ^ 1) not in nodes for x in nodes)
        nodes = {x >> 1 for x in nodes}
    require(nodes == {0}, 'incomplete ascent')
    return total


def spread_bound(height, count):
    # Two children per occupied parent. Summing missing children cancels
    # intermediate levels once, leaving two root slots and minus the leaves.
    return 2 - count + sum(min(1 << depth, count) for depth in range(1, height))


def check_small_trees():
    for height in (2, 3, 4):
        for count in range(1, min(5, 1 << height) + 1):
            actual = max(sibling_count(s, height) for s in itertools.combinations(range(1 << height), count))
            require(actual == spread_bound(height, count), 'small-tree maximum differs')


def extremal_indices(q):
    # Across every consecutive k bits, the first family covers all k-bit
    # strings. For the second family, bits k places apart differ. Thus any
    # k+1 consecutive bits distinguish both families, even after projection.
    k = q.bit_length() - 1
    period = 1 << k
    result = []
    for entry in range(q):
        word = entry % period
        alternating = entry >= period
        index = 0
        for bit in range(HEIGHTS[0]):
            digit = (word >> (bit % k)) & 1
            if alternating:
                digit ^= (bit // k) & 1
            index |= digit << bit
        result.append(index)
    require(len(set(result)) == q, 'duplicate starting coset')
    return result


def count_wire(indices):
    # Four field elements per coset. Each previous opening supplies one
    # distinct field element in the next round, including on collisions.
    positions = set(indices)
    sibling_counts = []
    field_counts = []
    incoming = 0
    for height in HEIGHTS:
        leaves = {p % (1 << height) for p in positions}
        sibling_counts.append(sibling_count(leaves, height))
        field_counts.append(4 * len(leaves) - incoming)
        incoming = len(leaves)
        positions = leaves
    return {'siblings': sibling_counts, 'fields': field_counts, 'per_wallet_B': FIXED_BYTES + 32 * sum(sibling_counts) + 8 * sum(field_counts)}


def prove_panel(q):
    expected_siblings = [spread_bound(h, q) for h in HEIGHTS]
    expected = FIXED_BYTES + 32 * sum(expected_siblings) + 8 * (4 + 3 * (len(HEIGHTS) - 1)) * q
    # Relax the joint geometry. Every actual tree obeys these occupancy
    # constraints. Different rounds may collide at different depths.
    solver = z3.Solver()
    solver.set(timeout=30000)
    wire = z3.IntVal(FIXED_BYTES)
    previous = None
    for layer, height in enumerate(HEIGHTS):
        n = [z3.Int(f'n_{q}_{layer}_{d}') for d in range(height + 1)]
        solver.add(n[0] == 1, n[-1] <= q)
        for upper, lower in zip(n, n[1:]):
            solver.add(upper <= lower, lower <= 2 * upper)
        if previous is None:
            solver.add(n[-1] == q)
            fields = 4 * n[-1]
        else:
            solver.add(n[-1] <= previous, previous <= 4 * n[-1])
            fields = 4 * n[-1] - previous
        missing = z3.Sum([2 * upper - lower for upper, lower in zip(n, n[1:])])
        wire += 32 * missing + 8 * fields
        previous = n[-1]
    solver.add(wire > expected)
    result = solver.check()
    require(result == z3.unsat, f'upper bound q={q}: {result}, reason={solver.reason_unknown()}')
    witness = count_wire(extremal_indices(q))
    require(witness['siblings'] == expected_siblings, 'extremal tree witness differs')
    require(witness['fields'] == [4 * q] + [3 * q] * 4, 'extremal field witness differs')
    require(witness['per_wallet_B'] == expected, 'independent byte count differs')
    return dict(q=q, panel_B=OWNERS * expected, z3=str(result), **witness)


def reproduce_signer_gate():
    script = FORMAL / 'release_independent_signer_witness_frontier_z3.py'
    run = subprocess.run([sys.executable, str(script)], cwd=ROOT, stdout=subprocess.PIPE, text=True, check=True)
    for number in (49896, 51650):
        forms = (str(number), format(number, ','))
        require(any(re.search(r'(?<![0-9])' + re.escape(s) + r'(?![0-9])', run.stdout) for s in forms), f'Turn 1505 replay missing {number}')
    return [49896, 51650]


def verify_releases():
    manifest = {}
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        if line.strip():
            digest, name = line.split(maxsplit=1)
            name = Path(name.lstrip('*')).name
            require(name not in manifest, 'duplicate release manifest entry')
            manifest[name] = digest.lower()
    names = {f'Sitoshi-PQ-BTC-v0.{n}.pdf' for n in range(1, 8)}
    require(names == set(manifest), 'release inventory changed; refresh editorial baseline')
    for name, expected in manifest.items():
        require(hashlib.sha256((RELEASES / name).read_bytes()).hexdigest() == expected, f'digest mismatch: {name}')
    require(manifest['Sitoshi-PQ-BTC-v0.7.pdf'] == 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334', 'public v0.7 digest differs')
    return manifest


def archive(rows):
    old = DRAFT.read_bytes()
    section = f'''{MARKER}
== How many four-way queries fit the binary proof budget?
Turn 1514 serialized public FRI transcripts for 12 wallets, each with 81 initial query cosets and a polynomial evaluated at 2,097,152 points. Binary folding occupied 2,671,860 bytes and took a median 18.190414 ms to verify the panel on one core. Four-way folding occupied 1,341,692 bytes and took 9.484378 ms on the same panel. These timings apply to the measured 81-query encodings.

For the four-way format, five rounds open cosets in binary Merkle trees of heights 19, 17, 15, 13 and 11. Each wallet carries one header byte, five 32-byte roots and 32 eight-byte terminal coefficients. A sibling costs 32 bytes. A newly transmitted field element costs eight. Each preceding opening supplies one field element for the next round.

With 121 distinct starting cosets per wallet, all 12 transcripts together occupy at most {rows[121]['panel_B']:,} bytes. At 166 queries the maximum is {rows[166]['panel_B']:,} bytes. At 167 it reaches {rows[167]['panel_B']:,} bytes, above the measured binary panel. Z3 checked the upper bounds including later query collisions. Explicit position sets attain each maximum in the path encoder. This is a maximum over position sets. Finding a Fiat–Shamir transcript that selects a particular set is a separate question.

Equal soundness across arities still requires a separate analysis. The size calculation covers public FRI openings alone. Turn 1513 requires snapshot-restorable wallets to use the solo or single-holder profile. The SIT-BIP-0501 privacy veto remains open.
'''.encode('utf-8')
    if MARKER.encode() in old:
        require(old.count(MARKER.encode()) == 1 and section in old, 'existing archival section differs')
        return 'already recorded'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as work:
        candidate = Path(work) / DRAFT.name
        candidate.write_bytes(old.rstrip(b'\r\n') + b'\n\n' + section)
        # Keep the compile input beside the real source so relative imports
        # and resources resolve exactly as they do for the archival draft.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            preview = Path(handle.name)
            handle.write(candidate.read_bytes())
        try:
            pdf = Path(work) / 'preview.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(preview), str(pdf)], cwd=ROOT, check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'archival preview missing')
            require(DRAFT.read_bytes() == old, 'draft changed during verification')
            os.chmod(candidate, DRAFT.stat().st_mode)
            os.replace(candidate, DRAFT)
        finally:
            preview.unlink(missing_ok=True)
    return 'compiled and recorded'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(sum((12, 3840, 3072, 84712, 2580224)) == BINARY_PANEL, 'Turn 1514 binary accounting')
    require(sum((12, 1920, 3072, 123888, 1212800)) == 1341692, 'Turn 1514 four-way accounting')
    check_small_trees()
    rows = {q: prove_panel(q) for q in (81, 121, 166, 167)}
    require(1341692 <= rows[81]['panel_B'], 'measured four-way panel exceeds bound')
    require([rows[q]['panel_B'] for q in (121, 166, 167)] == [2062860, 2663820, 2676876], 'target mismatch')
    require(rows[166]['panel_B'] <= BINARY_PANEL < rows[167]['panel_B'], 'binary budget crossing differs')
    replay = reproduce_signer_gate()
    hashes = verify_releases()
    editorial = archive(rows) if args.archive else 'verification only'
    print(json.dumps({'status': 'PASS', 'scope': 'public four-way FRI position sets', 'rows': rows, 'measured_binary_panel_B': BINARY_PANEL, 'signer_replay_B': replay, 'release_sha256': hashes, 'archive': editorial, 'z3': z3.get_version_string()}))


if __name__ == '__main__':
    main()
