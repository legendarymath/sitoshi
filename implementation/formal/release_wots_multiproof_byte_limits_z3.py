"""Check the byte envelope of Turn 2191's fixed-width WOTS+ opening format.

Each selected leaf contributes one 67 x 32 byte opening. Each missing sibling
subtree contributes one 32 byte digest. The decoder already knows the distinct
leaf indices. Transaction bytes, index transmission and transport framing are
outside this model. The membership fixture uses synthetic leaves. Signature
verification and timing belong to the existing native benchmark.
"""
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
HEIGHT = 10
LEAVES = 1 << HEIGHT
DIGEST = 32
OPENING = 67 * DIGEST
PUBLIC_SHA = '36bc8ea020a31376dfedcd37ecee1ec1f66e754369ef3c77696ecf5c2d3de158'
HEADING = '= WOTS+ opening bytes at the 50 kB boundary'
# Complete packed byte counts from the Turn 2191 native RunPod panel. The
# 16-consecutive value was outside the supplied output excerpt and is excluded.
PUBLISHED = {(16, 'spread'): 37376, (64, 'consecutive'): 137344,
             (64, 'spread'): 145408, (256, 'consecutive'): 548928,
             (256, 'spread'): 565248, (1024, 'consecutive'): 2195456}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def make_tree():
    levels = [[digest(b'leaf' + i.to_bytes(2, 'big')) for i in range(LEAVES)]]
    for _ in range(HEIGHT):
        row = levels[-1]
        levels.append([digest(row[i] + row[i + 1]) for i in range(0, len(row), 2)])
    return levels


def encode_path(levels, indices):
    active = set(indices)
    out = bytearray()
    for level in levels[:-1]:
        for idx in sorted(active):
            if (idx ^ 1) not in active:
                out.extend(level[idx ^ 1])
        active = {idx // 2 for idx in active}
    return bytes(out)


def verify_path(leaves, indices, proof, root):
    active = {i: leaves[i] for i in indices}
    cursor = 0
    for _ in range(HEIGHT):
        parents = {}
        for parent in sorted({i // 2 for i in active}):
            children = []
            for child in (2 * parent, 2 * parent + 1):
                if child in active:
                    children.append(active[child])
                else:
                    sibling = proof[cursor:cursor + DIGEST]
                    require(len(sibling) == DIGEST, 'short sibling digest')
                    children.append(sibling)
                    cursor += DIGEST
            parents[parent] = digest(children[0] + children[1])
        active = parents
    require(cursor == len(proof) and active == {0: root}, 'membership replay failed')


def symbolic_gate():
    # a[d] counts occupied subtrees d edges down from the root. Each has one
    # or two occupied children. The absent children are exactly the proof nodes.
    a = z3.IntVector('occupied', HEIGHT + 1)
    base = [a[0] == 1]
    for parent, child in zip(a, a[1:]):
        base.extend((parent <= child, child <= 2 * parent))
    k = a[-1]
    siblings = z3.Sum([2 * p - c for p, c in zip(a, a[1:])])
    packed = OPENING * k + DIGEST * siblings
    lower_levels, upper_levels = [], []
    for d in range(1, HEIGHT):
        span = 1 << (HEIGHT - d)
        lower_levels.append((k + span - 1) / span)
        upper_levels.append(z3.If(k <= 1 << d, k, 1 << d))
    lower = 2 - k + z3.Sum(lower_levels)
    upper = 2 - k + z3.Sum(upper_levels)
    queries = {'outside_envelope': z3.Or(siblings < lower, siblings > upper),
               'up_to_21_over_decimal_limit': z3.And(k <= 21, packed >= 50000),
               'up_to_22_over_binary_limit': z3.And(k <= 22, packed >= 51200),
               '24_or_more_under_binary_limit': z3.And(k >= 24, packed < 51200)}
    results = {}
    for name, violation in queries.items():
        solver = z3.Solver()
        solver.set(timeout=60000)
        solver.add(*base, violation)
        result = solver.check()
        require(result == z3.unsat, f'{name}: {result}')
        results[name] = str(result)
    return results


def replay():
    tree = make_tree()
    # Reversing the ten index bits fills every prefix at a depth before
    # assigning a second leaf to a prefix there. This attains the upper bound.
    spread = [int(format(i, '010b')[::-1], 2) for i in range(LEAVES)]
    boundary = {}
    published = {}
    for k in range(1, LEAVES + 1):
        min_nodes = 2 - k + sum((k + (1 << h) - 1) // (1 << h) for h in range(1, HEIGHT))
        max_nodes = 2 - k + sum(min(k, 1 << d) for d in range(1, HEIGHT))
        sizes = {}
        for layout, indices, expected in [('consecutive', range(k), min_nodes), ('spread', spread[:k], max_nodes)]:
            path = encode_path(tree, indices)
            require(len(path) == DIGEST * expected, f'{k}/{layout}: envelope endpoint')
            size = k * OPENING + len(path)
            sizes[layout] = size
            if (k, layout) in PUBLISHED or k in (1, 21, 22, 23, 24, 1024):
                verify_path(tree[0], indices, path, tree[-1][0])
            if (k, layout) in PUBLISHED:
                require(size == PUBLISHED[k, layout], f'{k}/{layout}: archived packed size')
                published[f'{k}/{layout}'] = size
        if k in (21, 22, 23, 24):
            boundary[k] = sizes
    # Seventh published count is the authentication saving on the full tree.
    removed = LEAVES * HEIGHT * DIGEST - len(encode_path(tree, range(LEAVES)))
    require(removed == 327680 and len(published) == 6, 'native panel coverage')
    require(boundary[21]['spread'] < 50000 <= boundary[22]['spread'] < 51200, 'decimal boundary')
    require(boundary[23]['consecutive'] < 50000 < 51200 <= boundary[23]['spread'], 'layout-sensitive boundary')
    require(boundary[24]['consecutive'] >= 51200, 'best-case boundary')
    return boundary, published, removed


def archive(boundary, removed):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    b = boundary
    section = (f'{HEADING}\n\n'
               f'Turn 2191 verified independent WOTS+ signatures under one 1,024-leaf root. Each input supplies {OPENING:,} opening bytes. At full occupancy the shared proof removes {removed:,} authentication bytes and the openings still occupy {LEAVES * OPENING:,} bytes.\n\n'
               f'For any placement of 21 leaves the opening and proof together occupy at most {b[21]["spread"]:,} bytes. For 22 leaves the maximum is {b[22]["spread"]:,} bytes. Thus 21 inputs always fit below 50,000 bytes and 22 always fit below 50 KiB. At 23 inputs the attainable endpoints are {b[23]["consecutive"]:,} and {b[23]["spread"]:,} bytes. At 24 inputs even the smallest layout occupies {b[24]["consecutive"]:,} bytes.\n\n'
               'The solver counts occupied subtrees at each depth. Each missing child contributes one sibling digest. Consecutive leaves attain the minimum at every batch size. Selecting leaves in bit-reversed index order attains the maximum. The decoder must already know the leaf positions. Transaction framing, index transmission, signer backup safety and other proof systems fall outside this bound.\n')
    original = draft.read_bytes()
    old_text = original.decode('utf-8').replace('\r\n', '\n')
    if HEADING in old_text:
        require(old_text.count(HEADING) == 1 and section in old_text, 'conflicting archive entry')
        return 'already present'
    addition = '\n\n' + section
    if b'\r\n' in original:
        addition = addition.replace('\n', '\r\n')
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as temp:
        candidate = Path(temp.name)
    try:
        candidate.write_bytes(original + addition.encode('utf-8'))
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp) / 'check.pdf')], cwd=ROOT, check=True)
        require(draft.read_bytes() == original, 'draft changed during compilation')
        os.chmod(candidate, stat.S_IMODE(draft.stat().st_mode))
        os.replace(candidate, draft)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.2.pdf'
    require(hashlib.sha256(pdf.read_bytes()).hexdigest() == PUBLIC_SHA, 'v1.2 digest mismatch')
    proofs = symbolic_gate()
    boundary, counts, removed = replay()
    status = archive(boundary, removed)
    print(json.dumps({'status': 'PASS', 'archive': status, 'v12_sha256': PUBLIC_SHA,
                      'native_packed_bytes_reproduced': counts, 'full_tree_auth_bytes_removed': removed,
                      'extreme_layouts_checked': 2 * LEAVES, 'boundary_bytes': boundary,
                      'z3': proofs, 'new_signature_timings': False}, sort_keys=True))


if __name__ == '__main__':
    main()
