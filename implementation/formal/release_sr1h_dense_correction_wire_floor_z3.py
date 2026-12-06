"""SR-1H exact correction wire and opening-work tradeoff. Run with --archive to record a passing result."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
WIDTH = 195590  # R9.7 witness retained by R9.8, independently recounted at Turn 1754.
INDEX_BITS = 128
TARGET = 30000
TAG = '== SR-1H recovery wire budget for dense tree corrections'
PUBLIC_HASH = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'


def ceil_bytes(bits):
    return (bits + 7) // 8


def parent(tree, layout):
    if layout == 'star':
        return 0
    if layout == 'chain':
        return tree - 1
    raise ValueError(layout)


def fixture(trees):
    mask = (1 << WIDTH) - 1
    return [int.from_bytes(hashlib.shake_256(b'Sitoshi/dense-wire/fixture/v1' + bytes([i])).digest(ceil_bytes(WIDTH)), 'little') & mask for i in range(trees)]


def encode(rows, layout):
    # A single bit stream lets adjacent rows share a partial byte.
    packed = 0
    for tree in range(len(rows) - 1, 0, -1):
        difference = rows[tree] ^ rows[parent(tree, layout)]
        packed = (packed << WIDTH) | difference
    return packed.to_bytes(ceil_bytes(WIDTH * (len(rows) - 1)), 'little')


def decode(blob, trees, layout, anchor):
    bit_count = WIDTH * (trees - 1)
    if len(blob) != ceil_bytes(bit_count):
        raise ValueError('incorrect correction length')
    data = int.from_bytes(blob, 'little')
    if data >> bit_count:
        raise ValueError('nonzero final padding')
    rows = [anchor]
    low = (1 << WIDTH) - 1
    for tree in range(1, trees):
        rows.append(rows[parent(tree, layout)] ^ (data & low))
        data >>= WIDTH
    return rows


def require_unsat(disagreement):
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(disagreement)
    result = solver.check()
    if result != z3.unsat:
        raise RuntimeError('expected unsat, got ' + str(result))


def prove_basis(trees, layout):
    # All coordinates obey the same XOR equations. Prove both directions for
    # one symbolic coordinate, including an arbitrary verifier-known anchor.
    rows = [z3.BitVec('row_' + str(i), 1) for i in range(trees)]
    edges = [rows[i] ^ rows[parent(i, layout)] for i in range(1, trees)]
    recovered = [rows[0]]
    for i, edge in enumerate(edges, 1):
        recovered.append(recovered[parent(i, layout)] ^ edge)
    require_unsat(z3.Or(*[a != b for a, b in zip(rows, recovered)]))

    targets = [z3.BitVec('edge_' + str(i), 1) for i in range(1, trees)]
    preimage = [rows[0]]
    for i, target in enumerate(targets, 1):
        preimage.append(preimage[parent(i, layout)] ^ target)
    require_unsat(z3.Or(*[(preimage[i] ^ preimage[parent(i, layout)]) != targets[i - 1] for i in range(1, trees)]))


def minimum_leaves(trees):
    # D full binary levels disclose 2**D - 1 leaves. Moving one level
    # from a depth b to a depth a, b >= a+2, saves 2**(b-1) - 2**a leaves.
    depth, deeper = divmod(INDEX_BITS, trees)
    return (trees - deeper) * ((1 << depth) - 1) + deeper * ((1 << (depth + 1)) - 1)


def certify_minimum(trees):
    # Affine lower support of the integer cost at adjacent depths q and q+1.
    # Summing this inequality over all trees proves the bound for every
    # positive depth vector of total 128. The balanced vector attains it.
    q = INDEX_BITS // trees
    slope = 1 << q
    gaps = [((1 << d) - 1) - ((slope - 1) + slope * (d - q)) for d in range(1, INDEX_BITS + 1)]
    if min(gaps) < 0:
        raise AssertionError('invalid depth lower bound')
    total_lower = trees * (slope - 1) + slope * (INDEX_BITS - trees * q)
    if total_lower != minimum_leaves(trees):
        raise AssertionError('balanced layout did not attain lower bound')


def opening_bytes(trees):
    # Turn 1757 profile: 128 sibling seeds, one hidden digest per tree,
    # one detached commitment. Charge the detached bytes exactly once.
    return INDEX_BITS * 16 + trees * 32 + 32


def floor_bytes(trees):
    return opening_bytes(trees) + ceil_bytes((trees - 1) * WIDTH)


def frontier(leaf_cap):
    eligible = [n for n in range(1, INDEX_BITS + 1) if minimum_leaves(n) <= leaf_cap]
    best = min(eligible, key=floor_bytes)
    if best <= 1:
        raise AssertionError('unexpected one-tree optimum')
    available_bits = (TARGET - opening_bytes(best)) * 8
    width_limit = available_bits // (best - 1)
    n = z3.Int('tree_count')
    require_unsat(z3.Or(*[z3.And(n == t, minimum_leaves(t) <= leaf_cap, floor_bytes(t) < floor_bytes(best)) for t in range(1, INDEX_BITS + 1)]))
    w = z3.Int('row_width')
    require_unsat(z3.And(w > width_limit, (best - 1) * w <= available_bits))
    assert opening_bytes(best) + ceil_bytes((best - 1) * width_limit) <= TARGET
    assert opening_bytes(best) + ceil_bytes((best - 1) * (width_limit + 1)) > TARGET
    return {'disclosed_leaf_cap': leaf_cap, 'best_tree_count': best, 'opening_including_commitment_bytes': opening_bytes(best), 'minimum_combined_bytes': floor_bytes(best), 'max_dense_row_bits_at_target': width_limit}


def wire_trial(trees):
    rows = fixture(trees)
    out = {}
    for layout in ('star', 'chain'):
        prove_basis(trees, layout)
        blob = encode(rows, layout)
        assert decode(blob, trees, layout, rows[0]) == rows
        assert len(blob) + opening_bytes(trees) == floor_bytes(trees)
        for bad in (blob[:-1], blob + bytes(1), blob[:-1] + bytes([blob[-1] | 128])):
            try:
                decode(bad, trees, layout, rows[0])
            except ValueError:
                continue
            raise AssertionError('accepted incorrect length or padding')
        out[layout] = {'correction_bytes': len(blob), 'sha256': hashlib.sha256(blob).hexdigest(), 'inverse_disagreement': 'unsat', 'arbitrary_difference_preimage_disagreement': 'unsat'}
    return out


def replay(name):
    path = ROOT / 'implementation' / 'formal' / name
    run = subprocess.run([sys.executable, str(path)], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
    if run.returncode:
        raise RuntimeError(name + '\n' + run.stdout.decode(errors='replace')[-3000:])
    return {'file': name, 'source_sha256': hashlib.sha256(path.read_bytes()).hexdigest(), 'exit': run.returncode}


def update_archive(panels):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    old = draft.read_bytes()
    lines = [TAG, '', 'Turn 1757 measured the work of opening two seed forests. A separate wire calculation asks how much data the verifier needs if it also reconstructs every tree mask from one known mask and explicit XOR differences. The experiment uses the 195,590-bit R9.8 witness and assigns exactly 128 index bits across full binary trees. The opening includes one 16-byte sibling seed per index bit, one 32-byte hidden digest per tree and the 32-byte commitment.', '']
    for p in panels:
        lines.append('With a cap of {disclosed_leaf_cap:,} disclosed leaves, {best_tree_count} trees give the smallest combined encoding at {minimum_combined_bytes:,} bytes. The opening accounts for {opening_including_commitment_bytes:,} bytes. A 30,000-byte budget would allow at most {max_dense_row_bits_at_target:,} bits per dense correction row in this layout.'.format(**p))
        lines.append('')
    lines.append('Both serializers packed adjacent rows across byte boundaries and recovered every fixture bit. For a fixed anchor, Z3 verified that every assignment of differences has a preimage under both the star and chain encodings. The counting bound applies to exact recovery of arbitrary masks when the encoded differences are the only information about the other masks. A construction that derives correlated masks from additional verifier information needs its own wire accounting and soundness argument. The leaf caps are comparison points from Turn 1757. F36 remains open for complete payment-proof bytes and native verifier time.')
    section = ('\n'.join(lines) + '\n').encode()
    normalized = old.replace(b'\r\n', b'\n')
    if TAG.encode() in normalized:
        if section not in normalized or normalized.count(TAG.encode()) != 1:
            raise RuntimeError('existing archive section differs from verified result')
        return 'already recorded'
    newline = b'\r\n' if b'\r\n' in old else b'\n'
    candidate = old + newline * 2 + section.replace(b'\n', newline)
    with tempfile.NamedTemporaryFile(dir=draft.parent, prefix='dense-wire-', suffix='.typ', delete=False) as tmp:
        stage = Path(tmp.name)
    try:
        stage.write_bytes(candidate)
        shutil.copymode(draft, stage)
        with tempfile.TemporaryDirectory() as td:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage), str(Path(td) / 'private.pdf')], cwd=ROOT, check=True, timeout=120)
        if draft.read_bytes() != old:
            raise RuntimeError('archival draft changed during private compile')
        os.replace(stage, draft)
    finally:
        if stage.exists():
            stage.unlink()
    return 'recorded after private compile'


def main():
    args = argparse.ArgumentParser()
    args.add_argument('--archive', action='store_true')
    archive = args.parse_args().archive
    for trees in range(1, INDEX_BITS + 1):
        certify_minimum(trees)
    panels = [frontier(5873), frontier(4080)]
    assert [p['best_tree_count'] for p in panels] == [15, 16]
    assert [minimum_leaves(t) for t in (15, 16)] == [5873, 4080]
    assert [opening_bytes(t) for t in (15, 16)] == [2528 + 32, 2560 + 32]
    samples = {str(t): wire_trial(t) for t in (15, 16)}
    replays = [replay('release_mldsa44_hint_reference_crossover_z3.py'), replay('release_sr1h_scalar_range_prefix_deficits_z3.py')]
    pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
    digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
    if digest != PUBLIC_HASH:
        raise RuntimeError('public v0.9 differs from Turn 1755 digest')
    record = update_archive(panels) if archive else 'read-only run'
    print(json.dumps({'status': 'PASS', 'archive': record, 'v09_sha256': digest, 'z3': z3.get_version_string(), 'width_bits': WIDTH, 'target_bytes': TARGET, 'forests_checked': INDEX_BITS, 'panels': panels, 'serialized_correction_fixtures': samples, 'repository_replays': replays, 'serialized_payment_proof_bytes': None, 'full_payment_verifier_ms': None, 'scope': 'Only the Turn 1757 opening and explicit differences are charged. The verifier receives the anchor for free. No masked witness, payment transcript or other proof fields are charged. The arbitrary-mask counting argument does not bound encodings that exploit a specific PRG correlation or additional verifier information.'}, sort_keys=True))


if __name__ == '__main__':
    main()
