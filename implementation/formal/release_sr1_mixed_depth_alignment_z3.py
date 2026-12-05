"""Replay SR-1 wire measurements and certify the mixed-depth explicit-leaf frontier."""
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
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
FOREST = 'implementation/crypto/sr1_seed_forest_correlation_wire.py'
ADDER = 'implementation/consensus/sr1_hmac_bit_column_adders.py'
SLH = 'implementation/formal/release_slh128s_complete_fors_floor_z3.py'
FE1 = 'implementation/formal/release_fe1_reference_prefix_induction_z3.py'
SELECTORS = 224
LEAF_CAP = 7168
BYTE_CAP = 29999
UNIT = 32
MARKER = '// SR1-MIXED-DEPTH-ALIGNMENT-V1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def objects(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from objects(child)
    elif isinstance(value, list):
        for child in value:
            yield from objects(child)


def replay(root, path):
    env = {**os.environ, 'PYTHONDONTWRITEBYTECODE': '1'}
    result = subprocess.run([sys.executable, str(root / path)], cwd=root, env=env,
                            capture_output=True, text=True)
    require(result.returncode == 0, f'{path} failed: {result.stderr[-2500:]} {result.stdout[-900:]}')
    decoder = json.JSONDecoder()
    start = 0
    reports = []
    while start < len(result.stdout):
        pos = result.stdout.find('{', start)
        if pos < 0:
            break
        try:
            value, size = decoder.raw_decode(result.stdout[pos:])
        except ValueError:
            start = pos + 1
            continue
        if isinstance(value, dict) and value.get('status') == 'PASS':
            reports.append(value)
        start = pos + size
    require(reports, f'{path} emitted no passing JSON report')
    return reports[-1]


def measurements(root):
    sources = {path: digest(root / path) for path in (FOREST, ADDER, SLH, FE1)}
    require(sources[SLH] == 'b09a033bd317a936b0d063ca06431450d258b79ef97a42f41d56702c6385a186', 'SLH replay source drift')
    require(sources[FE1] == 'd04ea8f681fd715aca99c8e1dc15fe19e25fa5be7b926154b6bbdc32dbd8ba98', 'FE-1 replay source drift')
    slh = replay(root, SLH)
    require(slh.get('relaxed_floor_bytes') == {'16': 50768, '64': 191312, '256': 753488, '1024': 3002192}, 'SLH floors differ')
    replay(root, FE1)
    forest = replay(root, FOREST)
    baseline = {}
    for row in objects(forest):
        if 'wire_parts_bytes' not in row or row.get('depth') not in (7, 8):
            continue
        depth = row['depth']
        trees = SELECTORS // depth
        parts = {'forest_digest': UNIT, 'hidden_leaf_digests': UNIT * trees,
                 'sibling_seeds': UNIT * SELECTORS, 'tree_alignment': 14187 * (trees - 1),
                 'witness_correction': 14187}
        require(row['trees'] == trees and row['wire_parts_bytes'] == parts, f'depth {depth} framing drift')
        require(row['expanded_sender_leaves'] == trees * 2**depth, 'sender work mismatch')
        require(row['wire_bytes'] == sum(parts.values()), 'serialized length mismatch')
        baseline[depth] = row['wire_bytes']
    require(set(baseline) == {7, 8} and baseline[8] == 405332, 'forest fixture missing')
    adder = replay(root, ADDER)
    rows = {r['layout']: r for r in objects(adder) if 'layout' in r and 'correction_bits' in r}
    expected = {'serial': 13908, 'word_carry_save': 13913, 'bit_columns': 13854}
    for name, size in expected.items():
        require(rows[name]['oracle_matches'] == 32 and rows[name]['serialized_correction_bytes'] == size, f'{name} replay mismatch')
    bits = rows['bit_columns']['correction_bits']
    require(bits == 110826 and (bits + 7) // 8 == expected['bit_columns'], 'correction width mismatch')
    return bits, baseline, sources


def check(name, constraints, expected):
    solver = z3.Solver()
    solver.set(timeout=30000)
    solver.add(*constraints)
    result = solver.check()
    require(result == expected, f'{name}: {result}, expected {expected}')
    return str(result)


def packed_size(bits, trees):
    return UNIT * (1 + SELECTORS + trees) + (bits * trees + 7) // 8


def frontier(bits):
    # Every tree contributes at least one selector, and a single depth-13 tree
    # exceeds the work cap. Histogram variables cover all orders and mixtures.
    depths = range(1, LEAF_CAP.bit_length())
    require(2**(max(depths) + 1) > LEAF_CAP, 'depth truncation')
    counts = [z3.Int(f'count_{d}') for d in depths]
    trees = z3.Sum(counts)
    leaves = z3.Sum([2**d * n for d, n in zip(depths, counts)])
    selector_sum = z3.Sum([d * n for d, n in zip(depths, counts)])
    common = [n >= 0 for n in counts] + [selector_sum == SELECTORS, leaves <= LEAF_CAP]
    checks = {}
    checks['fewer_than_28_trees'] = check('tree minimum', common + [trees < 28], z3.unsat)
    checks['28_trees_other_than_depth_8'] = check('minimizing shape', common + [trees == 28, counts[7] != 28], z3.unsat)
    checks['measured_depth_8_shape'] = check('attainment', common + [counts[7] == 28, leaves == 7168], z3.sat)
    # Integer certificate independent of the histogram solver. For any positive
    # depth d, 2**d >= 256*(d-7). At 27 trees the bound is attained.
    require(all(2**d >= 256 * (d - 7) for d in range(1, SELECTORS + 1)), 'supporting inequality')
    require(19 * 8 + 8 * 9 == SELECTORS and 19 * 256 + 8 * 512 == 8960, '27-tree boundary')
    n = z3.Int('positive_tree_count')
    # With global bit packing, one row corrects the witness and n-1 align
    # masks to it. Allowing free row padding removal favors the candidate.
    packet = UNIT * (1 + SELECTORS + n) + (bits * n + 7) / 8
    best = packed_size(bits, 28)
    checks['smaller_packet_at_work_cap'] = check('wire lower bound', [n >= 28, packet < best], z3.unsat)
    checks['two_or_more_fit_byte_cap'] = check('two-tree boundary', [n >= 2, packet <= BYTE_CAP], z3.unsat)
    checks['one_tree_fits_bytes_only'] = check('one-tree wire', [n == 1, packet <= BYTE_CAP], z3.sat)
    row_bytes = (bits + 7) // 8
    overhead = UNIT * (1 + SELECTORS + 28)
    alignment_budget = BYTE_CAP - overhead - row_bytes
    require(0 <= alignment_budget < 27 * row_bytes, 'alignment budget')
    return {'minimum_trees': 28, 'minimizer_depth': 8, 'minimum_leaves_at_27_trees': 8960,
            'separately_packed_min_bytes': overhead + 28 * row_bytes,
            'globally_packed_min_bytes': best, 'two_tree_globally_packed_bytes': packed_size(bits, 2),
            'one_tree_bytes': packed_size(bits, 1), 'one_tree_sender_leaves': 2**SELECTORS,
            'alignment_bytes_available_for_27_rows': alignment_budget,
            'max_equal_length_alignment_row_bytes': alignment_budget // 27, 'z3_checks': checks}


def archival_text(bits, baseline, bound):
    return f'''{MARKER}
== BIP-32 recovery under a bounded seed-tree workload

For the full BIP-32 master HMAC, the column-adder replay matched all 32 reference digests. Its correction field used {bits:,} bits in {(bits + 7) // 8:,} bytes. The earlier depth-eight forest serialized {baseline[8]:,} bytes and expanded 7,168 sender leaves.

Suppose the same forest uses 224 branch selections across binary trees of possibly different depths. Opening each selected path costs one 32-byte sibling seed per level. Each tree contributes a 32-byte hidden digest, and the packet carries one 32-byte forest digest. One correction row and one alignment row per additional tree use the width of the new circuit. Under the 7,168-leaf sender budget, Z3 found a unique minimum-count profile of 28 trees, all of depth eight. Even 27 optimally balanced trees need 8,960 leaves.

The resulting wire model needs {bound['separately_packed_min_bytes']:,} bytes with the measured byte-per-row convention. Packing across row boundaries lowers its minimum to {bound['globally_packed_min_bytes']:,} bytes. A single depth-224 tree would fit the byte budget but would expand two to the power of 224 leaves under this sender algorithm. At 28 trees, keeping the branch openings, digests and one correction row leaves {bound['alignment_bytes_available_for_27_rows']:,} bytes in total for 27 alignment rows and every remaining proof field. Equal-length byte rows could use at most {bound['max_equal_length_alignment_row_bytes']} bytes each before other proof costs.

These bounds assume explicit leaf expansion and a full-width alignment for every additional tree. The combined lengths are accounting results for two replayed components. Transparent generation of shorter correlated masks, zero knowledge, spend binding and quantum soundness require separate evidence. SR1-Q1 remains open.
'''


def verify_draft(section, scratch, update):
    source = DRAFT.read_bytes()
    marker = MARKER.encode()
    ending = b'\r\n' if b'\r\n' in source else b'\n'
    block = section.encode().replace(b'\n', ending)
    if marker in source:
        require(source.count(marker) == 1 and block in source, 'existing archival section differs')
        revised = source
    else:
        revised = source.rstrip(b'\r\n') + ending * 2 + block
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as candidate:
        path = Path(candidate.name)
    try:
        path.write_bytes(revised)
        target = scratch / 'draft-check.pdf'
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(target)], check=True)
        require(target.read_bytes().startswith(b'%PDF-'), 'Typst output missing')
        if update and revised != source:
            require(DRAFT.read_bytes() == source, 'archival draft changed during compilation; retry')
            os.chmod(path, DRAFT.stat().st_mode & 0o777)
            os.replace(path, DRAFT)
            return 'updated'
        return 'already recorded' if revised == source else 'preview compiled'
    finally:
        path.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    require(digest(ROOT / PDF) == V07, 'public v0.7 digest mismatch')
    with tempfile.TemporaryDirectory(prefix='sr1-mixed-depth-') as tmp:
        scratch = Path(tmp)
        mirror = scratch / 'repo'
        # Historical harnesses may write their own draft notes or datasets.
        # Keep these replay outputs separate from the council checkout.
        for name in ('implementation', 'specs', 'benchmarks', 'site/data'):
            if (ROOT / name).is_dir():
                shutil.copytree(ROOT / name, mirror / name, ignore=shutil.ignore_patterns('__pycache__', 'target'))
        bits, baseline, sources = measurements(mirror)
        bound = frontier(bits)
        require(digest(ROOT / PDF) == V07, 'public release changed during replay')
        draft = verify_draft(archival_text(bits, baseline, bound), scratch, args.update_draft)
        print(json.dumps({'status': 'PASS', 'draft': draft, 'replayed_source_sha256': sources,
                          'public_v07_sha256': V07, 'z3': z3.get_version_string(),
                          'turn_1154_wire_bytes_by_depth': baseline, 'turn_1160_correction_bits': bits,
                          'selector_bits': SELECTORS, 'sender_leaf_cap': LEAF_CAP, 'frontier': bound,
                          'scope': 'Explicit sender leaves and full-width mask alignment. Combined sizes are modeled. Selector width alone supplies no security estimate.'}, sort_keys=True))


if __name__ == '__main__':
    main()
