"""Bound the R0102-C opening payload by occupancy. Use --record to update the draft."""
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
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
MIGRATION_SHA = '5e52846b6dcae9cdd4c455185051b600c8bf197b82948f9f26730b4ecaa2e59d'
N = 512
LEAF_BYTES = 33
TREE_BYTES = 34


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def replay(path):
    run = subprocess.run([sys.executable, str(ROOT / path)], cwd=ROOT, capture_output=True, timeout=180)
    if run.returncode:
        raise RuntimeError(path + '\n' + (run.stdout + run.stderr).decode(errors='replace')[-2500:])
    return run.stdout


def replay_receipts():
    migration = replay('implementation/formal/migration_destination_binding_z3.py')
    require(sha(migration) == MIGRATION_SHA, 'External migration proof output changed')
    output = replay('specs/drafts/sit_bip_0102_canonical_layout.py').decode()
    require('PASS R0102-C' in output, 'Canonical layout self-test did not report PASS')
    decoder = json.JSONDecoder()
    receipt = None
    for i, char in enumerate(output):
        if char != '{':
            continue
        try:
            obj, _ = decoder.raw_decode(output[i:])
        except ValueError:
            continue
        if isinstance(obj, dict) and 'shifted_256_offset1' in obj:
            receipt = obj
            break
    require(receipt is not None, 'Turn 79 JSON missing')
    shifted = receipt['shifted_256_offset1']
    aligned = next((v for v in receipt.values() if isinstance(v, dict) and 'consensus_accepts_split' in v), {})
    require(aligned.get('honest_B') == TREE_BYTES and aligned.get('consensus_accepts_honest') is True and aligned.get('consensus_accepts_split') is False, 'Aligned replay mismatch')
    require(shifted['canonical_B'] == 304 and shifted['canonical_openings'] == 9, 'Shifted replay mismatch')
    return {'external_stdout_sha256': sha(migration), 'aligned_opening_B': aligned['honest_B'], 'shifted_opening_B': shifted['canonical_B']}


def exact_extrema(size):
    # Split a partially occupied subtree at its midpoint. Both children can
    # realize their own extrema independently. A full subtree opens once.
    low = [0, LEAF_BYTES]
    high = low.copy()
    half = 1
    while half < size:
        next_low, next_high = [0], [0]
        for k in range(1, 2 * half):
            splits = range(max(0, k - half), min(k, half) + 1)
            next_low.append(min(low[a] + low[k - a] for a in splits))
            next_high.append(max(high[a] + high[k - a] for a in splits))
        low, high = next_low + [TREE_BYTES], next_high + [TREE_BYTES]
        half *= 2
    return low, high


def opening_bytes(occupied):
    # Direct canonical encoder, independent of the cardinality recurrence.
    prefix = [0]
    for used in occupied:
        prefix.append(prefix[-1] + int(used))

    def visit(start, width):
        used = prefix[start + width] - prefix[start]
        if used == 0:
            return 0
        if used == width:
            return LEAF_BYTES if width == 1 else TREE_BYTES
        half = width // 2
        return visit(start, half) + visit(start + half, half)

    return visit(0, len(occupied))


def certify(low, high):
    # At width w, disjoint intervals give at most floor(k/w) full nodes.
    # Each hole can spoil only one interval, giving at least N/w - holes.
    # Collapsing a full pair saves 32 bytes, and each higher merge saves 34.
    levels = range(1, N.bit_length())
    k = z3.Int('occupied_count')
    solver = z3.Solver()
    solver.add(k >= 0, k <= N)
    payload = LEAF_BYTES * k
    lower = payload
    upper = payload
    for j in levels:
        width = 1 << j
        full = z3.Int('full_level_' + str(j))
        minimum = N // width - (N - k)
        solver.add(full >= 0, full >= minimum, width * full <= k)
        saved = 2 * LEAF_BYTES - TREE_BYTES if j == 1 else TREE_BYTES
        payload = payload - saved * full
        lower = lower - saved * (k / width)
        upper = upper - saved * z3.If(minimum > 0, minimum, 0)
    solver.add(z3.Or(payload < lower, payload > upper))
    require(solver.check() == z3.unsat, 'Opening payload bounds unproved')

    bits = N.bit_length() - 1
    reversed_indices = [int(format(i, '0' + str(bits) + 'b')[::-1], 2) for i in range(N)]
    for count in range(N + 1):
        packed = [i < count for i in range(N)]
        # The first h bit-reversed indices spread holes across dyadic intervals.
        holes = set(reversed_indices[:N - count])
        scattered = [i not in holes for i in range(N)]
        expected = [int(z3.simplify(z3.substitute(expr, (k, z3.IntVal(count)))).as_long()) for expr in (lower, upper)]
        require(expected == [low[count], high[count]], 'DP and formula disagree at ' + str(count))
        require([opening_bytes(packed), opening_bytes(scattered)] == expected, 'Endpoint wallet mismatch at ' + str(count))
    return 'unsat'


def record(section):
    original = DRAFT.read_bytes()
    marker = b'// release-fragmented-opening-bounds-z3'
    addition = marker + b'\n' + section.encode() + b'\n'
    if marker in original:
        require(addition in original.replace(b'\r\n', b'\n'), 'Existing archival section differs from receipt')
        return 'already recorded'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as temp:
        tmp = Path(temp)
        # The source needs its original directory for relative Typst imports.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
            candidate = Path(f.name)
        try:
            candidate.write_bytes(original.rstrip(b'\r\n') + b'\n\n' + addition)
            pdf = tmp / 'draft.pdf'
            if shutil.which('typst'):
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], check=True, timeout=90)
            else:
                import typst
                typst.compile(str(candidate), output=str(pdf), root=str(ROOT))
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Draft did not render')
            require(DRAFT.read_bytes() == original, 'Draft changed while rendering')
            shutil.copymode(DRAFT, candidate)
            os.replace(candidate, DRAFT)
        finally:
            if candidate.exists():
                candidate.unlink()
    return 'rendered and recorded'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    require(sha(PUBLIC.read_bytes()) == PUBLIC_SHA, 'Published v0.1 checksum mismatch')
    receipts = replay_receipts()
    low, high = exact_extrema(N)
    proof = certify(low, high)
    shifted = opening_bytes([1 <= i <= 256 for i in range(N)])
    require((low[256], shifted) == (receipts['aligned_opening_B'], receipts['shifted_opening_B']), 'Independent encoder disagrees with Turn 79')
    section = ('== Canonical opening sizes for wallets with gaps\n'
               f'In a single indexed {N}-leaf tree, a wallet spending 256 distinct leaves needs between {low[256]:,} and {high[256]:,} opening bytes under R0102-C. '
               'The aligned half-tree attains the minimum. Spending every other leaf attains the maximum because every spent leaf then has an unspent sibling. '
               f'Moving the aligned run by one position uses {shifted} bytes. '
               'These figures count the modeled 33-byte singleton and 34-byte subtree records. Transaction framing, signatures, and fees are accounted for separately. '
               f'The release check compared exact extrema with constructed wallets for all {N + 1} occupancies and reproduced the Turn 79 validator fixtures.')
    result = {'tree_leaves': N, 'occupancies_checked': N + 1, 'bound_violation': proof, 'z3_version': z3.get_version_string(), 'opening_B_for_256': {'minimum': low[256], 'shifted_by_one': shifted, 'maximum': high[256]}, 'replays': receipts, 'public_v01_sha256': PUBLIC_SHA}
    if args.record:
        result['archival_edit'] = record(section)
        result['archival_typst_sha256'] = sha(DRAFT.read_bytes())
    print(json.dumps(result, indent=2))
    print('PASS fragmented canonical opening bounds, endpoint wallets and receipt replays')


if __name__ == '__main__':
    main()
