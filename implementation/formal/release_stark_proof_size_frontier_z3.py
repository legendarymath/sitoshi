"""Verify the proof-byte budget for the exact Turn 379 carrier shapes."""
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
STANDARD_WU = 400_000
BLOCK_WU = 4_000_000
# inputs: (stripped bytes, serialized proof bytes, STARK WU, tree item bytes, tree WU)
OBSERVED = {
    1: (137, 527844, 528400, (1312, 2420, 32), 4322),
    2: (178, 578212, 578933, (1312, 2420, 33), 4488),
}


def compact(value):
    for limit, prefix, width in ((253, b'', 1), (65536, b'\xfd', 2), (2**32, b'\xfe', 4), (2**64, b'\xff', 8)):
        if 0 <= value < limit:
            return prefix + value.to_bytes(width, 'little')
    raise ValueError('CompactSize value out of range')


def wire(inputs, first_stack):
    # Shape-only serialization. Scripts, prevouts and witness contents are fixture bytes.
    version = (2).to_bytes(4, 'little')
    locktime = bytes(4)
    txins = b''.join(bytes([i + 1]) * 32 + bytes(4) + compact(0) + b'\xff' * 4 for i in range(inputs))
    output_script = b'\x51\x20' + bytes(32)
    txout = (1000).to_bytes(8, 'little') + compact(len(output_script)) + output_script
    body = compact(inputs) + txins + compact(2) + txout * 2
    witness = compact(len(first_stack)) + b''.join(compact(n) + bytes(n) for n in first_stack)
    witness += compact(0) * (inputs - 1)
    stripped = version + body + locktime
    full = version + b'\x00\x01' + body + witness + locktime
    return len(stripped), 3 * len(stripped) + len(full)


def proof_ceiling(inputs, stripped, limit):
    # Includes marker and flag, one stack count per input and the proof length prefix.
    fixed = 4 * stripped + 2 + inputs
    low, high = 0, limit
    while low < high:
        mid = (low + high + 1) // 2
        if fixed + len(compact(mid)) + mid <= limit:
            low = mid
        else:
            high = mid - 1
    candidate = low
    for size, fits in ((candidate, True), (candidate + 1, False)):
        actual_stripped, weight = wire(inputs, [size])
        if actual_stripped != stripped or (weight <= limit) != fits:
            raise ValueError(f'wire boundary disagrees at {size} bytes')

    size = z3.Int('proof_bytes')
    prefix = z3.If(size <= 252, 1, z3.If(size <= 65535, 3, z3.If(size <= 4294967295, 5, 9)))
    solver = z3.Solver()
    solver.add(size >= 1, size < 2**64, fixed + prefix + size <= limit)
    if solver.check(size == candidate) != z3.sat or solver.check(size > candidate) != z3.unsat:
        raise ValueError(f'Z3 did not certify the {candidate}-byte boundary')
    return candidate


def verified_rows():
    rows = {}
    for inputs, (stripped, proof, stark_wu, tree_stack, tree_wu) in OBSERVED.items():
        if wire(inputs, [proof]) != (stripped, stark_wu) or wire(inputs, tree_stack) != (stripped, tree_wu):
            raise ValueError(f'Turn 379 wire mismatch for {inputs} input(s)')
        for length in (252, 253, 65535, 65536):
            expected = 4 * stripped + 2 + inputs + len(compact(length)) + length
            if wire(inputs, [length])[1] != expected:
                raise ValueError('CompactSize transition mismatch')
        rows[inputs] = {
            'measured_proof_bytes': proof,
            'replayed_carrier_wu': stark_wu,
            'replayed_tree_wu': tree_wu,
            'tree_weight_ceiling_bytes': proof_ceiling(inputs, stripped, tree_wu),
            'standard_weight_ceiling_bytes': proof_ceiling(inputs, stripped, STANDARD_WU),
        }
    if rows[2]['replayed_carrier_wu'] * 7 <= BLOCK_WU:
        raise ValueError('two-input carrier contradicts the Turn 375 block bound')
    return rows


def reconcile_draft(rows, install):
    begin = '// BEGIN release editor: v0.4 STARK carrier bounds'
    end = '// END release editor: v0.4 STARK carrier bounds'
    lines = [begin, '== Cross-input STARK proof size in the v0.4 review', '',
             'The measured HORS/FRI prototype produced a 578,212-byte proof for two inputs. Turn 375 mined six transactions carrying that witness length by explicit inclusion. In Turn 379, Bitcoin Core 28 rejected the 578,933-WU carrier for transaction size. The 4,488-WU tree control also failed standard admission, under its input-script policy.', '',
             'The table gives the largest single proof item that fits each weight target. It fixes the stripped transaction and the number of witness stacks at their Turn 379 values. The calculation includes the CompactSize prefix at the new proof length.', '',
             '#table(columns: 4, align: (left, right, right, right), table.header([Inputs], [Measured proof (B)], [At tree weight (B)], [At 400,000 WU (B)]),']
    for inputs, row in rows.items():
        lines.append(f"  [{inputs}], [{row['measured_proof_bytes']:,}], [{row['tree_weight_ceiling_bytes']:,}], [{row['standard_weight_ceiling_bytes']:,}],")
    lines.extend([')', '', 'At each ceiling, the serialized fixture fits. One more proof byte exceeds the target. Z3 also excludes every larger CompactSize-encodable length. These bounds concern transaction weight. Proof validity and input-script admission require separate checks.', end, ''])
    section = '\n'.join(lines)
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    if begin in source or end in source:
        if source.count(begin) != 1 or source.count(end) != 1 or source.index(begin) >= source.index(end):
            raise ValueError('ambiguous draft section markers')
        candidate = source[:source.index(begin)] + section.rstrip('\n') + source[source.index(end) + len(end):]
    else:
        candidate = source.rstrip('\r\n') + '\n\n' + section
    fd, name = tempfile.mkstemp(prefix='.stark-frontier-', suffix='.typ', dir=DRAFT.parent)
    os.close(fd)
    stage = Path(name)
    try:
        stage.write_bytes(candidate.encode('utf-8'))
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'private-review.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage), str(pdf)], cwd=ROOT, check=True)
            if not pdf.read_bytes().startswith(b'%PDF-'):
                raise ValueError('private Typst compile produced no PDF')
        digest = hashlib.sha256(stage.read_bytes()).hexdigest()
        if install and candidate != source:
            if DRAFT.read_bytes() != original:
                raise RuntimeError('working draft changed during private build')
            shutil.copymode(DRAFT, stage)
            os.replace(stage, DRAFT)
        return digest
    finally:
        stage.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    rows = verified_rows()
    replay = ROOT / 'implementation/formal/release_block_weight_archive_replay.py'
    subprocess.run([sys.executable, str(replay)], cwd=ROOT, check=True)
    digest = reconcile_draft(rows, args.update_draft)
    print(json.dumps({'schema': 'sitoshi/release/stark-proof-size-frontier/1', 'fixtures': rows,
                      'archive_replay': 'passed', 'private_build_source_sha256': digest,
                      'public_release_requested': False}, sort_keys=True))


if __name__ == '__main__':
    main()
