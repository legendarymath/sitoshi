import json
import struct
import subprocess
import sys
from pathlib import Path

from z3 import If, Int, Solver, sat, unsat


ROOT = Path(__file__).resolve().parents[2]
REFERENCE = ROOT / 'specs/drafts/sit_bip_0501_master_commitment_openings.py'
ARCHIVED_PROOF_BYTES = 4_627_476
REPETITIONS = 219
BLOCK_WU = 4_000_000


def json_records(output):
    try:
        return [json.loads(output)]
    except json.JSONDecodeError:
        records = []
        for line in output.splitlines():
            try:
                records.append(json.loads(line))
            except json.JSONDecodeError:
                continue
        return records


def matching_fields(value, path=()):
    if isinstance(value, dict):
        for key, item in value.items():
            yield from matching_fields(item, path + (key,))
    elif isinstance(value, list):
        for index, item in enumerate(value):
            yield from matching_fields(item, path + (str(index),))
    elif type(value) is int and value == ARCHIVED_PROOF_BYTES:
        yield '.'.join(path), value


def replay_reference():
    command = [sys.executable, str(REFERENCE), 'selftest']
    run = subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE, check=True)
    matches = []
    for record in json_records(run.stdout):
        matches.extend(matching_fields(record))
    if not matches:
        raise RuntimeError('Reference selftest exited successfully but its JSON did not reproduce the archived proof length. Output tail: ' + run.stdout[-2000:])
    return matches[0][1], [path for path, _ in matches]


def compact_size(size):
    if not 0 <= size < 2**64:
        raise ValueError('CompactSize out of range')
    if size < 253:
        return bytes([size])
    if size <= 0xffff:
        return b'\xfd' + struct.pack('<H', size)
    if size <= 0xffffffff:
        return b'\xfe' + struct.pack('<I', size)
    return b'\xff' + struct.pack('<Q', size)


def item_weight(payload_bytes):
    return payload_bytes + len(compact_size(payload_bytes))


def packed_stream_gate(proof_bytes, per_opening):
    # Conditional model: each repetition has one independently byte-rounded
    # stream. Removing a gate removes one bit from each stream. Other fields
    # keep their lengths. The reference circuit's gate count is not an input.
    original_bits = Int('original_bits_per_stream')
    before_bytes = (original_bits + 7) / 8

    def query(removed_bits, want_fit):
        after_bytes = (original_bits - removed_bits + 7) / 8
        payload = proof_bytes - REPETITIONS * (before_bytes - after_bytes)
        prefix = If(payload < 253, 1, If(payload <= 65535, 3, If(payload <= 4294967295, 5, 9)))
        item = payload + prefix
        solver = Solver()
        solver.add(original_bits >= removed_bits, REPETITIONS * before_bytes <= proof_bytes)
        solver.add(item <= BLOCK_WU if want_fit else item > BLOCK_WU)
        return solver.check()

    favorable = 8 * (per_opening - 1) + 1
    all_alignments = 8 * per_opening
    checks = [
        (query(favorable - 1, True), unsat),
        (query(favorable, True), sat),
        (query(all_alignments - 1, False), sat),
        (query(all_alignments, False), unsat),
    ]
    if any(actual != expected for actual, expected in checks):
        raise AssertionError(f'Packed-stream threshold mismatch: {checks}')
    return {'minimum_bits_removed_per_stream_for_some_alignment': favorable,
            'minimum_bits_removed_per_stream_for_every_alignment': all_alignments,
            'scope': 'One equal-length, byte-rounded bitstream per repetition, one bit saved per removed gate. These are design targets for the item alone.'}


def main():
    proof_bytes, fields = replay_reference()
    assert [len(compact_size(n)) for n in (252, 253, 65535, 65536, 2**32 - 1, 2**32)] == [1, 3, 3, 5, 5, 9]
    # Find the exact boundary including the prefix of the reduced item.
    max_payload = BLOCK_WU - len(compact_size(BLOCK_WU))
    assert item_weight(max_payload) == BLOCK_WU < item_weight(max_payload + 1)
    required = proof_bytes - max_payload
    per_opening = (required + REPETITIONS - 1) // REPETITIONS
    smaller_cut_item = item_weight(proof_bytes - REPETITIONS * (per_opening - 1))
    threshold_item = item_weight(proof_bytes - REPETITIONS * per_opening)
    assert smaller_cut_item > BLOCK_WU >= threshold_item
    assert (required, per_opening, smaller_cut_item - BLOCK_WU, BLOCK_WU - threshold_item) == (627481, 2866, 46, 173)
    print(json.dumps({'status': 'verified', 'reference_selftest_size_fields': fields,
                      'compact_proof_bytes': proof_bytes, 'one_item_wu': item_weight(proof_bytes),
                      'minimum_payload_cut_bytes': required, 'profile_repetitions': REPETITIONS,
                      'uniform_cut_bytes_per_opening': per_opening,
                      'one_byte_smaller_cut_excess_wu': smaller_cut_item - BLOCK_WU,
                      'remaining_block_wu_at_uniform_cut': BLOCK_WU - threshold_item,
                      'conditional_packed_stream_result': packed_stream_gate(proof_bytes, per_opening),
                      'scope': 'Direct carriage of the T2709 master-commitment proof in one witness item. The item budget excludes all other transaction and block bytes. Full seed-to-UTXO proof size remains open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
