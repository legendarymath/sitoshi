"""Audit the supplied T-017 metrics under an explicit full-transaction interpretation.

Assume the reported proof bytes are carried verbatim in SegWit witness items.
The lower bound allows arbitrary item splits, empty scripts, and any positive
number of inputs and outputs. The synthetic transactions are size witnesses.
No transaction is signed or submitted, and no community program is executed.
"""

import json
from functools import lru_cache

from z3 import Ints, Solver, unsat


# (shard, proof_bytes, tx_wu) as supplied in the council digest.
REPORTS = (
    (0, 320000, 640000),
    (1, 32, 256),
    (2, 320000, 100000),
    (3, '2a184db7dacf390781bd291f034fbde8f28ba174b6832264', 32),
    (4, 320000, 2560000),
    (5, 320000, 640000),
    (6, 320000, 320000),
    (7, 32, 256),
    (8, 3200, 3200),
)


def compact_size(value):
    if value < 0:
        raise ValueError('negative CompactSize')
    if value < 253:
        return bytes([value])
    for tag, width in ((253, 2), (254, 4), (255, 8)):
        if value < 1 << (8 * width):
            return bytes([tag]) + value.to_bytes(width, 'little')
    raise ValueError('CompactSize overflow')


def serialize_layout(parts):
    version = (2).to_bytes(4, 'little')
    locktime = bytes(4)
    prevout = bytes.fromhex('11' * 32) + bytes(4)
    txin = prevout + compact_size(0) + bytes.fromhex('ffffffff')
    txout = bytes(8) + compact_size(0)
    body = compact_size(1) + txin + compact_size(1) + txout
    stack = compact_size(len(parts)) + b''.join(
        compact_size(length) + b'\x42' * length for length in parts
    )
    stripped = version + body + locktime
    full = version + b'\x00\x01' + body + stack + locktime
    return 3 * len(stripped) + len(full)


def exclude_lighter_transaction(payload, attained_weight):
    inputs, outputs, short, medium, long_, huge = Ints(
        'inputs outputs short medium long_items huge'
    )
    solver = Solver()
    solver.add(inputs >= 1, outputs >= 1)
    solver.add(short >= 0, medium >= 0, long_ >= 0, huge >= 0)
    # Count only items carrying proof bytes. Even with unrelated bytes in an
    # item, its proof contribution cannot exceed that prefix class's capacity.
    capacity = (252 * short + 65535 * medium + (2**32 - 1) * long_
                + (2**64 - 1) * huge)
    solver.add(capacity >= payload)
    prefix_bytes = short + 3 * medium + 5 * long_ + 9 * huge
    # Version, locktime and the two vector counts occupy at least ten bytes.
    # Each input needs an outpoint, script length and sequence. Each output
    # needs an amount and script length. Every input has a witness stack count.
    stripped_floor = 10 + 41 * inputs + 9 * outputs
    weight_floor = 4 * stripped_floor + 2 + inputs + payload + prefix_bytes
    solver.add(weight_floor < attained_weight)
    result = solver.check()
    if result != unsat:
        raise AssertionError(f'lighter layout not excluded for {payload}: {result}')


@lru_cache(maxsize=None)
def minimum_weight(payload):
    if type(payload) is not int or payload <= 0:
        raise ValueError('expected a positive integer payload byte count')
    # Splitting can save a prefix byte just beyond a CompactSize boundary.
    # These layouts supply upper bounds. Z3 checks optimality independently
    # across any number of pieces, including layouts outside this list.
    layouts = [(payload,)]
    for cut in (252, 65535):
        if cut < payload:
            layouts.append((cut, payload - cut))
    weight, parts = min((serialize_layout(parts), parts) for parts in layouts)
    exclude_lighter_transaction(payload, weight)
    return weight, parts


def main():
    for boundary in (252, 65535):
        if len(compact_size(boundary + 1)) != len(compact_size(boundary)) + 2:
            raise AssertionError('CompactSize boundary encoding')
        for payload in (boundary, boundary + 1):
            weight, _ = minimum_weight(payload)
            saved = serialize_layout((payload,)) - weight
            if saved != int(payload == boundary + 1):
                raise AssertionError(f'split boundary regression at {payload}')

    rows = []
    for shard, proof_bytes, tx_wu in REPORTS:
        row = dict(shard=shard, reported_proof_bytes=proof_bytes, reported_tx_wu=tx_wu)
        if type(proof_bytes) is not int:
            row['result'] = 'missing_integer_proof_length'
        else:
            floor, parts = minimum_weight(proof_bytes)
            row.update(minimum_full_tx_wu=floor, attaining_item_lengths=parts,
                       shortfall_wu=max(0, floor - tx_wu))
            row['result'] = ('below_full_tx_floor' if tx_wu < floor
                             else 'passes_size_lower_bound_only')
        rows.append(row)

    below = [r['shard'] for r in rows if r['result'] == 'below_full_tx_floor']
    malformed = [r['shard'] for r in rows if r['result'] == 'missing_integer_proof_length']
    if below != [1, 2, 6, 7, 8] or malformed != [3]:
        raise AssertionError(f'digest fixture regression: {below}, {malformed}')
    print(json.dumps(dict(status='verified', rows=rows, scope=(
        'Full transaction weight with explicit witness carriage of the reported bytes. '
        'Incremental weight, compressed representations, cryptographic validity and '
        'verification CPU require separate evidence.'
    )), sort_keys=True))


if __name__ == '__main__':
    main()
