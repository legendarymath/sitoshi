"""Check the byte budget of the recorded SR-1 transcripts from Turns 1655 and 1660.

The gate counts, proof lengths and repetition count are RunPod observations.
The solver checks consequences of those observations for the stated encodings.
It does not estimate the size or soundness of a different proof system.
"""

import json

import z3


REPETITIONS = 219
SLICED_AND_GATES = 110_420
REMOVED_AND_GATES = 1_004
SLICED_PROOF_BYTES = 3_072_170
RECORDED_SAVING = 27_375
CHILD_MINUS_PAIRED_CONTROL = 6_222_275
TARGET_BYTES = 30_000
BLOCK_WEIGHT_LIMIT = 4_000_000


def opened_bytes_per_round(gates):
    return (gates + 7) // 8


def check_case(name, expected, *constraints):
    solver = z3.Solver()
    solver.add(*constraints)
    result = solver.check()
    if result != expected:
        detail = str(solver.model()) if result == z3.sat else str(result)
        raise RuntimeError(f'{name}: expected {expected}, got {detail}')
    return str(result)


def main():
    sliced_round = opened_bytes_per_round(SLICED_AND_GATES)
    full_round = opened_bytes_per_round(SLICED_AND_GATES + REMOVED_AND_GATES)
    if sliced_round != 13_803 or REPETITIONS * (full_round - sliced_round) != RECORDED_SAVING:
        raise ValueError('Gate counts do not reproduce the paired Turn 1655 wire saving')

    opened = REPETITIONS * sliced_round
    remaining = SLICED_PROOF_BYTES - opened
    full_remaining = SLICED_PROOF_BYTES + RECORDED_SAVING - REPETITIONS * full_round
    if remaining != 49_313 or full_remaining != remaining:
        raise ValueError('Full and sliced transcripts disagree on residual byte count')

    gates, round_bytes, other_bytes = z3.Ints('gates round_bytes other_bytes')
    # A round opens one bit per AND gate, rounded up separately on the wire.
    encoded = (gates >= 0, round_bytes >= 0, 8 * round_bytes >= gates,
               8 * round_bytes < gates + 8, other_bytes >= 0)
    within_target = REPETITIONS * round_bytes + other_bytes < TARGET_BYTES
    max_gates = 8 * ((TARGET_BYTES - 1) // REPETITIONS)

    # Use Turn 1660's within-run difference only. Its control length is not needed.
    control, stripped, witness = z3.Ints('paired_control stripped_proof_bytes witness_proof_bytes')
    child_wire = (control >= 0, stripped >= 0, witness >= 0,
                  stripped + witness == control + CHILD_MINUS_PAIRED_CONTROL)
    checks = {
        'recorded_residual_alone_fits_target': check_case(
            'retain the observed residual and remove all opened gates', z3.unsat,
            *encoded, gates == 0, other_bytes == remaining, within_target),
        'opening_budget_boundary_attained': check_case(
            'optimistic boundary with free metadata', z3.sat, *encoded,
            gates == max_gates, other_bytes == 0, within_target),
        'larger_gate_count_fits': check_case(
            'larger gate count even with free metadata', z3.unsat, *encoded,
            gates > max_gates, within_target),
        'entire_observed_child_proof_fits_one_block': check_case(
            'all serialized child-proof bytes in one BIP-141 block', z3.unsat,
            *child_wire, 4 * stripped + witness <= BLOCK_WEIGHT_LIMIT),
    }
    print(json.dumps({
        'status': 'PASS', 'z3_version': z3.get_version_string(), 'checks': checks,
        'turn_1655': {'proof_bytes': SLICED_PROOF_BYTES, 'opened_bytes': opened,
                      'remaining_bytes': remaining, 'paired_saving_reproduced': RECORDED_SAVING,
                      'max_and_gates_per_round_with_free_metadata': max_gates},
        'turn_1660': {'child_minus_own_control_bytes': CHILD_MINUS_PAIRED_CONTROL,
                      'minimum_excess_WU_using_delta_alone': CHILD_MINUS_PAIRED_CONTROL - BLOCK_WEIGHT_LIMIT},
        'scope': 'The residual is specific to the recorded transcript. The gate ceiling assumes 219 repetitions and this bit packing. The block bound assumes every serialized proof byte appears on chain. No cryptographic timing was rerun.'
    }, sort_keys=True))


if __name__ == '__main__':
    main()
