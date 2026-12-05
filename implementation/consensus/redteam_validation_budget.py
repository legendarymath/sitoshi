#!/usr/bin/env python3
'''Red-team check: BIP-342 tapscript limits versus post-quantum signature checks.

1. Element size: BIP-342 keeps MAX_SCRIPT_ELEMENT_SIZE = 520 for initial witness
   stack items and script pushes. Any PQ key or signature above 520 B needs an
   explicit consensus exemption.
2. Validation-weight amplification: BIP-342 charges 50 budget units per executed
   signature check against a per-input budget of 50 + serialized witness size.
   If a hypothetical OP_PQCHECKSIG inherits that price, a leaf such as
   <pk> OP_2DUP OP_PQCHECKSIGVERIFY ... OP_PQCHECKSIG re-verifies one valid
   (pk, sig) pair many times.
3. Candidate repricing: charge len(pk) + len(sig) per PQ check. Confirm the
   repeat count collapses to 1 while honest single-key and Schnorr+PQ hybrid
   leaves still fit the budget.

Verify timings are re-measured live with liboqs. Block figures are
single-thread and ignore transaction and output overhead, which slightly
overstates the input count.
'''
import json
import os
import statistics
import time

import oqs

MAX_SCRIPT_ELEMENT_SIZE = 520
VALIDATION_WEIGHT_OFFSET = 50
SCHNORR_SIGOP_COST = 50
MAX_BLOCK_WEIGHT = 4000000
INPUT_NONWITNESS_WEIGHT = 4 * (36 + 1 + 4)  # outpoint, empty scriptSig length, nSequence
CONTROL_BLOCK = 33  # single-leaf taproot tree
SCHNORR_PK = 32
SCHNORR_SIG = 64
OUT = 'benchmarks/redteam_validation_budget.json'

CANDIDATES = [
    ('ML-DSA-44', ['ML-DSA-44'], 2000),
    ('Falcon-512', ['Falcon-512'], 2000),
    ('SLH-DSA-SHA2-128s', ['SLH_DSA_PURE_SHA2_128S', 'SPHINCS+-SHA2-128s-simple'], 200),
]


def compact_size(n):
    if n < 253:
        return 1
    if n <= 0xFFFF:
        return 3
    return 5


def push_len(n):
    # Opcode overhead for pushing an n-byte element in script.
    if n <= 75:
        return 1
    if n <= 0xFF:
        return 2
    if n <= 0xFFFF:
        return 3
    return 5


def witness_size(item_lens):
    return compact_size(len(item_lens)) + sum(compact_size(n) + n for n in item_lens)


def measure(names, reps):
    enabled = set(oqs.get_enabled_sig_mechanisms())
    chosen = next((n for n in names if n in enabled), None)
    if chosen is None:
        raise SystemExit('none of %r enabled in liboqs' % (names,))
    msg = b'sitoshi-redteam-validation-budget'
    with oqs.Signature(chosen) as s:
        pk = s.generate_keypair()
        sig = s.sign(msg)
        assert s.verify(msg, sig, pk)
        for _ in range(5):
            s.verify(msg, sig, pk)
        samples = []
        for _ in range(reps):
            t0 = time.perf_counter_ns()
            ok = s.verify(msg, sig, pk)
            samples.append(time.perf_counter_ns() - t0)
            assert ok
    return chosen, len(pk), len(sig), statistics.median(samples) / 1e6


def repeat_leaf_witness(pk, sig, n):
    # Script: <pk> (OP_2DUP OP_PQCHECKSIGVERIFY) * (n-1) OP_PQCHECKSIG
    script = push_len(pk) + pk + 2 * (n - 1) + 1
    return witness_size([sig, script, CONTROL_BLOCK])


def affordable(pk, sig, n, op_cost):
    return n * op_cost <= repeat_leaf_witness(pk, sig, n) + VALIDATION_WEIGHT_OFFSET


def max_repeats(pk, sig, op_cost):
    assert affordable(pk, sig, 1, op_cost), 'honest single check must fit'
    n = 1
    while n < 100000 and affordable(pk, sig, n + 1, op_cost):
        n += 1
    return n


def hybrid_witness(pk, sig):
    # Script: <xonly> OP_CHECKSIGVERIFY <pq_pk> OP_PQCHECKSIG
    script = push_len(SCHNORR_PK) + SCHNORR_PK + 1 + push_len(pk) + pk + 1
    return witness_size([sig, SCHNORR_SIG, script, CONTROL_BLOCK])


def block_cost(witness, ops, verify_ms):
    inputs = MAX_BLOCK_WEIGHT // (INPUT_NONWITNESS_WEIGHT + witness)
    return inputs, inputs * ops * verify_ms


def main():
    rows = []
    for label, names, reps in CANDIDATES:
        mech, pk, sig, verify_ms = measure(names, reps)
        honest_w = repeat_leaf_witness(pk, sig, 1)
        legacy_n = max_repeats(pk, sig, SCHNORR_SIGOP_COST)
        attack_w = repeat_leaf_witness(pk, sig, legacy_n)
        repriced_cost = pk + sig
        repriced_n = max_repeats(pk, sig, repriced_cost)
        honest_inputs, honest_ms = block_cost(honest_w, 1, verify_ms)
        attack_inputs, attack_ms = block_cost(attack_w, legacy_n, verify_ms)
        hyb_w = hybrid_witness(pk, sig)
        row = {
            'scheme': label,
            'liboqs_mechanism': mech,
            'public_key_B': pk,
            'signature_B': sig,
            'verify_ms_median': round(verify_ms, 4),
            'verify_reps': reps,
            'element_limit_violated': pk > MAX_SCRIPT_ELEMENT_SIZE or sig > MAX_SCRIPT_ELEMENT_SIZE,
            'items_over_520B': [k for k, v in (('public_key', pk), ('signature', sig)) if v > MAX_SCRIPT_ELEMENT_SIZE],
            'honest_leaf_witness_B': honest_w,
            'bip342_price_max_verifies_per_input': legacy_n,
            'bip342_price_attack_leaf_witness_B': attack_w,
            'honest_block_inputs': honest_inputs,
            'honest_block_verify_ms_single_thread': round(honest_ms, 1),
            'attack_block_inputs': attack_inputs,
            'attack_block_verify_ms_single_thread': round(attack_ms, 1),
            'amplification_x': round(attack_ms / honest_ms, 1),
            'repriced_cost_units': repriced_cost,
            'repriced_max_verifies_per_input': repriced_n,
            'repriced_honest_leaf_fits': repriced_cost <= honest_w + VALIDATION_WEIGHT_OFFSET,
            'repriced_hybrid_leaf_witness_B': hyb_w,
            'repriced_hybrid_leaf_fits': SCHNORR_SIGOP_COST + repriced_cost <= hyb_w + VALIDATION_WEIGHT_OFFSET,
        }
        assert row['element_limit_violated'], label
        assert legacy_n > 1, label
        assert repriced_n == 1, label
        assert row['repriced_honest_leaf_fits'], label
        assert row['repriced_hybrid_leaf_fits'], label
        rows.append(row)

    report = {
        'check': 'tapscript element limit and validation-budget amplification for PQ CHECKSIG',
        'constants': {
            'MAX_SCRIPT_ELEMENT_SIZE': MAX_SCRIPT_ELEMENT_SIZE,
            'VALIDATION_WEIGHT_OFFSET': VALIDATION_WEIGHT_OFFSET,
            'VALIDATION_WEIGHT_PER_SIGOP_PASSED': SCHNORR_SIGOP_COST,
            'MAX_BLOCK_WEIGHT': MAX_BLOCK_WEIGHT,
        },
        'assumptions': [
            'Hypothetical OP_PQCHECKSIG(VERIFY) inherits the BIP-342 price of 50 units per check.',
            'The 520 B element limit is assumed lifted for PQ items; otherwise every row fails before the budget check.',
            'Block figures are single-thread, ignore transaction and output overhead, and assume a miner-built block whose checks are absent from the signature cache.',
            'Candidate fix: each PQ check consumes len(pk) + len(sig) budget units.',
        ],
        'results': rows,
    }
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, 'w') as f:
        json.dump(report, f, indent=2)
    print(json.dumps(report, indent=2))
    for r in rows:
        print('[PASS] %-18s over520=%s  bip342_repeats=%d  attack=%.1f ms vs honest=%.1f ms (%.1fx)  repriced_repeats=%d' % (
            r['scheme'], ','.join(r['items_over_520B']), r['bip342_price_max_verifies_per_input'],
            r['attack_block_verify_ms_single_thread'], r['honest_block_verify_ms_single_thread'],
            r['amplification_x'], r['repriced_max_verifies_per_input']))


if __name__ == '__main__':
    main()
