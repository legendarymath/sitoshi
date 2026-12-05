"""Paired honest-spend validation benchmark for SIT-BIP-0301 and ML-DSA-44."""
import hashlib
import itertools
import json
import os
import platform
import random
import statistics
import sys
import tempfile
import time
from collections import Counter
from contextlib import ExitStack
from pathlib import Path

import oqs


ALG = 'ML-DSA-44'
MODES = ('full', 'full_cached', 'first_use')
OUT = Path(__file__).resolve().parents[2] / 'benchmarks' / 'first_use_validation_cost.json'
TAG = hashlib.sha256(b'Sitoshi/bench/ML-DSA-44/key').digest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def commitment(pk):
    return hashlib.sha256(TAG + TAG + pk).digest()


def compact(n):
    if n < 253:
        return bytes([n])
    require(n <= 65535, 'fixture field too long')
    return b'\xfd' + n.to_bytes(2, 'little')


def vector(items):
    return compact(len(items)) + b''.join(compact(len(item)) + item for item in items)


def decode_args(raw, count, sig_len, pk_len):
    # Fixed-width ML-DSA operands have exactly one canonical CompactSize prefix each.
    require(raw[:1] == bytes([count]), 'operand count')
    offset = 1
    fields = []
    for size in ((sig_len, pk_len) if count == 2 else (sig_len,)):
        prefix = compact(size)
        require(raw.startswith(prefix, offset), 'operand length')
        offset += len(prefix)
        fields.append(raw[offset:offset + size])
        offset += size
    require(offset == len(raw), 'truncated or trailing operand data')
    return fields


def validate(mode, rows, wires, verifier, sig_len, pk_len):
    # The map lives for one transaction. Prevout commitments are trusted inputs to this layer.
    checked_keys = {}
    for (expected, digest), raw in zip(rows, wires, strict=True):
        prior = checked_keys.get(expected) if mode != 'full' else None
        omitted = mode == 'first_use' and prior is not None
        fields = decode_args(raw, 1 if omitted else 2, sig_len, pk_len)
        if omitted:
            pk = prior
        else:
            pk = fields[1]
            if prior is None:
                require(commitment(pk) == expected, 'wrong key commitment')
                if mode != 'full':
                    checked_keys[expected] = pk
            else:
                require(pk == prior, 'different repeated key')
        require(verifier.verify(digest, fields[0], pk), 'signature verification failed')


def must_reject(mode, rows, wires, verifier, sig_len, pk_len, expected_error):
    try:
        validate(mode, rows, wires, verifier, sig_len, pk_len)
    except ValueError as exc:
        require(str(exc) == expected_error, f'unexpected control failure: {exc}')
        return
    raise AssertionError(f'control accepted for {mode}: {expected_error}')


def run_case(name, labels, keys, verifier, sig_len, pk_len):
    commits = [commitment(keys[label][1]) for label in labels]
    context = hashlib.sha256(b'Sitoshi/bench/input-digest' + b''.join(commits)).digest()
    rows, full, first, wire_budget = [], [], [], []
    seen = set()
    for index, (label, expected) in enumerate(zip(labels, commits, strict=True)):
        signer, pk = keys[label]
        digest = hashlib.sha256(context + index.to_bytes(4, 'little')).digest()
        sig = signer.sign(digest)
        require(len(sig) == sig_len and len(pk) == pk_len, 'unexpected ML-DSA width')
        rows.append((expected, digest))
        full.append(vector([sig, pk]))
        repeat = expected in seen
        first.append(vector([sig]) if repeat else full[-1])
        seen.add(expected)
        # Adding script and control block leaves the one-byte item count unchanged.
        # These are remaining serialized bytes required, before adding those fields.
        cost = len(sig) + len(pk)
        wire_budget.append({
            'repeat': repeat,
            'full_extra_witness_bytes_needed': max(0, cost - 50 - len(full[-1])),
            'first_use_extra_witness_bytes_needed': max(0, cost - 50 - len(first[-1])),
        })
    wires = {'full': full, 'full_cached': full, 'first_use': first}
    saved = sum(map(len, full)) - sum(map(len, first))
    repeated = len(labels) - len(set(labels))
    require(saved == repeated * (pk_len + len(compact(pk_len))), 'framing delta')
    for mode in MODES:
        validate(mode, rows, wires[mode], verifier, sig_len, pk_len)
        truncated = [wires[mode][0][:-1], *wires[mode][1:]]
        must_reject(mode, rows, truncated, verifier, sig_len, pk_len, 'truncated or trailing operand data')
    if repeated:
        i = next(i for i, row in enumerate(wire_budget) if row['repeat'])
        redundant = first.copy()
        redundant[i] = full[i]
        must_reject('first_use', rows, redundant, verifier, sig_len, pk_len, 'operand count')
        wrong_key = full.copy()
        other_pk = keys[(labels[i] + 1) % len(keys)][1]
        wrong_key[i] = full[i][:-pk_len] + other_pk
        must_reject('full_cached', rows, wrong_key, verifier, sig_len, pk_len, 'different repeated key')
    if len(rows) > 1:
        changed = rows.copy()
        changed[0] = (rows[0][0], rows[1][1])
        for mode in MODES:
            must_reject(mode, changed, wires[mode], verifier, sig_len, pk_len, 'signature verification failed')

    orders = list(itertools.permutations(MODES)) * 2
    random.Random(301).shuffle(orders)
    batch = max(1, 128 // len(labels))
    trials = []
    for order in orders:
        ns = {}
        for mode in order:
            start = time.perf_counter_ns()
            for _ in range(batch):
                validate(mode, rows, wires[mode], verifier, sig_len, pk_len)
            ns[mode] = time.perf_counter_ns() - start
        trials.append({'order': list(order), 'batch_elapsed_ns': ns})
    def paired_delta(baseline):
        return statistics.median((t['batch_elapsed_ns']['first_use'] - t['batch_elapsed_ns'][baseline]) / batch for t in trials)
    return {
        'case': name, 'input_key_labels': labels, 'checks_per_transaction': len(rows),
        'serialized_operand_bytes': {mode: sum(map(len, wires[mode])) for mode in MODES},
        'operand_bytes_saved': saved, 'input_budget': wire_budget,
        'transactions_per_batch': batch, 'trials': trials,
        'median_ns_per_transaction': {mode: statistics.median(t['batch_elapsed_ns'][mode] / batch for t in trials) for mode in MODES},
        'median_paired_first_use_minus_baseline_ns_per_transaction': {mode: paired_delta(mode) for mode in ('full', 'full_cached')},
    }


def main():
    cases = {'singleton': [0], 'distinct': list(range(32)), 'shared': [0] * 32, 'interleaved': list(range(8)) * 4}
    with ExitStack() as stack:
        verifier = stack.enter_context(oqs.Signature(ALG))
        keys = []
        for _ in range(max(max(labels) for labels in cases.values()) + 1):
            signer = stack.enter_context(oqs.Signature(ALG))
            keys.append((signer, signer.generate_keypair()))
        require(len({pk for _, pk in keys}) == len(keys), 'fixture keys must be distinct')
        pk_len = len(keys[0][1])
        sig_len = len(keys[0][0].sign(bytes(32)))
        results = [run_case(name, labels, keys, verifier, sig_len, pk_len) for name, labels in cases.items()]
    for result in results:
        orders = Counter(tuple(t['order']) for t in result['trials'])
        require(len(orders) == 6 and set(orders.values()) == {2}, 'unbalanced timing orders')
    report = {
        'schema_version': 1, 'algorithm': ALG, 'public_key_bytes': pk_len, 'signature_bytes': sig_len,
        'liboqs': oqs.oqs_version(), 'python': sys.version, 'platform': platform.platform(),
        'cpu_affinity': sorted(os.sched_getaffinity(0)), 'clock': 'perf_counter_ns',
        'timing_scope': 'Warm single-process Python validation with liboqs. One preinitialized verifier. Operand framing, commitment checks, transaction-local lookup and every signature check are timed. Signing, transaction parsing, digest construction and prevout retrieval are outside the timer.',
        'fixture': 'Operand order is signature followed by key when present. Each input has a distinct test digest. The commitment and digest domains are benchmark-specific. Each timed transaction starts with an empty key map.',
        'budget_scope': 'Hypothetical application of the SIT-BIP-0002 key-plus-signature debit to every SIT-BIP-0301 input, including one using a recovered key. Each input receives its own serialized witness length plus 50. The reported minimum additional bytes can be compared with the serialized script and control-block fields of a concrete leaf. No combined consensus rule or Core relay behavior is tested.',
        'results': results,
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    tmp_name = None
    try:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=OUT.parent, delete=False) as tmp:
            tmp_name = tmp.name
            json.dump(report, tmp, indent=2, allow_nan=False)
            tmp.write('\n')
        require(json.loads(Path(tmp_name).read_text(encoding='utf-8')) == report, 'dataset round-trip')
        os.replace(tmp_name, OUT)
    finally:
        if tmp_name:
            Path(tmp_name).unlink(missing_ok=True)
    for result in results:
        print(json.dumps({k: result[k] for k in ('case', 'operand_bytes_saved', 'median_ns_per_transaction', 'median_paired_first_use_minus_baseline_ns_per_transaction')}))
        print('Maximum additional witness bytes required by first-use inputs:', max(r['first_use_extra_witness_bytes_needed'] for r in result['input_budget']))
    print('PASS', OUT)


if __name__ == '__main__':
    main()
