"""Measure per-output and per-parent ML-DSA receipts for split-change recovery.

Run from the repository root with the RunPod liboqs Python environment.
The issuer starts with an approved allocation. This benchmark tests transport
and review after issuance. It does not establish how the issuer acquired its
root of trust or how a production sweep signer enforces issuance.
"""

import hashlib
import json
import os
import platform
import statistics
import struct
import tempfile
import time
from dataclasses import dataclass, replace
from pathlib import Path

import oqs


ALGORITHM = 'ML-DSA-44'
DATASET = Path('benchmarks/sweep_checkpoint_fanout.json')
CAP = 10280
PARENT_FEE = 2000
CARRY = CAP - PARENT_FEE
SAMPLES = 21
CHANGE = bytes.fromhex('5120') + hashlib.sha256(b'wallet change').digest()
PAYEE = bytes.fromhex('5120') + hashlib.sha256(b'external payee').digest()
PIN = hashlib.sha256(b'fanout fixture enrollment v1' + CHANGE).digest()
SINGLE = b'Sitoshi/fanout-bench/single/v1\x00'
VECTOR = b'Sitoshi/fanout-bench/vector/v1\x00'


def u32(n):
    return struct.pack('<I', n)


def u64(n):
    return struct.pack('<Q', n)


def require(ok, message):
    if not ok:
        raise ValueError(message)


@dataclass(frozen=True)
class Parent:
    outputs: tuple
    locktime: int = 0

    def stripped(self):
        # This fixture uses one native witness input and short output scripts.
        require(0 < len(self.outputs) < 253, 'fixture output count')
        prevout = hashlib.sha256(b'enrolled fanout fixture deposit').digest() + u32(0)
        parts = [u32(2), b'\x01', prevout, b'\x00', u32(0xfffffffd), bytes([len(self.outputs)])]
        for value, script in self.outputs:
            require(len(script) < 253, 'fixture script length')
            parts.extend((u64(value), bytes([len(script)]), script))
        return b''.join(parts) + u32(self.locktime)

    def change_indices(self):
        return tuple(i for i, (_, script) in enumerate(self.outputs) if script == CHANGE)


def fixture(count):
    # The external payee interrupts the change list, so list position and
    # transaction output index cannot be used interchangeably.
    outputs = [(100000 + 100 * i, CHANGE) for i in range(count)]
    outputs.insert(count // 2, (90000, PAYEE))
    parent = Parent(tuple(outputs))
    # Use distinguishable allowances and keep their exact sum at CARRY.
    units = sum(range(1, count + 1))
    cumulative = 0
    previous = 0
    shares = {}
    for rank, vout in enumerate(parent.change_indices(), start=1):
        cumulative += rank
        boundary = CARRY * cumulative // units
        shares[vout] = boundary - previous
        previous = boundary
    require(sum(shares.values()) == CARRY and min(shares.values()) > 0, 'fixture conservation')
    return parent, shares


def context(parent, pin):
    require(len(pin) == 32, 'enrollment pin length')
    first = hashlib.sha256(parent.stripped()).digest()
    return pin + hashlib.sha256(first).digest()


def issue(signer, parent, shares):
    indices = parent.change_indices()
    require(tuple(shares) == indices and sum(shares.values()) == CARRY, 'issuer allocation')
    ctx = context(parent, PIN)
    records = {}
    for i in indices:
        value = u64(shares[i])
        records[i] = value + signer.sign(SINGLE + ctx + u32(i) + value)
    values = b''.join(u64(shares[i]) for i in indices)
    vector = values + signer.sign(VECTOR + ctx + values)
    return records, vector


def review(verifier, key, parent, pin, selected, payload, mode, signature_bytes):
    indices = parent.change_indices()
    require(bool(selected) and tuple(sorted(set(selected))) == selected, 'selection order or duplicate')
    positions = {vout: pos for pos, vout in enumerate(indices)}
    require(all(i in positions for i in selected), 'ineligible output')
    ctx = context(parent, pin)
    if mode == 'per_parent':
        end = 8 * len(indices)
        require(len(payload) == end + signature_bytes, 'receipt length')
        values = payload[:end]
        require(verifier.verify(VECTOR + ctx + values, payload[end:], key), 'receipt signature')
        amounts = tuple(struct.unpack_from('<Q', values, 8 * positions[i])[0] for i in selected)
        return amounts, 1
    require(mode == 'per_output', 'receipt mode')
    width = 8 + signature_bytes
    require(len(payload) == width * len(selected), 'receipt length')
    amounts = []
    for pos, i in enumerate(selected):
        offset = width * pos
        value = payload[offset:offset + 8]
        sig = payload[offset + 8:offset + width]
        require(verifier.verify(SINGLE + ctx + u32(i) + value, sig, key), 'receipt signature')
        amounts.append(struct.unpack('<Q', value)[0])
    return tuple(amounts), len(selected)


def fee_allowed(amounts, fee):
    return 0 <= fee <= sum(amounts)


def expect_refusal(reason, operation):
    try:
        operation()
    except ValueError as exc:
        require(str(exc) == reason, f'expected {reason}, received {exc}')
        return reason
    raise AssertionError(f'expected refusal: {reason}')


def controls(verifier, key, sig_bytes, parent, shares, records, vector):
    indices = tuple(shares)
    first, last = indices[0], indices[-1]
    payee = next(i for i, (_, script) in enumerate(parent.outputs) if script == PAYEE)
    cases = {}
    for mode, payload in [('per_output', records[first]), ('per_parent', vector)]:
        def check(blob=payload, selected=(first,), tx=parent, pin=PIN):
            return review(verifier, key, tx, pin, selected, blob, mode, sig_bytes)
        changed = bytes([payload[0] ^ 1]) + payload[1:]
        cases[mode] = {
            'altered_allowance': expect_refusal('receipt signature', lambda: check(blob=changed)),
            'replacement_parent': expect_refusal('receipt signature', lambda: check(tx=replace(parent, locktime=1))),
            'other_enrollment': expect_refusal('receipt signature', lambda: check(pin=bytes(32))),
            'external_payee': expect_refusal('ineligible output', lambda: check(selected=(payee,))),
            'duplicate_outpoint': expect_refusal('selection order or duplicate', lambda: check(selected=(first, first))),
            'truncated_receipt': expect_refusal('receipt length', lambda: check(blob=payload[:-1]))
        }
    if first != last:
        cases['per_output']['other_change_receipt'] = expect_refusal('receipt signature', lambda: review(verifier, key, parent, PIN, (last,), records[first], 'per_output', sig_bytes))
        changed = vector[8:16] + vector[:8] + vector[16:]
        require(changed != vector, 'fixture must distinguish adjacent carries')
        cases['per_parent']['swapped_allowances'] = expect_refusal('receipt signature', lambda: review(verifier, key, parent, PIN, (first,), changed, 'per_parent', sig_bytes))
    return cases


def measure(verifier, key, sig_bytes, parent, shares, records, vector, selected):
    expected = tuple(shares[i] for i in selected)
    payloads = {'per_output': b''.join(records[i] for i in selected), 'per_parent': vector}
    timings = {mode: [] for mode in payloads}
    counts = {}
    # Warm both provider paths, then alternate order to limit drift. Each
    # review starts from the parent and receipt bytes with no signature cache.
    for iteration in range(SAMPLES + 1):
        order = list(payloads) if iteration % 2 == 0 else list(reversed(payloads))
        for mode in order:
            start = time.perf_counter_ns()
            amounts, calls = review(verifier, key, parent, PIN, selected, payloads[mode], mode, sig_bytes)
            elapsed = time.perf_counter_ns() - start
            require(amounts == expected, 'restored allowances')
            require(fee_allowed(amounts, sum(expected)), 'exact fee refused')
            require(not fee_allowed(amounts, sum(expected) + 1), 'excess fee accepted')
            counts[mode] = calls
            if iteration:
                timings[mode].append(elapsed)
    raw_size = len(parent.stripped())
    return {
        'change_outputs': len(shares), 'selected_vouts': list(selected), 'allowances_sat': list(expected),
        'accepted_fee_sat': sum(expected), 'refused_fee_sat': sum(expected) + 1,
        'stripped_parent_bytes': raw_size,
        'formats': {mode: {'receipt_bytes': len(blob), 'parent_plus_receipt_bytes': raw_size + len(blob),
                           'verify_calls': counts[mode], 'review_ns_samples': timings[mode],
                           'median_review_ns': int(statistics.median(timings[mode]))}
                    for mode, blob in payloads.items()}
    }


def run():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'single-core affinity')
    rows = []
    negatives = {}
    with oqs.Signature(ALGORITHM) as issuer, oqs.Signature(ALGORITHM) as verifier:
        key = issuer.generate_keypair()
        sig_bytes = verifier.details['length_signature']
        for n in (1, 2, 8, 32):
            parent, shares = fixture(n)
            records, vector = issue(issuer, parent, shares)
            indices = tuple(shares)
            negatives[str(n)] = controls(verifier, key, sig_bytes, parent, shares, records, vector)
            # One, sparse, half and full recovery. Deduplicate small layouts.
            selections = dict.fromkeys(((indices[-1],), tuple(sorted({indices[0], indices[-1]})), indices[::2], indices))
            for selected in selections:
                rows.append(measure(verifier, key, sig_bytes, parent, shares, records, vector, selected))
    versions = {name: getattr(oqs, name)() for name in ('oqs_version', 'oqs_python_version') if callable(getattr(oqs, name, None))}
    return {'schema': 'sitoshi/split-change-checkpoint-fanout/1', 'algorithm': ALGORITHM,
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'host': {'cpu_affinity': [cpu], 'machine': platform.machine(), 'python': platform.python_version(), 'provider': versions},
            'signature_bytes': sig_bytes, 'fixture_parent_fee_sat': PARENT_FEE, 'fixture_root_cap_sat': CAP,
            'rows': rows, 'refusals_by_fanout': negatives,
            'scope': 'Wallet receipt encoding experiment with a common trusted issuer, enrollment pin, change script and selected outpoints. Synthetic stripped parents. Reported bytes exclude these shared trust and request fields. The verifier reconstructs the parent context on each call. Warm single-process timings cover review through allowance extraction. Production 0102/0103 issuance and physical signer behavior remain open.'}


def main():
    result = run()
    data = (json.dumps(result, sort_keys=True, indent=2) + '\n').encode()
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as handle:
        temporary = Path(handle.name)
    try:
        temporary.write_bytes(data)
        require(json.loads(temporary.read_bytes()) == result, 'dataset readback')
        os.replace(temporary, DATASET)
    finally:
        temporary.unlink(missing_ok=True)
    print(json.dumps({'dataset': str(DATASET), 'sha256': hashlib.sha256(data).hexdigest(), 'rows_passed': len(result['rows']),
                      'fanout_32': [{'selected_outputs': len(row['selected_vouts']), 'receipt_bytes': {k: v['receipt_bytes'] for k, v in row['formats'].items()}, 'median_review_ns': {k: v['median_review_ns'] for k, v in row['formats'].items()}} for row in result['rows'] if row['change_outputs'] == 32]}, sort_keys=True))


if __name__ == '__main__':
    main()
