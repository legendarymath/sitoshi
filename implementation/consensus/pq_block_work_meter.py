"""Compare physical weight, imputed weight and a separate PQ work limit on signed fixtures."""
import hashlib
import io
import json
import os
import platform
import struct
import tempfile
from collections import Counter
from contextlib import ExitStack
from importlib import metadata
from pathlib import Path

import oqs


ROOT = Path(__file__).resolve().parents[2]
REPORT = ROOT / 'benchmarks' / 'pq_block_work_meter.json'
SCHEME = 'ML-DSA-44'
BLOCK_WU = 4_000_000
RESERVE_WU = 4_000  # Fixed selection assumption for header, coinbase and other overhead.
TX_WU = BLOCK_WU - RESERVE_WU
WORK_LIMIT = 4_000_000
MODES = ('inline', 'impute_omitted_fields', 'separate_work_limit')
CASES = (
    ('singleton', (0,), 1),
    ('distinct_within_tx', tuple(range(8)), 1),
    ('interleaved', (0, 1, 0, 2, 1, 3, 2, 0), 1),
    ('shared', (0,) * 8, 1),
    ('shared_with_fanout', (0,) * 8, 80),
)


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def u32(n):
    return struct.pack('<I', n)


def u64(n):
    return struct.pack('<Q', n)


def compact(n):
    if n < 253:
        return bytes([n])
    for prefix, fmt, limit in ((253, '<H', 2**16), (254, '<I', 2**32), (255, '<Q', 2**64)):
        if n < limit:
            return bytes([prefix]) + struct.pack(fmt, n)
    raise ValueError('CompactSize overflow')


def field(data):
    return compact(len(data)) + data


def stack(items):
    return compact(len(items)) + b''.join(field(item) for item in items)


def take(stream, n):
    data = stream.read(n)
    if len(data) != n:
        raise ValueError('truncated witness')
    return data


def read_compact(stream):
    prefix = take(stream, 1)[0]
    if prefix < 253:
        return prefix
    tail = take(stream, {253: 2, 254: 4, 255: 8}[prefix])
    value = int.from_bytes(tail, 'little')
    if compact(value) != bytes([prefix]) + tail:
        raise ValueError('noncanonical CompactSize')
    return value


def fixture(case_name, serial, labels, outputs, keys, signers):
    seed = b'SitPQ/meter-fixture/v1/' + case_name.encode() + u32(serial)
    coins = [sha(seed + u32(i)) + u32(0) for i in range(len(labels))]
    vin = compact(len(coins)) + b''.join(coin + b'\x00' + u32(0xfffffffd) for coin in coins)
    amount = 100_000
    payment, remainder = divmod(amount * len(coins) - 1_000, outputs)
    vout = compact(outputs) + b''.join(u64(payment + (i < remainder)) + field(b'\x00\x14' + sha(seed + b'out' + u32(i))[:20]) for i in range(outputs))
    body = vin + vout
    stripped = u32(2) + body + u32(0)
    commitments = [sha(keys[label]) for label in labels]
    prevouts = b''.join(u64(amount) + commitment for commitment in commitments)
    root = sha(b'SitPQ/meter-test-digest/v1' + stripped + prevouts)
    messages = [sha(root + u32(i)) for i in range(len(coins))]
    full, first = [], []
    seen = set()
    for label, commitment, message in zip(labels, commitments, messages):
        sig = signers[label].sign(message)
        inline = stack((keys[label], sig))
        full.append(inline)
        first.append(stack((sig,)) if commitment in seen else inline)
        seen.add(commitment)
    witnesses = {'inline': b''.join(full), 'first': b''.join(first)}
    sizes = {}
    for name, witness in witnesses.items():
        wire = u32(2) + b'\x00\x01' + body + witness + u32(0)
        sizes[name] = {'wire_B': len(wire), 'weight_WU': 3 * len(stripped) + len(wire)}
    return witnesses, sizes, commitments, messages


def validate(wire, commitments, messages, first_use, verifier, pk_bytes, sig_bytes):
    stream = io.BytesIO(wire)
    disclosed = {}
    work = 0
    omitted_field_bytes = 0
    shortfalls = []
    for commitment, message in zip(commitments, messages, strict=True):
        start = stream.tell()
        reuse = first_use and commitment in disclosed
        if read_compact(stream) != (1 if reuse else 2):
            raise ValueError('incorrect disclosure shape')
        if reuse:
            pk = disclosed[commitment]
            omitted_field_bytes += len(field(pk))
        else:
            if read_compact(stream) != pk_bytes:
                raise ValueError('public key length')
            pk = take(stream, pk_bytes)
            if sha(pk) != commitment:
                raise ValueError('prevout key commitment')
            disclosed[commitment] = pk
        if read_compact(stream) != sig_bytes:
            raise ValueError('signature length')
        sig = take(stream, sig_bytes)
        debit = len(pk) + len(sig)
        ordinary_budget = 50 + stream.tell() - start
        shortfalls.append(max(0, debit - ordinary_budget))
        # Only this input's one fixed-template ML-DSA check can use this credit.
        if ordinary_budget + (len(pk) if reuse else 0) < debit:
            raise ValueError('underfunded check')
        if not verifier.verify(message, sig, pk):
            raise ValueError('invalid signature')
        work += debit
    if stream.read(1):
        raise ValueError('trailing witness data')
    return work, omitted_field_bytes, shortfalls


def limits_hit(charged_weight, charged_work, meter):
    hits = []
    if charged_weight > TX_WU:
        hits.append('weight')
    if meter and charged_work > WORK_LIMIT:
        hits.append('pq_work')
    return hits


def expect_reject(fn, reason):
    try:
        fn()
    except ValueError as exc:
        check(str(exc) == reason, (str(exc), reason))
    else:
        raise AssertionError('accepted control: ' + reason)


def workload(name, labels, outputs, keys, signers, verifier, pk_bytes, sig_bytes):
    totals = {mode: Counter() for mode in MODES}
    stopped = {}
    serial = 0
    first_tx = None
    while len(stopped) < len(MODES):
        witnesses, sizes, commitments, messages = fixture(name, serial, labels, outputs, keys, signers)
        def run(data, referenced, coins=commitments, digests=messages):
            return validate(data, coins, digests, referenced, verifier, pk_bytes, sig_bytes)
        full_work, _, inline_short = run(witnesses['inline'], False)
        work, missing, shortfalls = run(witnesses['first'], True)
        check(work == full_work == len(labels) * (pk_bytes + sig_bytes), 'per-check debit')
        check(max(inline_short) == 0, 'inline input budget')
        check(sizes['inline']['weight_WU'] - sizes['first']['weight_WU'] == missing, 'imputed weight')
        if serial == 0:
            first_tx = {'serialization': sizes, 'imputed_WU': missing, 'PQ_units': work,
                        'first_use_shortfall_before_credit_by_input': shortfalls}
            expect_reject(lambda: run(witnesses['first'] + b'\x00', True), 'trailing witness data')
            expect_reject(lambda: run(witnesses['first'], True, [bytes(32)] + commitments[1:]), 'prevout key commitment')
            expect_reject(lambda: run(witnesses['first'], True, commitments, [bytes(32)] + messages[1:]), 'invalid signature')
            if len(set(labels)) < len(labels):
                expect_reject(lambda: run(witnesses['inline'], True), 'incorrect disclosure shape')
            if name == 'interleaved':
                check((sizes['inline']['weight_WU'], sizes['first']['weight_WU']) == (31390, 26130), 'Turn 9 wire receipt')
                check(shortfalls == [0, 0, 1258, 0, 1258, 0, 1258, 1258], 'Turn 15 receipt')
        for mode in MODES:
            if mode in stopped:
                continue
            row = totals[mode]
            physical = sizes['inline' if mode == 'inline' else 'first']
            charge = physical['weight_WU'] + (missing if mode == 'impute_omitted_fields' else 0)
            hit = limits_hit(row['charged_WU'] + charge, row['PQ_units'] + work, mode == 'separate_work_limit')
            if hit:
                stopped[mode] = hit
                continue
            row.update(transactions=1, verified_inputs=len(labels), physical_WU=physical['weight_WU'],
                       tx_wire_B=physical['wire_B'], charged_WU=charge, PQ_units=work)
        serial += 1
    check(totals['inline']['transactions'] == totals['impute_omitted_fields']['transactions'], 'imputed capacity differs from inline')
    for mode, row in totals.items():
        check(row['transactions'] > 0 and row['physical_WU'] <= TX_WU, mode)
        row['unfilled_physical_WU'] = TX_WU - row['physical_WU']
    check(totals['separate_work_limit']['PQ_units'] <= WORK_LIMIT, 'global PQ ceiling')
    return {'case': name, 'input_key_labels': labels, 'outputs_per_tx': outputs, 'first_tx': first_tx,
            'selected_totals': totals, 'limits_exceeded_by_next_signed_transaction': stopped}


def main():
    check(not limits_hit(TX_WU, WORK_LIMIT, True), 'inclusive thresholds')
    check(limits_hit(TX_WU, WORK_LIMIT + 1, True) == ['pq_work'], 'work boundary')
    check(limits_hit(TX_WU + 1, WORK_LIMIT, True) == ['weight'], 'weight boundary')
    with ExitStack() as contexts:
        signers = [contexts.enter_context(oqs.Signature(SCHEME)) for _ in range(8)]
        keys = [signer.generate_keypair() for signer in signers]
        verifier = contexts.enter_context(oqs.Signature(SCHEME))
        pk_bytes = verifier.details['length_public_key']
        sig_bytes = verifier.details['length_signature']
        check((pk_bytes, sig_bytes) == (1312, 2420), 'ML-DSA-44 lengths')
        check(len(set(keys)) == len(keys), 'independent key fixture')
        rows = [workload(name, labels, outputs, keys, signers, verifier, pk_bytes, sig_bytes)
                for name, labels, outputs in CASES]
    report = {'proposal': 'sit-bip-0302-pq-block-work-meter', 'scheme': SCHEME,
              'python': platform.python_version(), 'platform': platform.platform(),
              'liboqs_python': metadata.version('liboqs-python'),
              'block_WU': BLOCK_WU, 'selection_reserve_WU': RESERVE_WU, 'block_PQ_units': WORK_LIMIT,
              'scope': 'Homogeneous transaction selection on serialized, independently signed synthetic prevouts. Each candidate transaction has unique outpoints. Modes share identical signatures. Keys are reused across transactions, with a fresh disclosure table per transaction. The fixed overhead reserve is a selection assumption. Test digest and operand-only witnesses. No activated Core interpreter, observed fee market, relay timing or IBD timing.',
              'cases': rows}
    REPORT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=REPORT.parent, delete=False, encoding='utf-8') as tmp:
        temp_path = Path(tmp.name)
    try:
        temp_path.write_text(json.dumps(report, indent=2, allow_nan=False) + '\n', encoding='utf-8')
        os.replace(temp_path, REPORT)
    finally:
        temp_path.unlink(missing_ok=True)
    for case in rows:
        print(json.dumps({'case': case['case'], 'selected': case['selected_totals'],
                          'next_tx_exceeds': case['limits_exceeded_by_next_signed_transaction']}))
    print('PASS', REPORT)


if __name__ == '__main__':
    main()
