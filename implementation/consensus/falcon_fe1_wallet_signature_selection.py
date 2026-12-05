"""Measure bounded wallet-side signature selection for Falcon FE-1 first disclosure.

The first signature is always eligible. If its s2 has an exceptional NTT
slot, retain it unchanged. Otherwise compare only zero-tail candidates. This
makes the byte difference exact without imposing an exceptional-tail codec.
The signer is stock liboqs. Host-side arithmetic uses Python and NumPy.
"""

import argparse
import hashlib
import json
import os
import platform
import statistics
import tempfile
import time
from pathlib import Path

import numpy as np
import oqs


Q = 12289
N = 512
PSI = 49
NORM_BOUND = 34034726
KEYS = 32
BUDGETS = (1, 2, 4, 8)
ALG = 'Falcon-padded-512'
DATA = Path(__file__).resolve().parents[2] / 'benchmarks' / 'falcon_fe1_wallet_signature_selection.json'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def evaluation_matrix():
    roots = np.array([pow(PSI, 2 * i + 1, Q) for i in range(N)], dtype=np.int64)
    require(len(set(roots.tolist())) == N and pow(PSI, N, Q) == Q - 1, 'evaluation roots')
    matrix = np.ones((N, N), dtype=np.int64)
    for j in range(1, N):
        matrix[:, j] = (matrix[:, j - 1] * roots) % Q
    return matrix


def unpack_key(pk):
    require(len(pk) == 897 and pk[0] == 9, 'stock key header')
    value = int.from_bytes(pk[1:], 'big')
    h = np.array([(value >> (14 * (N - 1 - j))) & 16383 for j in range(N)], dtype=np.int64)
    require(int(h.max()) < Q, 'noncanonical public key')
    return h


def encode_short(vector):
    parts = []
    for item in vector:
        x = int(item)
        mag = abs(x)
        require(mag <= 2047, 'coefficient outside Falcon comp range')
        parts.append(str(int(x < 0)) + format(mag & 127, '07b') + '0' * (mag >> 7) + '1')
    bits = ''.join(parts)
    bits += '0' * (-len(bits) % 8)
    return int(bits, 2).to_bytes(len(bits) // 8, 'big')


def unpack_short(data):
    bits = ''.join(format(byte, '08b') for byte in data)
    vector = []
    pos = 0
    for _ in range(N):
        require(pos + 9 <= len(bits), 'truncated coefficient')
        negative = bits[pos] == '1'
        low = int(bits[pos + 1:pos + 8], 2)
        end = bits.find('1', pos + 8)
        require(end >= 0, 'unterminated coefficient')
        mag = low + 128 * (end - pos - 8)
        require(mag <= 2047 and not (negative and mag == 0), 'invalid coefficient')
        vector.append(-mag if negative else mag)
        pos = end + 1
    require('1' not in bits[pos:], 'nonzero padding')
    return np.array(vector, dtype=np.int64)


def hash_to_point(nonce, digest):
    shake = hashlib.shake_256(nonce + digest)
    length = 2 * N
    while True:
        words = np.frombuffer(shake.digest(length), dtype='>u2')
        accepted = words[words < 5 * Q]
        if len(accepted) >= N:
            return accepted[:N].astype(np.int64) % Q
        length *= 2


def disclose(matrix, h, digest, sig):
    require(len(sig) == 666 and sig[0] == 0x39, 'padded signature header')
    s2 = unpack_short(sig[41:])
    slots = int(np.count_nonzero((matrix @ s2) % Q == 0))
    c = hash_to_point(sig[1:41], digest)
    product = np.convolve(h, s2)
    folded = product[:N].copy()
    folded[:-1] -= product[N:]
    s1 = ((c - folded + Q // 2) % Q) - Q // 2
    require(int(s1 @ s1 + s2 @ s2) <= NORM_BOUND, 'Falcon norm')
    operand = None if slots else bytes([0xd1]) + encode_short(s1)
    return slots, operand, s1, s2, c


def framed_length(operand):
    size = len(operand)
    require(253 <= size <= 65535, 'unexpected CompactSize class')
    return 3 + size


def selection(rows, budget):
    first = rows[0]
    if first['zero_slots']:
        return {'index': 0, 'saved_wu': 0}
    eligible = [i for i in range(budget) if rows[i]['zero_slots'] == 0]
    winner = min(eligible, key=lambda i: (rows[i]['framed_operand_bytes'], i))
    return {'index': winner, 'saved_wu': first['framed_operand_bytes'] - rows[winner]['framed_operand_bytes']}


def audit_candidate(matrix, h_eval, verifier, pk, digest, sig, disclosure):
    slots, operand, s1, s2, c = disclosure
    require(verifier.verify(digest, sig, pk), 'stock signature rejected')
    # The stock signature supplies an independent real encoding of s2.
    packed = encode_short(s2)
    require(sig[41:] == packed.ljust(len(sig) - 41, b'\0'), 'stock codec disagreement')
    lhs = (matrix @ s1 + h_eval * ((matrix @ s2) % Q)) % Q
    require(np.array_equal(lhs, (matrix @ c) % Q), 'evaluation-domain equation')
    if slots == 0:
        require(operand[0] == 0xd1 and np.array_equal(unpack_short(operand[1:]), s1), 'operand round trip')
    return {'zero_slots': slots,
            'framed_operand_bytes': None if slots else framed_length(operand),
            'operand_sha256': None if slots else hashlib.sha256(operand).hexdigest()}


def payment_digest(index):
    return hashlib.sha256(b'Sitoshi FE-1 public wallet selection fixture\x00' + index.to_bytes(4, 'big')).digest()


def collect(matrix, cpu):
    records = []
    with oqs.Signature(ALG) as verifier:
        for index in range(KEYS):
            digest = payment_digest(index)
            with oqs.Signature(ALG) as signer:
                pk = signer.generate_keypair()
                h = unpack_key(pk)
                h_eval = (matrix @ h) % Q
                rows = []
                for _ in range(max(BUDGETS)):
                    start = time.thread_time_ns()
                    sig = signer.sign(digest)
                    signed = time.thread_time_ns()
                    result = disclose(matrix, h, digest, sig)
                    encoded = time.thread_time_ns()
                    row = audit_candidate(matrix, h_eval, verifier, pk, digest, sig, result)
                    row.update(sig=sig.hex(), sign_ns=signed - start, construct_ns=encoded - signed)
                    rows.append(row)
            records.append({'key': pk.hex(), 'digest': digest.hex(), 'draws': rows})
    return {'schema': 1, 'algorithm': ALG, 'host': platform.platform(), 'machine': platform.machine(),
            'python': platform.python_version(), 'numpy': np.__version__, 'cpu': cpu,
            'clock': 'thread_time_ns', 'records': records}


def describe(values):
    return {'min': min(values), 'median': statistics.median(values), 'max': max(values)}


def summarize(records):
    summary = {}
    for budget in BUDGETS:
        choices = [selection(record['draws'], budget) for record in records]
        saves = [choice['saved_wu'] for choice in choices]
        sign_ns = [sum(row['sign_ns'] for row in r['draws'][:budget]) for r in records]
        build_ns = [sum(row['construct_ns'] for row in r['draws'][:budget]) for r in records]
        summary[str(budget)] = {'choices': choices, 'saved_wu': describe(saves), 'total_saved_wu': sum(saves),
                                'improved_payments': sum(x > 0 for x in saves),
                                'fixed_draw_sign_ns': describe(sign_ns), 'fixed_draw_construct_ns': describe(build_ns)}
    return summary


def replay(dataset, matrix):
    records = dataset['records']
    require(dataset['schema'] == 1 and dataset['algorithm'] == ALG, 'receipt header')
    require(len(records) == KEYS and len({r['key'] for r in records}) == KEYS, 'key corpus')
    with oqs.Signature(ALG) as verifier:
        for index, record in enumerate(records):
            digest = payment_digest(index)
            require(record['digest'] == digest.hex(), 'fixture digest')
            pk = bytes.fromhex(record['key'])
            h = unpack_key(pk)
            h_eval = (matrix @ h) % Q
            rows = record['draws']
            require(len(rows) == max(BUDGETS) and len({r['sig'] for r in rows}) == len(rows), 'randomized draws')
            for row in rows:
                sig = bytes.fromhex(row['sig'])
                checked = audit_candidate(matrix, h_eval, verifier, pk, digest, sig, disclose(matrix, h, digest, sig))
                require(all(row[k] == value for k, value in checked.items()), 'recorded operand')
                require(all(type(row[k]) is int and row[k] > 0 for k in ('sign_ns', 'construct_ns')), 'sample timing')
            savings = [selection(rows, budget)['saved_wu'] for budget in BUDGETS]
            require(savings[0] == 0 and savings == sorted(savings), 'nested selection')
            for winner in {selection(rows, budget)['index'] for budget in BUDGETS}:
                sig = bytes.fromhex(rows[winner]['sig'])
                require(not verifier.verify(digest + b'!', sig, pk), 'changed digest accepted')
    require(dataset['summary'] == summarize(records), 'receipt summary')
    # Exercise fallback and stable ties even if this batch has no exceptional first draw.
    a = {'zero_slots': 0, 'framed_operand_bytes': 620}
    b = {'zero_slots': 0, 'framed_operand_bytes': 617}
    exc = {'zero_slots': 1, 'framed_operand_bytes': None}
    require(selection([exc, b], 2) == {'index': 0, 'saved_wu': 0}, 'first-draw fallback')
    require(selection([a, exc, b, b], 4) == {'index': 2, 'saved_wu': 3}, 'selection or tie break')
    require(any(r['draws'][0]['zero_slots'] == 0 for r in records), 'no measured eligible payments')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    matrix = evaluation_matrix()
    if args.replay:
        dataset = json.loads(DATA.read_bytes())
    else:
        dataset = collect(matrix, cpu)
        dataset['summary'] = summarize(dataset['records'])
    replay(dataset, matrix)
    if not args.replay:
        DATA.parent.mkdir(exist_ok=True)
        with tempfile.NamedTemporaryFile('w', dir=DATA.parent, encoding='utf-8', delete=False) as out:
            json.dump(dataset, out, sort_keys=True, separators=(',', ':'))
            out.write('\n')
        os.replace(out.name, DATA)
    short = {k: {field: value for field, value in v.items() if field != 'choices'} for k, v in dataset['summary'].items()}
    print(json.dumps({'status': 'PASS', 'replay': args.replay, 'dataset': DATA.name,
                      'sha256': hashlib.sha256(DATA.read_bytes()).hexdigest(), 'budgets': short,
                      'exceptional_first_draws': sum(r['draws'][0]['zero_slots'] > 0 for r in dataset['records']),
                      'scope': 'Fixed draw budgets on one host. Per-input WU differences use equal-length padded signatures and the framed witness operand. Timings exclude independent audit, key setup and matrix setup. Digests are fixtures.'}, sort_keys=True))


if __name__ == '__main__':
    main()
