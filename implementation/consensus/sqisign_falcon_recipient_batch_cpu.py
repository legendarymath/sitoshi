"""Compare valid SQIsign and Falcon payment authorizations for one fixed payout list.

Each sender starts with one sufficiently funded input. The digest is a benchmark
commitment to a Bitcoin-format stripped transaction, its input amount and the
signer's public key. This is an offline detached-signature benchmark. It does
not measure transaction admission, input consolidation, sighash construction,
block capacity or a Bitcoin Core consensus verification path.
"""
import argparse
import hashlib
import itertools
import json
import os
import platform
import random
import statistics
import struct
import subprocess
import sys
import time
from contextlib import ExitStack
from pathlib import Path

import oqs


ALGORITHMS = {'falcon': 'Falcon-padded-512', 'sqi': 'SQIsign-p324-3'}
GROUPS = (1, 2, 3, 4)
RECIPIENTS = 256
ROUNDS = 24
REFERENCE = 'falcon/256'
ROLES = ('reference', 'sqi', 'matched_falcon')
ORDERS = tuple(itertools.permutations(ROLES))
DATASET = Path('benchmarks/sqisign_falcon_recipient_batch_cpu.json')
SCHEMA = 'sitoshi.recipient-batch-cpu.v1'


def check(ok, why):
    if not ok:
        raise ValueError(why)


def sha(data):
    return hashlib.sha256(data).digest()


def compact(n):
    if 0 <= n < 253:
        return bytes([n])
    if 253 <= n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    raise ValueError('count outside fixture range')


def payment(i):
    # Deterministic, distinct P2WPKH-shaped test destinations. No wallet keys needed.
    script = b'\x00\x14' + sha(b'Sitoshi payout address v1' + struct.pack('<I', i))[:20]
    amount = 100_000 + i
    return amount, struct.pack('<Q', amount) + compact(len(script)) + script


PAYMENTS = tuple(payment(i) for i in range(RECIPIENTS))


def pieces(count):
    return [(j * RECIPIENTS // count, (j + 1) * RECIPIENTS // count) for j in range(count)]


def digest(case, index, lo, hi, pk):
    outpoint = sha(b'Sitoshi synthetic funding v1/' + case.encode() + struct.pack('<I', index)) + bytes(4)
    vin = outpoint + b'\x00' + bytes.fromhex('ffffffff')
    selected = PAYMENTS[lo:hi]
    tx = struct.pack('<I', 2) + b'\x01' + vin + compact(len(selected))
    tx += b''.join(out for _, out in selected) + bytes(4)
    funded = sum(value for value, _ in selected) + 1000
    return sha(b'Sitoshi detached payout benchmark v1\x00' + struct.pack('<Q', funded) + compact(len(pk)) + pk + tx)


def cases():
    return [REFERENCE] + [f'{kind}/{n}' for n in GROUPS for kind in ALGORITHMS]


def resolve():
    enabled = {name.casefold(): name for name in oqs.get_enabled_sig_mechanisms()}
    missing = [name for name in ALGORITHMS.values() if name.casefold() not in enabled]
    check(not missing, 'liboqs is missing ' + ', '.join(missing))
    return {kind: enabled[name.casefold()] for kind, name in ALGORITHMS.items()}


def make_corpus(names):
    corpus = {}
    for case in cases():
        kind, count = case.split('/')
        rows = []
        for index, (lo, hi) in enumerate(pieces(int(count))):
            with oqs.Signature(names[kind]) as signer:
                pk = signer.generate_keypair()
                msg = digest(case, index, lo, hi, pk)
                sig = signer.sign(msg)
            rows.append({'first': lo, 'end': hi, 'public_key': pk.hex(), 'signature': sig.hex()})
        corpus[case] = rows
    return corpus


def prepare(corpus, verifiers):
    check(set(corpus) == set(cases()), 'missing or extra payment panel')
    check(len({out[9:] for _, out in PAYMENTS}) == RECIPIENTS, 'recipient script collision')
    seen = set()
    prepared = {}
    for case in cases():
        kind, n = case.split('/')
        partitions = pieces(int(n))
        rows = corpus[case]
        check([(r['first'], r['end']) for r in rows] == partitions, 'incorrect payout partition')
        covered = [i for lo, hi in partitions for i in range(lo, hi)]
        check(covered == list(range(RECIPIENTS)), 'recipient omitted or repeated')
        triples = []
        verify = verifiers[kind].verify
        for index, row in enumerate(rows):
            pk = bytes.fromhex(row['public_key'])
            sig = bytes.fromhex(row['signature'])
            check((kind, pk) not in seen, 'funding key reused')
            seen.add((kind, pk))
            msg = digest(case, index, row['first'], row['end'], pk)
            check(verify(msg, sig, pk), 'payment signature failed for ' + case)
            triples.append((msg, sig, pk))
        msg, sig, pk = triples[0]
        changed = bytes([msg[0] ^ 1]) + msg[1:]
        check(not verify(changed, sig, pk), 'changed digest accepted for ' + case)
        prepared[case] = (verify, triples)
    return prepared


def schedule():
    rng = random.Random(1978)
    per_group = {}
    for n in GROUPS:
        orders = list(ORDERS) * (ROUNDS // len(ORDERS))
        rng.shuffle(orders)
        per_group[n] = orders
    for round_id in range(ROUNDS):
        groups = list(GROUPS)
        rng.shuffle(groups)
        for n in groups:
            yield round_id, n, list(per_group[n][round_id])


def measure(prepared):
    rows = []
    for round_id, n, order in schedule():
        lookup = {'reference': REFERENCE, 'sqi': f'sqi/{n}', 'matched_falcon': f'falcon/{n}'}
        times = {}
        for role in order:
            verify, triples = prepared[lookup[role]]
            start = time.thread_time_ns()
            for msg, sig, pk in triples:
                if not verify(msg, sig, pk):
                    raise ValueError('timed payment failed')
            times[role] = time.thread_time_ns() - start
        rows.append({'round': round_id, 'senders': n, 'order': order, 'thread_ns': times})
    return rows


def summarize(rows, prepared):
    expected = list(schedule())
    check(len(rows) == len(expected), 'incomplete timing panel')
    by_group = {n: [] for n in GROUPS}
    for row, (r, n, order) in zip(rows, expected):
        check((row['round'], row['senders'], row['order']) == (r, n, order), 'timing order mismatch')
        times = row['thread_ns']
        check(set(times) == set(ROLES) and all(type(v) is int and v > 0 for v in times.values()), 'invalid CPU sample')
        by_group[n].append(times)
    result = {}
    for n, samples in by_group.items():
        result[str(n)] = {
            'recipients_per_sender': [hi - lo for lo, hi in pieces(n)],
            'median_group_thread_ns': {role: statistics.median(x[role] for x in samples) for role in ROLES},
            'median_paired_sqi_over_256_falcon': statistics.median(x['sqi'] / x['reference'] for x in samples),
            'median_paired_sqi_over_matched_falcon': statistics.median(x['sqi'] / x['matched_falcon'] for x in samples),
            'rounds_within_256_falcon_cpu': sum(x['sqi'] <= x['reference'] for x in samples),
        }
    fields = {case: sum(len(pk) + len(sig) for _, sig, pk in prepared[case][1]) for case in cases()}
    return {'groups': result, 'detached_public_key_plus_signature_bytes': fields}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mode', choices=('measure', 'replay'))
    ap.add_argument('--dataset', type=Path, default=DATASET)
    args = ap.parse_args()
    names = resolve()
    check(compact(252).hex() == 'fc' and compact(256).hex() == 'fd0001', 'output-count encoding')
    check(ROUNDS % len(ORDERS) == 0, 'unbalanced timing design')
    payouts = sha(b''.join(out for _, out in PAYMENTS)).hex()
    source = sha(Path(__file__).read_bytes()).hex()
    with ExitStack() as stack:
        verifiers = {k: stack.enter_context(oqs.Signature(v)) for k, v in names.items()}
        if args.mode == 'measure':
            cpu = min(os.sched_getaffinity(0))
            os.sched_setaffinity(0, {cpu})
            check(os.sched_getaffinity(0) == {cpu}, 'failed to pin CPU')
            corpus = make_corpus(names)
            prepared = prepare(corpus, verifiers)
            rows = measure(prepared)
            cpuinfo = Path('/proc/cpuinfo').read_text().splitlines()
            cpu_model = next((s.partition(':')[2].strip() for s in cpuinfo if s.startswith('model name')), platform.machine())
            doc = {'schema': SCHEMA, 'source_sha256': source, 'payouts_sha256': payouts,
                   'host': {'machine': platform.machine(), 'cpu_model': cpu_model, 'logical_cpu': cpu,
                            'python': sys.version, 'liboqs': oqs.oqs_version(), 'clock': 'thread_time_ns'},
                   'algorithms': names, 'recipients': RECIPIENTS, 'rounds_per_group': ROUNDS,
                   'scope': __doc__.strip(), 'corpus': corpus, 'samples': rows, 'summary': summarize(rows, prepared)}
            args.dataset.write_text(json.dumps(doc, sort_keys=True, indent=2) + '\n', encoding='utf-8')
        else:
            doc = json.loads(args.dataset.read_bytes())
            check(doc['schema'] == SCHEMA and doc['source_sha256'] == source, 'schema or source mismatch')
            check(doc['payouts_sha256'] == payouts and doc['algorithms'] == names, 'payouts or algorithm mismatch')
            check(doc['recipients'] == RECIPIENTS and doc['rounds_per_group'] == ROUNDS, 'design mismatch')
            prepared = prepare(doc['corpus'], verifiers)
            check(summarize(doc['samples'], prepared) == doc['summary'], 'stored summary differs from raw observations')
    print(json.dumps({'mode': args.mode, 'status': 'PASS', 'dataset_sha256': sha(args.dataset.read_bytes()).hex(),
                      'summary': doc['summary']}, sort_keys=True))


if __name__ == '__main__':
    main()
