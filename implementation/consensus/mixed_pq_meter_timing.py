"""Measure the signature-verification component of SIT-BIP-0302 on valid inputs."""
import hashlib
import json
import math
import os
import platform
import random
import statistics
import sys
import tempfile
import time
from collections import Counter
from contextlib import ExitStack
from fractions import Fraction
from pathlib import Path

import oqs


SCHEMES = ('ML-DSA-44', 'Falcon-padded-512', 'SLH-DSA-SHA2-128s')
KEY_BYTES = (1312, 897, 32)
SIG_BYTES = (2420, 666, 7856)
HONEST_COUNTS = (1024, 2306, 496)
REFERENCE_LIMIT = math.lcm(*HONEST_COUNTS)
RULES = {
    'honest_reference': (REFERENCE_LIMIT, tuple(REFERENCE_LIMIT // n for n in HONEST_COUNTS)),
    'sit_bip_0302': (4_000_000, (3732, 1563, 7888)),
}
# Each tuple gives the number of checks of each scheme per arrival cycle.
WORKLOADS = {
    'ml_only': (1, 0, 0),
    'falcon_only': (0, 1, 0),
    'ml_heavy_mixed': (48, 8, 1),
    'falcon_heavy_mixed': (8, 64, 1),
}
ROUNDS = 5
ORDER_SEED = 30231
OUTPUT = Path(__file__).resolve().parents[2] / 'benchmarks' / 'mixed_pq_meter_timing.json'


def mechanism_names():
    def normalize(name):
        return ''.join(c.lower() for c in name if c.isalnum())

    enabled = {normalize(name): name for name in oqs.get_enabled_sig_mechanisms()}
    aliases = [(SCHEMES[0],), (SCHEMES[1],), (SCHEMES[2], 'SLH_DSA_PURE_SHA2_128S')]
    selected = []
    for choices in aliases:
        for name in choices:
            if normalize(name) in enabled:
                selected.append(enabled[normalize(name)])
                break
        else:
            raise RuntimeError(f'Required signature mechanism unavailable: {choices}')
    return selected


def plan(weights, limit, debits):
    # Spread arrivals across the cycle by fractional position. Scheme index breaks ties.
    arrivals = sorted((Fraction(k, n), scheme) for scheme, n in enumerate(weights)
                      for k in range(1, n + 1))
    cycle = [scheme for _, scheme in arrivals]
    used = 0
    counts = [0, 0, 0]
    jobs = []
    while True:
        scheme = cycle[len(jobs) % len(cycle)]
        if used + debits[scheme] > limit:
            break
        jobs.append((scheme, counts[scheme]))
        counts[scheme] += 1
        used += debits[scheme]
    assert used == sum(n * d for n, d in zip(counts, debits))
    assert used <= limit < used + debits[scheme]
    assert len(set(jobs)) == len(jobs)
    return jobs, {'checks': counts, 'units_used': used, 'units_left': limit - used,
                  'next_scheme': SCHEMES[scheme]}


def build_corpus(stack, mechanisms, sizes):
    pools = []
    for alg, (name, size) in enumerate(zip(mechanisms, sizes)):
        verifier = stack.enter_context(oqs.Signature(name))
        records = []
        with oqs.Signature(name) as signer:
            public_key = signer.generate_keypair()
            assert len(public_key) == KEY_BYTES[alg]
            for index in range(size):
                # Fixed-length, globally distinct test digests, including across schemes.
                message = b'SIT302v1' + alg.to_bytes(4, 'big') + index.to_bytes(20, 'big')
                signature = signer.sign(message)
                assert len(signature) == SIG_BYTES[alg]
                assert verifier.verify(message, signature, public_key)
                records.append((verifier.verify, message, signature, public_key))
            assert not verifier.verify(bytes(32), records[0][2], public_key)
        pools.append(records)
        print(f'Validated {size} distinct {name} fixtures', flush=True)
    return pools


def timed(records):
    start_wall = time.perf_counter_ns()
    start_cpu = time.thread_time_ns()
    for verify, message, signature, public_key in records:
        if not verify(message, signature, public_key):
            raise RuntimeError('A previously validated signature failed in the timed pass')
    cpu_ns = time.thread_time_ns() - start_cpu
    wall_ns = time.perf_counter_ns() - start_wall
    assert wall_ns > 0 and cpu_ns > 0
    return {'wall_ns': wall_ns, 'thread_cpu_ns': cpu_ns}


def version(name):
    value = getattr(oqs, name, None)
    return str(value() if callable(value) else value) if value is not None else None


def measure():
    mechanisms = mechanism_names()
    rows = []
    jobs_by_row = []
    for workload, weights in WORKLOADS.items():
        for rule, (limit, debits) in RULES.items():
            jobs, usage = plan(weights, limit, debits)
            counts = usage['checks']
            normalized = sum(Fraction(n, h) for n, h in zip(counts, HONEST_COUNTS))
            assert normalized <= (1 if rule == 'honest_reference' else Fraction(111, 100))
            if workload.endswith('_mixed'):
                assert all(counts)
            else:
                scheme = weights.index(1)
                assert counts[scheme] == limit // debits[scheme]
            rows.append({'workload': workload, 'rule': rule, **usage,
                         'honest_block_fraction': str(normalized), 'timings': {}})
            jobs_by_row.append(jobs)

    sizes = [max(row['checks'][s] for row in rows) for s in range(3)]
    print(f'Preparing signatures per scheme: {sizes}', flush=True)
    rng = random.Random(ORDER_SEED)
    with ExitStack() as stack:
        pools = build_corpus(stack, mechanisms, sizes)
        batches = {}
        for i, jobs in enumerate(jobs_by_row):
            orders = {'arrival': jobs}
            if rows[i]['workload'].endswith('_mixed'):
                orders['grouped'] = sorted(jobs)
                assert orders['grouped'] != jobs
            for ordering, sequence in orders.items():
                assert Counter(sequence) == Counter(jobs)
                batches[i, ordering] = [pools[s][j] for s, j in sequence]
                rows[i]['timings'][ordering] = {'samples': []}
        for round_number in range(1, ROUNDS + 1):
            keys = list(batches)
            rng.shuffle(keys)
            for position, key in enumerate(keys):
                i, ordering = key
                sample = timed(batches[key])
                rows[i]['timings'][ordering]['samples'].append({
                    'round': round_number, 'position': position, **sample})
            print(f'Finished timing round {round_number}', flush=True)

    for row in rows:
        for ordering, timing in row['timings'].items():
            samples = timing['samples']
            assert len(samples) == ROUNDS
            for field in ('wall_ns', 'thread_cpu_ns'):
                timing['median_' + field] = statistics.median(s[field] for s in samples)
            print(row['workload'], row['rule'], ordering, row['checks'],
                  'median_wall_ns', timing['median_wall_ns'], flush=True)
    return {
        'schema_version': 1, 'benchmark': 'SIT-BIP-0302 mixed signature verification',
        'schemes_in_column_order': mechanisms, 'distinct_messages_per_scheme': sizes,
        'honest_checks_per_reference_block': HONEST_COUNTS, 'workload_cycles': WORKLOADS,
        'rules': {k: {'limit': v[0], 'debits': v[1]} for k, v in RULES.items()},
        'rounds': ROUNDS, 'schedule_seed': ORDER_SEED, 'rows': rows,
        'platform': platform.platform(), 'python': sys.version.split()[0],
        'liboqs': version('oqs_version'), 'liboqs_python': version('oqs_python_version'),
        'cpu_affinity_count': len(os.sched_getaffinity(0)),
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'scope': 'Single-threaded, warm-process Python-to-liboqs verification. Each scheme uses one key. Each pass checks a distinct digest per call. Rules and orderings reuse the same indexed fixtures. Admission stops at the first check that exceeds the selected verification budget. Physical block weight, script execution, transaction parsing, signature caches and IBD are outside the measurement.'
    }


def main():
    receipt = measure()
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=OUTPUT.parent, delete=False) as tmp:
        path = Path(tmp.name)
    try:
        path.write_text(json.dumps(receipt, indent=2, allow_nan=False) + '\n', encoding='utf-8')
        assert json.loads(path.read_text(encoding='utf-8'))['rows'] == receipt['rows']
        os.replace(path, OUTPUT)
    finally:
        path.unlink(missing_ok=True)
    print('PASS', OUTPUT, flush=True)


if __name__ == '__main__':
    main()
