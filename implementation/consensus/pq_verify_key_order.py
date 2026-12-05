"""Measure verification order on identical signed records through liboqs-python."""
import hashlib
import json
import os
import platform
import statistics
import sys
import tempfile
import time
from importlib import metadata
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'pq_verify_key_order.json'
VERIFY = 'python3 implementation/consensus/pq_verify_key_order.py'
KEYS = 8
MESSAGES = 4
PASSES = 8
TRIALS = 8


def mechanisms():
    enabled = set(oqs.get_enabled_sig_mechanisms())
    candidates = (
        ('ML-DSA-44',),
        ('Falcon-padded-512',),
        ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple'),
    )
    selected = []
    for names in candidates:
        match = next((name for name in names if name in enabled), None)
        if match is None:
            raise RuntimeError(f'Provider has none of {names}')
        selected.append(match)
    return selected


def corpus(algorithm):
    keys, records = [], []
    digest = hashlib.sha256()
    for key_index in range(KEYS):
        with oqs.Signature(algorithm) as signer:
            public_key = bytes(signer.generate_keypair())
            keys.append(public_key)
            for message_index in range(MESSAGES):
                label = f'sitoshi/pq-verify-key-order/1/{algorithm}/{key_index}/{message_index}'
                message = hashlib.sha256(label.encode('ascii')).digest()
                signature = bytes(signer.sign(message))
                records.append((message, signature, public_key))
                for field in (message, signature, public_key):
                    digest.update(len(field).to_bytes(4, 'little'))
                    digest.update(field)
    if len(set(keys)) != KEYS or len({r[0] for r in records}) != KEYS * MESSAGES:
        raise RuntimeError('Repeated fixture key or message')
    return keys, records, digest.hexdigest()


def make_orders(records):
    grouped = list(range(len(records)))
    interleaved = [k * MESSAGES + m for m in range(MESSAGES) for k in range(KEYS)]
    if sorted(interleaved) != grouped:
        raise RuntimeError('Verification orders cover different records')
    orders = {name: [records[i] for i in order] for name, order in
              [('grouped', grouped), ('interleaved', interleaved)]}
    for name, rows in orders.items():
        transitions = sum(a[2] != b[2] for a, b in zip(rows, rows[1:]))
        expected = KEYS - 1 if name == 'grouped' else len(records) - 1
        if transitions != expected:
            raise RuntimeError(f'Unexpected key order in {name}')
    return orders


def time_batch(verify, rows):
    wall_start = time.perf_counter_ns()
    cpu_start = time.thread_time_ns()
    accepted = 0
    for _ in range(PASSES):
        for message, signature, key in rows:
            accepted += bool(verify(message, signature, key))
    cpu_ns = time.thread_time_ns() - cpu_start
    wall_ns = time.perf_counter_ns() - wall_start
    if accepted != PASSES * len(rows) or min(cpu_ns, wall_ns) <= 0:
        raise RuntimeError('Incomplete or untimed verification batch')
    return {'accepted': accepted, 'cpu_ns': cpu_ns, 'wall_ns': wall_ns}


def run_algorithm(algorithm):
    keys, records, digest = corpus(algorithm)
    orders = make_orders(records)
    trials = []
    with oqs.Signature(algorithm) as verifier:
        verify = verifier.verify
        for index, (message, signature, key) in enumerate(records):
            other_key = keys[(index // MESSAGES + 1) % KEYS]
            other_message = records[(index + 1) % len(records)][0]
            if not verify(message, signature, key):
                raise RuntimeError(f'{algorithm} refused valid record {index}')
            if verify(other_message, signature, key) or verify(message, signature, other_key):
                raise RuntimeError(f'{algorithm} accepted a mismatched record {index}')
        for rows in orders.values():
            time_batch(verify, rows)
        for trial in range(TRIALS):
            order = ['grouped', 'interleaved'] if trial % 2 == 0 else ['interleaved', 'grouped']
            samples = {name: time_batch(verify, orders[name]) for name in order}
            trials.append({'order': order, 'samples': samples})
    def median_per_call(name, clock):
        batches = [trial['samples'][name] for trial in trials]
        return statistics.median(batch[clock] / batch['accepted'] for batch in batches)
    ratios = [t['samples']['interleaved']['cpu_ns'] / t['samples']['grouped']['cpu_ns'] for t in trials]
    return {
        'provider_mechanism': algorithm, 'corpus_sha256': digest,
        'public_key_bytes': sorted({len(key) for key in keys}),
        'signature_bytes': sorted({len(record[1]) for record in records}),
        'valid_controls': len(records), 'wrong_message_refusals': len(records),
        'wrong_key_refusals': len(records), 'trials': trials,
        'median_cpu_ns_per_verify': {name: median_per_call(name, 'cpu_ns') for name in orders},
        'median_wall_ns_per_verify': {name: median_per_call(name, 'wall_ns') for name in orders},
        'median_paired_cpu_ratio_interleaved_over_grouped': statistics.median(ratios),
    }


def main():
    original = os.sched_getaffinity(0)
    cpu = min(original)
    try:
        os.sched_setaffinity(0, {cpu})
        if os.sched_getaffinity(0) != {cpu}:
            raise RuntimeError('CPU affinity check failed')
        results = [run_algorithm(name) for name in mechanisms()]
    finally:
        os.sched_setaffinity(0, original)
    cpu_info = Path('/proc/cpuinfo').read_text().splitlines()
    model = next((line.partition(':')[2].strip() for line in cpu_info if line.startswith('model name')), platform.machine())
    try:
        binding = metadata.version('liboqs-python')
    except metadata.PackageNotFoundError:
        binding = 'unreported'
    report = {
        'schema': 'sitoshi/pq-verify-key-order/1', 'verify_cmd': VERIFY,
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'cpu_model': model, 'logical_cpu': cpu, 'architecture': platform.machine(),
        'python': sys.version.split()[0], 'liboqs_python': binding,
        'liboqs': str(getattr(oqs, 'oqs_version', lambda: 'unreported')()),
        'keys': KEYS, 'messages_per_key': MESSAGES, 'message_bytes': 32,
        'passes_per_sample': PASSES, 'paired_trials': TRIALS,
        'scope': 'Warm, single-thread Python binding and provider calls. Each algorithm uses one freshly signed corpus across both orders. Key generation, signing and negative controls run outside the timers. Results describe this corpus and host. A SPHINCS+ provider row, if selected, measures that named predecessor. Bitcoin block parsing and hardware signing are outside the measurement.',
        'results': results,
    }
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, suffix='.tmp', delete=False) as temp:
        path = Path(temp.name)
    try:
        path.write_text(json.dumps(report, indent=2, allow_nan=False) + '\n', encoding='utf-8')
        if json.loads(path.read_text(encoding='utf-8')) != report:
            raise RuntimeError('Dataset readback mismatch')
        os.replace(path, DATASET)
    finally:
        path.unlink(missing_ok=True)
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), 'sha256': hashlib.sha256(DATASET.read_bytes()).hexdigest(), 'median_cpu_ns_per_verify': {r['provider_mechanism']: r['median_cpu_ns_per_verify'] for r in results}}, sort_keys=True))


if __name__ == '__main__':
    main()
