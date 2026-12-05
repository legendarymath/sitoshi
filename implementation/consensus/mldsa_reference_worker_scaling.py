"""Compare ML-DSA verification schedules on matched, transaction-local key layouts."""

import hashlib
import json
import os
import platform
import random
import statistics
import struct
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from pathlib import Path

import oqs


ALGORITHM = 'ML-DSA-44'
TRANSACTIONS = 16
INPUTS = 32
WIDTHS = (1, 2, 4, 8)
LAYOUTS = ('full_keys', 'first_use_references')
ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'mldsa_reference_worker_scaling.json'


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def make_fixture():
    full, references, public_keys = [], [], set()
    corpus_hash = hashlib.sha256()
    for tx in range(TRANSACTIONS):
        full_tx, ref_tx = [], []
        with oqs.Signature(ALGORITHM) as signer:
            key = bytes(signer.generate_keypair())
            require(len(key) == 1312 and key not in public_keys, 'unexpected public key')
            public_keys.add(key)
            for index in range(INPUTS):
                message = hashlib.sha256(b'Sitoshi worker benchmark v1' + struct.pack('>II', tx, index)).digest()
                signature = bytes(signer.sign(message))
                require(len(signature) == 2420, 'unexpected signature length')
                # Full disclosures occupy distinct Python buffers as decoded inputs would.
                full_tx.append((message, signature, memoryview(key).tobytes()))
                ref_tx.append((message, signature, key if index == 0 else 0))
                for field in (message, signature, key):
                    corpus_hash.update(field)
        full.append(full_tx)
        references.append(ref_tx)
    return dict(zip(LAYOUTS, (full, references))), corpus_hash.hexdigest()


def resolve(transactions):
    # A field is either decoded public-key bytes or an earlier disclosure's input index.
    # This measures the lookup after decoding. It implements no wire format or sighash.
    jobs = []
    for transaction in transactions:
        for index, (message, signature, field) in enumerate(transaction):
            if type(field) is int:
                if not 0 <= field < index:
                    raise ValueError('reference outside earlier inputs in this transaction')
                field = transaction[field][2]
            if not isinstance(field, bytes) or len(field) != 1312:
                raise ValueError('expected a direct ML-DSA-44 disclosure')
            jobs.append((message, signature, field))
    return jobs


def verify_range(jobs, start, end):
    # Each shard owns its verifier. No native context is shared between threads.
    with oqs.Signature(ALGORITHM) as verifier:
        return [bool(verifier.verify(*jobs[i])) for i in range(start, end)]


def run_checks(jobs, width, pool):
    if width == 1:
        return verify_range(jobs, 0, len(jobs))
    futures = [pool.submit(verify_range, jobs, len(jobs) * k // width,
                           len(jobs) * (k + 1) // width) for k in range(width)]
    return [accepted for future in futures for accepted in future.result()]


def check_controls(fixtures, pools):
    full = resolve(fixtures['full_keys'])
    referenced = resolve(fixtures['first_use_references'])
    require(full == referenced, 'layouts resolve to different cryptographic jobs')
    require(len(full) == TRANSACTIONS * INPUTS, 'missing jobs')
    for start in range(0, len(full), INPUTS):
        require(len({id(job[2]) for job in full[start:start + INPUTS]}) == INPUTS,
                'full disclosure buffers unexpectedly shared')
        require(len({id(job[2]) for job in referenced[start:start + INPUTS]}) == 1,
                'reference did not reuse the disclosure buffer')
    # Change a digest at the end of one transaction and the key at the start of the next.
    changed = referenced.copy()
    digest_index, key_index = INPUTS - 1, INPUTS
    message, signature, key = changed[digest_index]
    changed[digest_index] = (bytes([message[0] ^ 1]) + message[1:], signature, key)
    message, signature, _ = changed[key_index]
    changed[key_index] = (message, signature, referenced[0][2])
    for width in WIDTHS:
        answers = run_checks(changed, width, pools[width])
        require(len(answers) == len(full), 'control result count changed')
        require([i for i, ok in enumerate(answers) if not ok] == [digest_index, key_index],
                f'wrong control results at width {width}')
    return [digest_index, key_index]


def measure(transactions, width, pool):
    cpu_start = time.process_time_ns()
    start = time.perf_counter_ns()
    jobs = resolve(transactions)
    resolved = time.perf_counter_ns()
    answers = run_checks(jobs, width, pool)
    end = time.perf_counter_ns()
    cpu_ns = time.process_time_ns() - cpu_start
    require(len(answers) == TRANSACTIONS * INPUTS and all(answers), 'valid corpus failed')
    return {'wall_ns': end - start, 'resolve_ns': resolved - start,
            'verify_and_dispatch_ns': end - resolved, 'process_cpu_ns': cpu_ns,
            'accepted': len(answers)}


def summarize(rows):
    indexed = {(r['round'], r['layout'], r['workers']): r['wall_ns'] for r in rows}
    rounds = sorted({r['round'] for r in rows})
    summaries = []
    for layout in LAYOUTS:
        for width in WIDTHS:
            selected = [r for r in rows if (r['layout'], r['workers']) == (layout, width)]
            require(sorted(r['position'] for r in selected) == list(range(len(rounds))),
                    'unbalanced timing order')
            walls = [r['wall_ns'] for r in selected]
            require(all(r['resolve_ns'] + r['verify_and_dispatch_ns'] == r['wall_ns']
                        and r['wall_ns'] > 0 for r in selected), 'invalid clock intervals')
            speedups = [indexed[n, layout, 1] / indexed[n, layout, width] for n in rounds]
            summaries.append({'layout': layout, 'workers': width,
                              'median_wall_ns': statistics.median(walls),
                              'median_paired_speedup_vs_one_worker': statistics.median(speedups)})
    ratios = {str(w): statistics.median(indexed[n, LAYOUTS[1], w] / indexed[n, LAYOUTS[0], w]
                                        for n in rounds) for w in WIDTHS}
    return summaries, ratios


def write_dataset(report):
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent,
                                     prefix=DATASET.stem + '.', delete=False) as output:
        temporary = Path(output.name)
    try:
        temporary.write_text(json.dumps(report, indent=2, allow_nan=False) + '\n', encoding='utf-8')
        require(json.loads(temporary.read_text(encoding='utf-8')) == report, 'dataset round trip failed')
        os.replace(temporary, DATASET)
    finally:
        temporary.unlink(missing_ok=True)


def main():
    fixtures, corpus_hash = make_fixture()
    cells = [(layout, width) for layout in LAYOUTS for width in WIDTHS]
    random.Random(301).shuffle(cells)
    rows = []
    with ExitStack() as stack:
        pools = {1: None}
        for width in WIDTHS[1:]:
            pool = stack.enter_context(ThreadPoolExecutor(max_workers=width))
            pools[width] = pool
            ready = threading.Barrier(width)
            starts = [pool.submit(ready.wait, 30) for _ in range(width)]
            for future in starts:
                future.result()
        rejected = check_controls(fixtures, pools)
        for layout, width in cells:
            measure(fixtures[layout], width, pools[width])
        for n in range(len(cells)):
            for position, (layout, width) in enumerate(cells[n:] + cells[:n]):
                sample = measure(fixtures[layout], width, pools[width])
                rows.append(dict(sample, layout=layout, workers=width, round=n, position=position))
    summaries, ratios = summarize(rows)
    report = {
        'schema_version': 1, 'algorithm': ALGORITHM,
        'fixture': {'transactions': TRANSACTIONS, 'inputs_per_transaction': INPUTS,
                    'reference_target_input': 0, 'corpus_sha256': corpus_hash,
                    'changed_digest_and_wrong_key_rejected_at_indices': rejected},
        'environment': {'platform': platform.platform(), 'python': platform.python_version(),
                        'logical_cpus_in_affinity': len(os.sched_getaffinity(0)),
                        'liboqs': str(getattr(oqs, 'oqs_version', lambda: 'unreported')()),
                        'liboqs_python': str(getattr(oqs, 'oqs_python_version', lambda: 'unreported')())},
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'scope': 'Warm Python worker pools, one fresh verifier context per shard. Measures decoded key lookup, Python dispatch and liboqs verification. Key generation, signing, witness parsing and transaction hashing are outside the clock. Worker counts describe requested concurrency. Bitcoin Core block validation and consensus pricing require separate measurements.',
        'rows': rows, 'summary': summaries, 'median_paired_reference_over_full_wall_ratio': ratios}
    write_dataset(report)
    print(json.dumps({'worker_summaries': summaries, 'reference_over_full': ratios}))
    print('PASS', DATASET.relative_to(ROOT))


if __name__ == '__main__':
    main()
