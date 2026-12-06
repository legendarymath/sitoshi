"""Measure wallet signing service under the frozen Turn 1547 SQIsign predicate.

Each wallet owns its keys in one pinned worker. The standard SQIsign baseline
uses the exact first signature of the retry trial. Key generation, signature
verification and dataset I/O are outside the signing intervals. The signatures
and secret keys are ephemeral. Only payment digests and observations are saved.
"""
import hashlib
import json
import multiprocessing as mp
import os
import platform
import statistics
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path


SQI = 'SQIsign-p324-3'
ML = 'ML-DSA-44'
KEYS = 32
PAYMENTS = 8
CAPS = (1, 4, 16, 64, 128)
# Zero-based byte offsets and least-significant-bit numbering, Turn 1547.
MASK = ((106, 0x10), (131, 0x20), (156, 0x30), (181, 0x20))
DATASET = 'sqisign_wallet_retry_budget.json'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def eligible(signature):
    require(len(signature) == 200, 'unexpected SQIsign signature length')
    return all((signature[offset] & bits) == 0 for offset, bits in MASK)


def self_test():
    blank = bytes(200)
    require(eligible(blank), 'predicate failed on zero input')
    # Test the predicate itself across every input bit, independent of liboqs.
    positions = {(106, 4), (131, 5), (156, 4), (156, 5), (181, 5)}
    for offset in range(200):
        for bit in range(8):
            probe = bytearray(blank)
            probe[offset] = 1 << bit
            require(eligible(probe) == ((offset, bit) not in positions), 'mask mismatch')
    for hit in (1, 4, 5, 128, None):
        used = hit if hit is not None else CAPS[-1]
        checkpoints = {i: [i, 10 * i] for i in range(1, used + 1)}
        for cap in CAPS:
            view = budget_view(hit, checkpoints, cap)
            require(view['finished'] == (hit is not None and hit <= cap), 'completion boundary')
            require(view['cpu_ns'] == min(used, cap), 'censored endpoint')


def budget_view(hit, checkpoints, cap):
    finished = hit is not None and hit <= cap
    attempts = hit if finished else cap
    cpu, wall = checkpoints[attempts]
    return {'finished': finished, 'attempts': attempts, 'cpu_ns': cpu, 'elapsed_ns': wall}


def ordinary_sign(signer, message):
    wall0 = time.perf_counter_ns()
    cpu0 = time.thread_time_ns()
    signature = signer.sign(message)
    cpu = time.thread_time_ns() - cpu0
    wall = time.perf_counter_ns() - wall0
    return signature, {'cpu_ns': cpu, 'elapsed_ns': wall, 'signature_B': len(signature)}


def retry_trial(signer, message):
    checkpoints = {}
    hit = None
    selected = None
    wall0 = time.perf_counter_ns()
    cpu0 = time.thread_time_ns()
    first = signer.sign(message)
    first_cpu = time.thread_time_ns() - cpu0
    first_wall = time.perf_counter_ns() - wall0
    signature = first
    for attempt in range(1, CAPS[-1] + 1):
        if attempt > 1:
            signature = signer.sign(message)
        accepted = eligible(signature)
        if accepted or attempt in CAPS:
            cpu = time.thread_time_ns() - cpu0
            wall = time.perf_counter_ns() - wall0
            checkpoints[attempt] = [cpu, wall]
        if accepted:
            hit = attempt
            selected = signature
            break
    baseline = {'cpu_ns': first_cpu, 'elapsed_ns': first_wall, 'signature_B': len(first)}
    views = {str(cap): budget_view(hit, checkpoints, cap) for cap in CAPS}
    return first, baseline, selected, hit, views


def check_signature(reader, public, signature, message):
    require(reader.verify(message, signature, public), 'honest signature failed verification')


def measure_shard(job):
    cpu, key_ids = job
    os.sched_setaffinity(0, {cpu})
    import oqs
    rows = []
    for key_id in key_ids:
        with oqs.Signature(SQI) as sq, oqs.Signature(ML) as ml, oqs.Signature(SQI) as sq_reader, oqs.Signature(ML) as ml_reader:
            sq_pk = sq.generate_keypair()
            ml_pk = ml.generate_keypair()
            for payment in range(PAYMENTS):
                message = hashlib.sha256(b'Sitoshi/wallet-retry/v1\0' + key_id.to_bytes(4, 'big') + payment.to_bytes(4, 'big')).digest()
                ml_first = (key_id + payment) % 2 == 0
                if ml_first:
                    ml_sig, ml_time = ordinary_sign(ml, message)
                first, sq_time, selected, hit, views = retry_trial(sq, message)
                if not ml_first:
                    ml_sig, ml_time = ordinary_sign(ml, message)
                require(len(ml_sig) == 2420, 'unexpected ML-DSA-44 signature length')
                check_signature(ml_reader, ml_pk, ml_sig, message)
                check_signature(sq_reader, sq_pk, first, message)
                if hit is not None:
                    require(eligible(selected), 'ineligible signature returned')
                    if hit > 1:
                        check_signature(sq_reader, sq_pk, selected, message)
                require(eligible(first) == (hit == 1), 'first candidate disagrees with retry rule')
                rows.append({'key': key_id, 'payment': payment, 'digest': message.hex(), 'core': cpu,
                             'sqi_pk_sha256': hashlib.sha256(sq_pk).hexdigest(),
                             'ml_pk_sha256': hashlib.sha256(ml_pk).hexdigest(), 'ml_first': ml_first,
                             'ordinary_sqi': sq_time, 'ordinary_ml': ml_time,
                             'first_qualifying_attempt': hit, 'budgets': views})
    version = getattr(oqs, 'oqs_version', None)
    return rows, str(version()) if callable(version) else None


def timing_summary(samples):
    result = {}
    for field in ('cpu_ns', 'elapsed_ns'):
        values = sorted(sample[field] for sample in samples)
        result[field] = {'sum': sum(values), 'median': statistics.median(values),
                         'p95_nearest_rank': values[(95 * len(values) + 99) // 100 - 1], 'max': values[-1]}
    return result


def summarize(rows):
    expected = {(key, payment) for key in range(KEYS) for payment in range(PAYMENTS)}
    require(len(rows) == len(expected) and {(r['key'], r['payment']) for r in rows} == expected, 'incomplete panel')
    require(len({r['digest'] for r in rows}) == len(rows), 'duplicate payment digest')
    for field in ('sqi_pk_sha256', 'ml_pk_sha256'):
        per_key = [{r[field] for r in rows if r['key'] == key} for key in range(KEYS)]
        require(all(len(s) == 1 for s in per_key) and len(set.union(*per_key)) == KEYS, 'public key assignment mismatch')
    for r in rows:
        previous = {'cpu_ns': 0, 'elapsed_ns': 0}
        hit = r['first_qualifying_attempt']
        for cap in CAPS:
            sample = r['budgets'][str(cap)]
            require(sample['finished'] == (hit is not None and hit <= cap), 'budget verdict mismatch')
            for field in ('cpu_ns', 'elapsed_ns'):
                require(sample[field] >= previous[field] and sample[field] > 0, 'nonmonotone clock')
            previous = sample
    summary = {field: timing_summary([r[field] for r in rows]) for field in ('ordinary_sqi', 'ordinary_ml')}
    summary['retry'] = {}
    for cap in CAPS:
        samples = [r['budgets'][str(cap)] for r in rows]
        completed = sum(s['finished'] for s in samples)
        summary['retry'][str(cap)] = {'completed': completed, 'exhausted': len(samples) - completed,
            'sign_calls': sum(s['attempts'] for s in samples), 'all_requests': timing_summary(samples),
            'completed_by_key': [sum(r['budgets'][str(cap)]['finished'] for r in rows if r['key'] == k) for k in range(KEYS)]}
    return summary


def main():
    self_test()
    cpus = sorted(os.sched_getaffinity(0))[:16]
    jobs = [(cpu, list(range(i, KEYS, len(cpus)))) for i, cpu in enumerate(cpus)]
    with ProcessPoolExecutor(max_workers=len(jobs), mp_context=mp.get_context('spawn')) as pool:
        shards = list(pool.map(measure_shard, jobs))
    rows = sorted((r for shard, _ in shards for r in shard), key=lambda r: (r['key'], r['payment']))
    summary = summarize(rows)
    dataset = {'schema': 1, 'algorithms': [SQI, ML], 'mask_offset_and_bits': MASK,
               'liboqs_version': shards[0][1], 'platform': platform.platform(), 'python': platform.python_version(),
               'affinity_cpus': cpus, 'keys_per_algorithm': KEYS, 'payments_per_key': PAYMENTS, 'caps': CAPS,
               'scope': 'Pinned Linux processes signing synthetic 32-byte payment digests. Retry intervals include the predicate and loop. Times exclude key generation and self-verification. Exhaustion is right-censored at the specified cap.',
               'summary': summary, 'requests': rows}
    target = Path(__file__).resolve().parents[2] / 'benchmarks' / DATASET
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=target.parent, delete=False) as out:
        tmp = Path(out.name)
        try:
            json.dump(dataset, out, separators=(',', ':'), allow_nan=False)
            out.write('\n')
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    try:
        saved = json.loads(tmp.read_text(encoding='utf-8'))
        require(summarize(saved['requests']) == saved['summary'], 'dataset replay mismatch')
        os.replace(tmp, target)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': 'benchmarks/' + DATASET, 'summary': summary}))


if __name__ == '__main__':
    main()
