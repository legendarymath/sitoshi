"""Compare software verification costs at equal serialized SLH signature widths."""

import argparse
import hashlib
import json
import os
import platform
import statistics
import struct
import tempfile
import time
from contextlib import ExitStack
from pathlib import Path

import oqs


PROFILES = {
    'sha2_128s': 'SLH_DSA_PURE_SHA2_128S',
    'shake_128s': 'SLH_DSA_PURE_SHAKE_128S',
    'sha2_128f': 'SLH_DSA_PURE_SHA2_128F',
    'shake_128f': 'SLH_DSA_PURE_SHAKE_128F',
}
PAIRS = [('sha2_128s', 'shake_128s'), ('sha2_128f', 'shake_128f')]
BATCH_SIZE = 8
VERIFY_CMD = 'python3 implementation/consensus/slh_equal_width_verify_cost.py --output benchmarks/slh_equal_width_verify_cost.json'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def item_size(signature):
    size = len(signature)
    require(253 <= size <= 65535, 'unexpected signature size for this CompactSize fixture')
    return len(b'\xfd' + struct.pack('<H', size) + signature)


def prepare(stack, messages):
    verifiers = {}
    corpus = {}
    widths = {}
    for profile, algorithm in PROFILES.items():
        verifier = stack.enter_context(oqs.Signature(algorithm))
        verifiers[profile] = verifier
        records = []
        for message in messages:
            with oqs.Signature(algorithm) as signer:
                public_key = signer.generate_keypair()
                signature = signer.sign(message)
            require(verifier.verify(message, signature, public_key), f'{profile} fixture failed')
            changed = bytes([message[0] ^ 1]) + message[1:]
            require(not verifier.verify(changed, signature, public_key), f'{profile} accepted changed digest')
            records.append((message, signature, public_key))
        sizes = {(len(pk), len(sig), item_size(sig)) for _, sig, pk in records}
        require(len(sizes) == 1, f'{profile} fixture widths differ')
        key_bytes, sig_bytes, framed_bytes = sizes.pop()
        widths[profile] = dict(public_key_bytes=key_bytes, signature_bytes=sig_bytes,
                               framed_signature_item_bytes=framed_bytes)
        corpus[profile] = records
    for left, right in PAIRS:
        require(widths[left] == widths[right], f'{left} and {right} have different widths')
    return verifiers, corpus, widths


def provider_orders():
    names = list(PROFILES)
    rotations = [names[i:] + names[:i] for i in range(len(names))]
    orders = rotations + [row[::-1] for row in rotations]
    for position in range(len(names)):
        for profile in names:
            require(sum(row[position] == profile for row in orders) == 2, 'unbalanced provider order')
    return orders


def check_batch(verifier, records):
    for message, signature, public_key in records:
        if not verifier.verify(message, signature, public_key):
            raise RuntimeError('a timed authentic signature failed verification')


def benchmark(cpu):
    messages = [hashlib.sha256(b'Sitoshi SLH verify cost v1\x00' + i.to_bytes(4, 'big')).digest()
                for i in range(BATCH_SIZE)]
    orders = provider_orders()
    rows = []
    with ExitStack() as stack:
        verifiers, corpus, widths = prepare(stack, messages)
        for profile in PROFILES:
            check_batch(verifiers[profile], corpus[profile])
        for round_index, order in enumerate(orders):
            for position, profile in enumerate(order):
                records = corpus[profile]
                offset = round_index % len(records)
                rotated = records[offset:] + records[:offset]
                verifier = verifiers[profile]
                wall_start = time.perf_counter_ns()
                cpu_start = time.thread_time_ns()
                check_batch(verifier, rotated)
                cpu_ns = time.thread_time_ns() - cpu_start
                wall_ns = time.perf_counter_ns() - wall_start
                require(cpu_ns > 0 and wall_ns > 0, 'timer did not advance')
                rows.append(dict(round=round_index, position=position, profile=profile,
                                 verified=len(rotated), thread_cpu_ns=cpu_ns, wall_ns=wall_ns))
    comparisons = []
    for sha2, shake in PAIRS:
        paired = []
        for round_index in range(len(orders)):
            batch = {r['profile']: r for r in rows if r['round'] == round_index}
            require(len(batch) == len(PROFILES), 'incomplete provider round')
            require(all(r['verified'] == BATCH_SIZE for r in batch.values()), 'incomplete batch')
            paired.append(batch[shake]['thread_cpu_ns'] / batch[sha2]['thread_cpu_ns'])
        comparisons.append(dict(profiles=[sha2, shake], paired_cpu_ratios_shake_over_sha2=paired,
                                median_paired_cpu_ratio=statistics.median(paired)))
    summaries = {}
    for profile in PROFILES:
        samples = [r['thread_cpu_ns'] / r['verified'] for r in rows if r['profile'] == profile]
        require(len(samples) == len(orders), 'missing timed batch')
        summaries[profile] = dict(provider=PROFILES[profile], **widths[profile],
                                  median_batch_mean_cpu_ns_per_verify=statistics.median(samples))
    cpu_info = Path('/proc/cpuinfo').read_text()
    cpu_model = next((line.partition(':')[2].strip() for line in cpu_info.splitlines()
                      if line.startswith('model name')), platform.machine())
    return dict(result='PASS', liboqs=oqs.oqs_version(), python=platform.python_version(),
                architecture=platform.machine(), cpu_model=cpu_model, pinned_logical_cpu=cpu,
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                profiles=summaries, unique_digests=BATCH_SIZE, timed_batches=rows,
                comparisons=comparisons, verify_cmd=VERIFY_CMD,
                scope='Warm software verification through liboqs-python. Each provider signs the same digests with fresh independent keys. Timed batches reuse these fixtures and include Python binding overhead. Item size includes the CompactSize length prefix. Full transaction validation and hardware signing are outside the measurement.')


def write_dataset(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=path.parent,
                                     prefix=path.name + '.', delete=False) as handle:
        temporary = Path(handle.name)
    try:
        temporary.write_text(json.dumps(data, indent=2, allow_nan=False) + '\n', encoding='utf-8')
        require(json.loads(temporary.read_text(encoding='utf-8')) == data, 'dataset readback failed')
        temporary.replace(path)
    finally:
        temporary.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    original = os.sched_getaffinity(0)
    cpu = min(original)
    try:
        os.sched_setaffinity(0, {cpu})
        require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity check failed')
        data = benchmark(cpu)
    finally:
        os.sched_setaffinity(0, original)
    write_dataset(args.output, data)
    print(json.dumps(dict(result=data['result'], dataset=str(args.output), profiles=data['profiles'],
                          comparisons=data['comparisons'], timed_batches=len(data['timed_batches']))))


if __name__ == '__main__':
    main()
