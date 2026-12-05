from contextlib import ExitStack
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
from statistics import median
import tempfile
import time

import oqs


BUDGET = 8192
ROUNDS = 9
SCHEMES = ('ML-DSA-44', 'Falcon-padded-512', 'SQIsign-p324-3')
DATASET = Path(__file__).resolve().parents[2] / 'benchmarks' / 'pq_verify_equal_witness_budget.json'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def item(data):
    size = len(data)
    require(size <= 65535, 'item exceeds supported fixture size')
    prefix = bytes([size]) if size < 253 else b'\xfd' + size.to_bytes(2, 'little')
    return prefix + data


def read_pair(frame):
    require(frame[:1] == b'\x02', 'expected two witness items')
    offset = 1
    parts = []
    for _ in range(2):
        require(offset < len(frame), 'missing item length')
        size = frame[offset]
        offset += 1
        if size == 253:
            require(offset + 2 <= len(frame), 'truncated CompactSize')
            size = int.from_bytes(frame[offset:offset + 2], 'little')
            require(size >= 253, 'nonminimal CompactSize')
            offset += 2
        else:
            require(size < 253, 'unsupported CompactSize width')
        require(offset + size <= len(frame), 'truncated item')
        parts.append(frame[offset:offset + size])
        offset += size
    require(offset == len(frame), 'trailing witness bytes')
    return tuple(parts)


def make_corpus(name, verifier):
    fixtures = []
    checks = []
    keys = set()
    frame_size = None
    used = 0
    while frame_size is None or used + frame_size <= BUDGET:
        index = len(fixtures).to_bytes(4, 'little')
        msg = sha256(b'Sitoshi/equal-witness-budget/v1\x00' + index).digest()
        with oqs.Signature(name) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
        frame = b'\x02' + item(pk) + item(sig)
        if frame_size is None:
            frame_size = len(frame)
            require(frame_size <= BUDGET, name + ' does not fit')
        require(len(frame) == frame_size, name + ' produced variable-width frames')
        wire_pk, wire_sig = read_pair(frame)
        require((wire_pk, wire_sig) == (pk, sig), 'wire round trip failed')
        require(pk not in keys, 'repeated public key')
        keys.add(pk)
        require(verifier.verify(msg, wire_sig, wire_pk), 'valid fixture rejected')
        changed = bytes([msg[0] ^ 1]) + msg[1:]
        require(not verifier.verify(changed, wire_sig, wire_pk), 'changed digest accepted')
        checks.append((msg, wire_sig, wire_pk))
        fixtures.append({'digest_hex': msg.hex(), 'witness_hex': frame.hex()})
        used += len(frame)
    require(used <= BUDGET < used + frame_size, 'budget fill failed')
    return checks, {'checks_per_batch': len(checks), 'frame_bytes': frame_size,
                    'occupied_bytes': used, 'unused_bytes': BUDGET - used,
                    'fixtures': fixtures, 'samples': []}


def time_batch(verifier, checks):
    wall_start = time.perf_counter_ns()
    cpu_start = time.process_time_ns()
    for msg, sig, pk in checks:
        if not verifier.verify(msg, sig, pk):
            raise ValueError('timed verification failed')
    cpu = time.process_time_ns() - cpu_start
    wall = time.perf_counter_ns() - wall_start
    require(cpu > 0 and wall > 0, 'unusable clock sample')
    return {'process_cpu_ns': cpu, 'elapsed_ns': wall}


def publish(report):
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent,
                                     prefix=DATASET.stem + '.', suffix='.tmp', delete=False) as stream:
        temporary = Path(stream.name)
    try:
        temporary.write_text(json.dumps(report, indent=2, allow_nan=False) + '\n', encoding='utf-8')
        require(json.loads(temporary.read_text(encoding='utf-8')) == report, 'dataset readback failed')
        os.replace(temporary, DATASET)
    finally:
        temporary.unlink(missing_ok=True)


def main():
    enabled = set(oqs.get_enabled_sig_mechanisms())
    missing = set(SCHEMES) - enabled
    require(not missing, 'missing liboqs mechanisms: ' + ', '.join(sorted(missing)))
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU pin failed')
    model = next((line.partition(':')[2].strip() for line in Path('/proc/cpuinfo').read_text().splitlines()
                  if line.startswith('model name')), platform.machine())
    report = {'benchmark': 'pq_verify_equal_witness_budget_v1', 'budget_bytes': BUDGET,
              'rounds': ROUNDS, 'cpu_id': cpu, 'cpu_model': model, 'kernel': platform.release(),
              'architecture': platform.machine(), 'python': platform.python_version(),
              'liboqs': oqs.oqs_version(), 'liboqs_python': oqs.oqs_python_version(),
              'wire_scope': 'Two witness items per input: full public key followed by signature. Includes stack count and CompactSize lengths. Excludes transaction, tapleaf and control block.',
              'timing_scope': 'Warm liboqs-python verify loop over previously decoded public fixtures. Includes Python call overhead. Key generation, signing, hashing and parsing occur before timing.',
              'schemes': {}}
    with ExitStack() as stack:
        verifiers = {name: stack.enter_context(oqs.Signature(name)) for name in SCHEMES}
        batches = {}
        for name in SCHEMES:
            batches[name], report['schemes'][name] = make_corpus(name, verifiers[name])
        for r in range(ROUNDS):
            start = r % len(SCHEMES)
            for name in SCHEMES[start:] + SCHEMES[:start]:
                report['schemes'][name]['samples'].append(time_batch(verifiers[name], batches[name]))
    for row in report['schemes'].values():
        row['median_batch_cpu_ns'] = median(s['process_cpu_ns'] for s in row['samples'])
        row['median_batch_elapsed_ns'] = median(s['elapsed_ns'] for s in row['samples'])
    baseline = report['schemes']['ML-DSA-44']['median_batch_cpu_ns']
    for row in report['schemes'].values():
        row['batch_cpu_ratio_to_ml_dsa_44'] = row['median_batch_cpu_ns'] / baseline
    publish(report)
    print(json.dumps({name: {k: v for k, v in row.items() if k not in ('fixtures', 'samples')}
                      for name, row in report['schemes'].items()}, sort_keys=True))


if __name__ == '__main__':
    main()
