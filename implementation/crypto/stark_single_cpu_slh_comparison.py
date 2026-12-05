"""Replay the council STARK prototype and bracket it with direct SLH verification.

The prototype owns its proof format, input counts and verifier timer. The direct
control measures two ordinary FIPS 205 signature checks over 32-byte messages.
The two workloads have separate security assumptions and verification statements.
"""

import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

import oqs


ROOT = Path(__file__).resolve().parents[2]
PROTOTYPE = Path('implementation/crypto/stark_pq_agg_proto.py')
SAMPLES = 21


def emit(data):
    print(json.dumps(data, sort_keys=True), flush=True)


def slh_provider():
    enabled = set(oqs.get_enabled_sig_mechanisms())
    for name in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s'):
        if name in enabled:
            return name
    raise RuntimeError('Pure SLH-DSA-SHA2-128s provider unavailable')


def make_controls(provider):
    records = []
    for index in range(2):
        message = hashlib.sha256(b'Sitoshi/direct-SLH-control/v1' + bytes([index])).digest()
        with oqs.Signature(provider) as signer:
            key = bytes(signer.generate_keypair())
            signature = bytes(signer.sign(message))
        if (len(key), len(signature)) != (32, 7856):
            raise ValueError('Unexpected SHA2-128s field widths')
        records.append((message, signature, key))
    return records


def verify_pair(verifier, records):
    for message, signature, key in records:
        if not verifier.verify(message, signature, key):
            raise ValueError('Direct control signature failed verification')


def measure_pair(verifier, records, phase):
    verify_pair(verifier, records)
    elapsed = []
    cpu = []
    for _ in range(SAMPLES):
        start_wall = time.perf_counter_ns()
        start_cpu = time.thread_time_ns()
        verify_pair(verifier, records)
        cpu.append(time.thread_time_ns() - start_cpu)
        elapsed.append(time.perf_counter_ns() - start_wall)
    return {'phase': phase, 'samples': SAMPLES, 'checks_per_sample': len(records),
            'pair_wall_ns': elapsed, 'pair_thread_cpu_ns': cpu,
            'median_pair_wall_ms': statistics.median(elapsed) / 1e6,
            'median_pair_thread_cpu_ms': statistics.median(cpu) / 1e6}


def replay_prototype():
    source = ROOT / PROTOTYPE
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    emit({'phase': 'starting canonical STARK replay', 'source': str(PROTOTYPE),
          'source_sha256': digest, 'inherited_cpu_affinity': sorted(os.sched_getaffinity(0))})
    with tempfile.TemporaryDirectory(prefix='sitoshi-stark-cpu-') as directory:
        stage = Path(directory)
        target = stage / PROTOTYPE
        target.parent.mkdir(parents=True)
        (stage / 'benchmarks').mkdir()
        shutil.copyfile(source, target)
        env = os.environ.copy()
        paths = [str(ROOT), str(source.parent)]
        if env.get('PYTHONPATH'):
            paths.append(env['PYTHONPATH'])
        env['PYTHONPATH'] = os.pathsep.join(paths)
        env['PYTHONUNBUFFERED'] = '1'
        subprocess.run([sys.executable, '-B', str(target)], cwd=stage, env=env, check=True)
        # Some benchmark drivers print only a synopsis and write the measurements.
        # Preserve their native scalar field names and row indices in the turn log.
        for path in sorted((stage / 'benchmarks').glob('*.json')):
            report_measurements(json.loads(path.read_text()), path.name)
    return digest


def report_measurements(value, path):
    if isinstance(value, dict):
        for key, item in value.items():
            report_measurements(item, f'{path}.{key}')
    elif isinstance(value, list):
        for index, item in enumerate(value):
            if isinstance(item, (dict, list)):
                report_measurements(item, f'{path}[{index}]')
    elif isinstance(value, (int, float)) and not isinstance(value, bool):
        if any(word in path.lower() for word in ('input', 'proof', 'verif', 'weight')):
            emit({'prototype_field': path, 'value': value})


def main():
    allowed = os.sched_getaffinity(0)
    cpu = min(allowed)
    os.sched_setaffinity(0, {cpu})
    try:
        if os.sched_getaffinity(0) != {cpu}:
            raise RuntimeError('Single-CPU affinity did not take effect')
        provider = slh_provider()
        records = make_controls(provider)
        with oqs.Signature(provider) as verifier:
            for index, (_, signature, key) in enumerate(records):
                other_message = records[1 - index][0]
                if verifier.verify(other_message, signature, key):
                    raise ValueError('Direct control accepted the other input digest')
            first = measure_pair(verifier, records, 'before STARK replay')
            digest = replay_prototype()
            second = measure_pair(verifier, records, 'after STARK replay')
        emit({'result': 'PASS', 'scope': 'canonical driver exited successfully; direct SLH pair verified',
              'logical_cpu': cpu, 'machine': platform.machine(), 'python': platform.python_version(),
              'liboqs': oqs.oqs_version(), 'provider': provider, 'prototype_sha256': digest,
              'direct_signature_payload_bytes': sum(len(row[1]) for row in records),
              'direct_public_key_payload_bytes': sum(len(row[2]) for row in records),
              'direct_measurements': [first, second]})
    finally:
        os.sched_setaffinity(0, allowed)


if __name__ == '__main__':
    main()
