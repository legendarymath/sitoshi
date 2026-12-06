"""Compare two SIT-BIP-0002 charge anchors on matched stock liboqs sweeps.

Run with 'measure' to publish a checked dataset or 'replay' to check the archive.
Only the native verification loop is timed. Key generation, signing, binding
calls, sighash construction and consensus script execution are outside the timer.
"""
import argparse
import ctypes as ct
import hashlib
import itertools
import json
import math
import os
import platform
import random
import statistics
import subprocess
import tempfile
from contextlib import ExitStack
from fractions import Fraction
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'mayo2_native_sweep_charge_anchors.json'
MAYO = 'MAYO-2'
FALCON = 'Falcon-padded-512'
MLDSA = 'ML-DSA-44'
SCHEMES = (MAYO, FALCON, MLDSA)
ANCHORS = {FALCON: 1446, MLDSA: 3256}
KEY_COUNTS = (1, 6, 9, 32)
N = 32
ORDERS = tuple(itertools.permutations(SCHEMES))
FLAGS = ['-std=c99', '-O2', '-fPIC', '-shared']
C_SOURCE = r'''#define _POSIX_C_SOURCE 200809L
#include <stddef.h>
#include <stdint.h>
#include <time.h>

typedef int (*verify_fn)(const void *, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *);

int timed_sweep(verify_fn verify, const void *scheme, size_t count,
                const uint8_t *const *messages, const uint8_t *const *sigs,
                const uint8_t *const *keys, const size_t *lengths,
                uint64_t *elapsed_ns) {
    struct timespec start, end;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &start)) return -1;
    for (size_t i = 0; i < count; ++i) {
        if (verify(scheme, messages[i], 32, sigs[i], lengths[i], keys[i]) != 0)
            return 1;
    }
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &end)) return -1;
    int64_t delta = (int64_t)(end.tv_sec - start.tv_sec) * 1000000000LL
                  + (int64_t)end.tv_nsec - (int64_t)start.tv_nsec;
    if (delta <= 0) return -1;
    *elapsed_ns = (uint64_t)delta;
    return 0;
}
'''


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(k, i):
    return hashlib.sha256(b'Sitoshi/MAYO2/native-sweep/v1\x00' + bytes([k, i])).digest()


def order_schedule(k):
    rng = random.Random(1927 + k)
    schedule = []
    for _ in range(3):
        block = list(ORDERS)
        rng.shuffle(block)
        schedule.extend([list(order) for order in block])
    return schedule


def make_fixtures():
    fixtures = {}
    for name in SCHEMES:
        public_keys = []
        signatures = {str(k): [None] * N for k in KEY_COUNTS}
        for key_index in range(N):
            with oqs.Signature(name) as signer:
                public_keys.append(signer.generate_keypair().hex())
                for k in KEY_COUNTS:
                    if key_index < k:
                        for i in range(key_index, N, k):
                            signatures[str(k)][i] = signer.sign(digest(k, i)).hex()
        fixtures[name] = {'public_keys_hex': public_keys, 'signatures_hex': signatures}
    return fixtures


def panel_data(fixtures, name, k):
    fixture = fixtures[name]
    keys = [bytes.fromhex(item) for item in fixture['public_keys_hex']]
    sigs = [bytes.fromhex(item) for item in fixture['signatures_hex'][str(k)]]
    require(len(keys) == len(set(keys)) == N and len(sigs) == N, 'fixture dimensions')
    return [digest(k, i) for i in range(N)], sigs, [keys[i % k] for i in range(N)]


def check_fixtures(fixtures):
    require(set(fixtures) == set(SCHEMES), 'fixture scheme list')
    sizes = {}
    for name in SCHEMES:
        lengths = set()
        with oqs.Signature(name) as verifier:
            for k in KEY_COUNTS:
                messages, sigs, keys = panel_data(fixtures, name, k)
                for msg, sig, key in zip(messages, sigs, keys):
                    require(len(key) == verifier.details['length_public_key'], 'public key length')
                    require(0 < len(sig) <= verifier.details['length_signature'], 'signature length')
                    require(verifier.verify(msg, sig, key), f'fixture verification failed for {name}/{k}')
                    lengths.add(len(sig))
                require(not verifier.verify(messages[1], sigs[0], keys[0]), 'digest substitution accepted')
                if k > 1:
                    require(not verifier.verify(messages[0], sigs[0], keys[1]), 'key substitution accepted')
        require(len(lengths) == 1, f'variable signature width for {name}')
        sizes[name] = lengths.pop()
    return sizes


def loaded_library():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        parts = line.split(maxsplit=5)
        if len(parts) == 6 and parts[5].startswith('/'):
            path = Path(parts[5])
            if path.name == 'liboqs.so' or path.name.startswith('liboqs.so.'):
                paths.add(path.resolve())
    require(len(paths) == 1, f'expected one mapped liboqs shared object, found {paths}')
    path = paths.pop()
    lib = ct.CDLL(str(path))
    lib.OQS_version.restype = ct.c_char_p
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    return lib, path


def buffers(messages, sigs, keys):
    pointers = ct.c_char_p * N
    sizes = ct.c_size_t * N
    return pointers(*messages), pointers(*sigs), pointers(*keys), sizes(*map(len, sigs))


def run_panel(timed, verify, handles, fixtures, k):
    work = {}
    elapsed = ct.c_uint64()
    for name in SCHEMES:
        messages, sigs, keys = panel_data(fixtures, name, k)
        work[name] = buffers(messages, sigs, keys)
        bad = buffers([messages[1], *messages[1:]], sigs, keys)
        require(timed(verify, handles[name], N, *bad, ct.byref(elapsed)) == 1, 'native negative control')
        for _ in range(2):
            require(timed(verify, handles[name], N, *work[name], ct.byref(elapsed)) == 0, 'warmup failed')
    rows = []
    for order in order_schedule(k):
        times = {}
        for name in order:
            require(timed(verify, handles[name], N, *work[name], ct.byref(elapsed)) == 0, 'timed verification failed')
            times[name] = elapsed.value
        rows.append({'order': order, 'sweep_cpu_ns': times})
    return rows


def measure():
    allowed = sorted(os.sched_getaffinity(0))
    cpu = allowed[0]
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
    fixtures = make_fixtures()
    check_fixtures(fixtures)
    lib, path = loaded_library()
    with tempfile.TemporaryDirectory() as tmp, ExitStack() as stack:
        source = Path(tmp) / 'time_sweep.c'
        binary = Path(tmp) / 'time_sweep.so'
        source.write_text(C_SOURCE)
        subprocess.run(['cc', *FLAGS, str(source), '-o', str(binary)], check=True)
        shim = ct.CDLL(str(binary))
        timed = shim.timed_sweep
        ptrs = ct.POINTER(ct.c_char_p)
        timed.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_size_t, ptrs, ptrs, ptrs,
                          ct.POINTER(ct.c_size_t), ct.POINTER(ct.c_uint64)]
        timed.restype = ct.c_int
        verify = ct.cast(lib.OQS_SIG_verify, ct.c_void_p)
        handles = {}
        for name in SCHEMES:
            handles[name] = lib.OQS_SIG_new(name.encode('ascii'))
            require(handles[name], f'missing liboqs scheme {name}')
            stack.callback(lib.OQS_SIG_free, handles[name])
        rows = {str(k): run_panel(timed, verify, handles, fixtures, k) for k in KEY_COUNTS}
    model = next((line.partition(':')[2].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), platform.machine())
    return {'schema': 'sitoshi.mayo2.native-sweep-anchors.v1', 'inputs': N,
            'description': 'Warm stock verification of synthetic 32-byte payment digests. Round-robin assignment i modulo key count. One native call per signature. Each reported charge scales one existing anchor by a paired time ratio. No full-block calibration or Bitcoin Core execution.',
            'anchors_wu': ANCHORS, 'cpu': cpu, 'allowed_cpus_before_pinning': allowed,
            'cpu_model': model, 'machine': platform.machine(), 'kernel': platform.release(),
            'timer': 'CLOCK_THREAD_CPUTIME_ID', 'liboqs': lib.OQS_version().decode(),
            'liboqs_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
            'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
            'compiler_flags': FLAGS, 'shim_sha256': hashlib.sha256(C_SOURCE.encode()).hexdigest(),
            'fixtures': fixtures, 'rounds': rows}


def signature_field(size):
    require(0 < size <= 65535, 'signature exceeds supported CompactSize range')
    return size + (1 if size < 253 else 3)


def summarize(data, sizes):
    require(data['schema'] == 'sitoshi.mayo2.native-sweep-anchors.v1', 'archive schema')
    require(data['inputs'] == N and data['anchors_wu'] == ANCHORS, 'anchor metadata')
    require(set(data['rounds']) == set(map(str, KEY_COUNTS)), 'panel list')
    fields = {name: signature_field(size) for name, size in sizes.items()}
    equal_premium = ANCHORS[FALCON] - fields[FALCON] + fields[MAYO]
    result = {}
    for k in KEY_COUNTS:
        rows = data['rounds'][str(k)]
        require([r['order'] for r in rows] == order_schedule(k), 'round order or count')
        times = [r['sweep_cpu_ns'] for r in rows]
        for sample in times:
            require(set(sample) == set(SCHEMES), 'missing timing')
            require(all(type(t) is int and t > 0 for t in sample.values()), 'invalid timing')
        comparisons = {}
        for anchor, charge in ANCHORS.items():
            ratios = [Fraction(row[MAYO], row[anchor]) for row in times]
            floors = [math.ceil(charge * r) for r in ratios]
            comparisons[anchor] = {'median_mayo_over_anchor_cpu': float(statistics.median(ratios)),
                                   'ceil_of_median_scaled_wu': math.ceil(charge * statistics.median(ratios)),
                                   'observed_round_range_wu': [min(floors), max(floors)],
                                   'rounds_at_or_below_equal_premium': sum(f <= equal_premium for f in floors)}
        result[str(k)] = {'median_sweep_cpu_ns': {s: statistics.median(t[s] for t in times) for s in SCHEMES},
                          'anchors': comparisons,
                          'rounds_with_anchors_on_opposite_sides': sum((ANCHORS[FALCON] * t[MAYO] <= equal_premium * t[FALCON]) != (ANCHORS[MLDSA] * t[MAYO] <= equal_premium * t[MLDSA]) for t in times)}
    return {'signature_field_bytes': fields, 'mayo_charge_equal_to_falcon_premium_over_signature_field_wu': equal_premium, 'panels': result}


def replay(path):
    data = json.loads(path.read_text())
    sizes = check_fixtures(data['fixtures'])
    summary = summarize(data, sizes)
    require(data['summary'] == summary, 'raw data and archived summary disagree')
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('measure', 'replay'))
    action = parser.parse_args().action
    if action == 'measure':
        data = measure()
        data['summary'] = summarize(data, check_fixtures(data['fixtures']))
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=DATA.parent) as tmp:
            candidate = Path(tmp) / DATA.name
            candidate.write_text(json.dumps(data, sort_keys=True, separators=(',', ':')) + '\n')
            summary = replay(candidate)
            os.replace(candidate, DATA)
    else:
        summary = replay(DATA)
    print(json.dumps({'status': 'PASS', 'action': action, 'dataset': str(DATA.relative_to(ROOT)),
                      'sha256': hashlib.sha256(DATA.read_bytes()).hexdigest(), 'summary': summary}, sort_keys=True))


if __name__ == '__main__':
    main()
