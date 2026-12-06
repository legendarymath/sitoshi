"""Measure sensitivity of R6.21 CPU floors to the calling harness and key workload."""
import ctypes as ct
import hashlib
import importlib
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import tempfile
import time
from contextlib import ExitStack

import oqs


ALGORITHMS = ('ML-DSA-44', 'MAYO-2', 'Falcon-padded-512')
ANCHOR = ALGORITHMS[0]
KEYS = 64
PANELS = 16
REPEATS = 4
BLOCK_WU = 4_000_000
ANCHOR_CHECKS = 1024
DATASET = Path(__file__).resolve().parents[2] / 'benchmarks/compact_pq_paired_verify_floors.json'

# The worker calls the public OQS_SIG_verify ABI via the actual function address
# from the Python binding. A separate dlopen search could select a different build.
C_SOURCE = r'''
#include <stddef.h>
#include <stdint.h>

typedef struct OQS_SIG OQS_SIG;
typedef int (*verify_fn)(const OQS_SIG *, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *);
struct input {
    const uint8_t *message;
    const uint8_t *signature;
    const uint8_t *public_key;
    size_t signature_len;
};
size_t input_size(void) { return sizeof(struct input); }
size_t accepted(verify_fn verify, const OQS_SIG *algorithm,
                const struct input *rows, size_t count, size_t repeats) {
    size_t total = 0;
    for (size_t pass = 0; pass < repeats; ++pass) {
        for (size_t i = 0; i < count; ++i) {
            const struct input *row = &rows[i];
            total += verify(algorithm, row->message, 32, row->signature,
                            row->signature_len, row->public_key) == 0;
        }
    }
    return total;
}
'''


class Input(ct.Structure):
    _fields_ = [('message', ct.c_char_p), ('signature', ct.c_char_p),
                ('public_key', ct.c_char_p), ('signature_len', ct.c_size_t)]


def bound_library():
    module = importlib.import_module('oqs.oqs')
    candidates = [v for v in vars(module).values() if isinstance(v, ct.CDLL)]
    native = getattr(module, 'native', None)
    if callable(native):
        candidates.append(native())
    handles = {lib._handle: lib for lib in candidates
               if isinstance(lib, ct.CDLL) and hasattr(lib, 'OQS_SIG_verify')}
    if len(handles) != 1:
        raise RuntimeError('Could not identify one liboqs handle from the active Python binding')
    return next(iter(handles.values()))


def loaded_binary(address):
    # Identify the mapped object containing this function, even for versioned .so names.
    for line in Path('/proc/self/maps').read_text().splitlines():
        parts = line.split(maxsplit=5)
        lo, hi = (int(v, 16) for v in parts[0].split('-'))
        if lo <= address < hi and len(parts) == 6:
            path = Path(parts[5]).resolve(strict=True)
            return {'path': str(path), 'sha256': hashlib.sha256(path.read_bytes()).hexdigest()}
    raise RuntimeError('OQS_SIG_verify address absent from process mappings')


def make_worker(directory):
    source = directory / 'paired_verify.c'
    binary = directory / 'paired_verify.so'
    source.write_text(C_SOURCE)
    flags = ['-std=c11', '-O3', '-Wall', '-Wextra', '-Werror', '-fPIC', '-shared']
    subprocess.run(['cc', *flags, str(source), '-o', str(binary)], check=True)
    worker = ct.CDLL(str(binary))
    worker.input_size.restype = ct.c_size_t
    if worker.input_size() != ct.sizeof(Input):
        raise RuntimeError('C and ctypes input layouts disagree')
    worker.accepted.argtypes = [ct.c_void_p, ct.c_void_p, ct.POINTER(Input), ct.c_size_t, ct.c_size_t]
    worker.accepted.restype = ct.c_size_t
    return worker, flags


def make_corpus(name, messages):
    rows = []
    for msg in messages:
        with oqs.Signature(name) as signer:
            key = bytes(signer.generate_keypair())
            signature = bytes(signer.sign(msg))
        rows.append((msg, signature, key))
    if len({key for _, _, key in rows}) != len(rows):
        raise RuntimeError(f'{name} repeated a funding key')
    return rows


def corpus_id(rows):
    digest = hashlib.sha256()
    for row in rows:
        for value in row:
            digest.update(len(value).to_bytes(4, 'little'))
            digest.update(value)
    return digest.hexdigest()


def prepare(rows):
    array = (Input * len(rows))(*(Input(msg, sig, pk, len(sig)) for msg, sig, pk in rows))
    return rows, array


def count_python(verifier, rows, repeats):
    accepted = 0
    for _ in range(repeats):
        for msg, sig, pk in rows:
            accepted += verifier.verify(msg, sig, pk)
    return accepted


def run_case(case, workload, engine, repeats):
    rows, array = case['panels'][workload]
    if engine == 'python':
        return count_python(case['python'], rows, repeats)
    return case['worker'].accepted(case['address'], case['context'], array, len(rows), repeats)


def checked_count(case, workload, engine, repeats, expected):
    start = time.thread_time_ns()
    got = run_case(case, workload, engine, repeats)
    elapsed = time.thread_time_ns() - start
    if got != expected or elapsed <= 0:
        raise RuntimeError(f'{workload}/{engine}: accepted {got}, expected {expected}, elapsed {elapsed}')
    return elapsed


def ceildiv(numerator, denominator):
    return (numerator + denominator - 1) // denominator


def cpu_floor(anchor_ns, candidate_ns):
    # R6.21 modeled H, conservatively rounded down to whole checks.
    h = ANCHOR_CHECKS * anchor_ns // candidate_ns
    if h < 1:
        raise ValueError('Candidate exceeds an entire modeled anchor budget')
    return ceildiv(5 * BLOCK_WU, 6 * h)


def summarize(samples):
    output = {}
    for workload, algorithms in samples.items():
        output[workload] = {}
        for name, engines in algorithms.items():
            row = {}
            for engine, times in engines.items():
                anchor_times = algorithms[ANCHOR][engine]
                floors = [cpu_floor(a, b) for a, b in zip(anchor_times, times, strict=True)]
                row[engine] = {
                    'median_thread_ns_per_check': statistics.median(times) / (KEYS * REPEATS),
                    'paired_floor_wu_samples': floors,
                    'median_modeled_floor_wu': statistics.median(floors),
                }
            diffs = [p - c for p, c in zip(engines['python'], engines['native'], strict=True)]
            row['median_paired_python_minus_native_ns_per_check'] = statistics.median(diffs) / (KEYS * REPEATS)
            output[workload][name] = row
    return output


def main():
    if cpu_floor(1, 1) != 3256:
        raise RuntimeError('Anchor floor regression')
    allowed = sorted(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {allowed[0]})
    messages = [hashlib.sha256(b'Sitoshi/R621/paired-verify/v1' + i.to_bytes(4, 'little')).digest()
                for i in range(KEYS)]
    workloads = ('repeated_fixture', 'rotating_keys')
    engines = ('native', 'python')
    samples = {w: {a: {e: [] for e in engines} for a in ALGORITHMS} for w in workloads}
    corpus = {}
    order_rng = random.Random(6211330)
    permutation = list(range(KEYS))
    order_rng.shuffle(permutation)
    with tempfile.TemporaryDirectory() as temp, ExitStack() as stack:
        worker, flags = make_worker(Path(temp))
        lib = bound_library()
        address = ct.cast(lib.OQS_SIG_verify, ct.c_void_p).value
        binary = loaded_binary(address)
        # Private ctypes prototypes preserve the binding's own function declarations.
        new = ct.CFUNCTYPE(ct.c_void_p, ct.c_char_p)(('OQS_SIG_new', lib))
        free = ct.CFUNCTYPE(None, ct.c_void_p)(('OQS_SIG_free', lib))
        version = ct.CFUNCTYPE(ct.c_char_p)(('OQS_version', lib))().decode()
        cases = {}
        for name in ALGORITHMS:
            verifier = stack.enter_context(oqs.Signature(name))
            context = new(name.encode('ascii'))
            if not context:
                raise RuntimeError(f'OQS_SIG_new failed for {name}')
            stack.callback(free, context)
            rows = make_corpus(name, messages)
            rotated = [rows[i] for i in permutation]
            changed = [(bytes([m[0] ^ 1]) + m[1:], s, k) for m, s, k in rotated]
            case = {'python': verifier, 'worker': worker, 'context': context, 'address': address,
                    'panels': {'rotating_keys': prepare(rotated), 'repeated_fixture': prepare([rotated[0]] * KEYS),
                               'changed_payment': prepare(changed)}}
            for engine in engines:
                checked_count(case, 'changed_payment', engine, 1, 0)
                for workload in workloads:
                    checked_count(case, workload, engine, 1, KEYS)
            corpus[name] = {'fixture_sha256': corpus_id(rows), 'distinct_keys': len(rows),
                            'signature_bytes': sorted({len(s) for _, s, _ in rows}),
                            'public_key_bytes': sorted({len(k) for _, _, k in rows})}
            cases[name] = case
        for panel in range(PANELS):
            jobs = [(w, a) for w in workloads for a in ALGORITHMS]
            order_rng.shuffle(jobs)
            for workload, name in jobs:
                # Each pair is adjacent. Both engines go first equally often within each cell.
                order = engines if (panel + ALGORITHMS.index(name) + workloads.index(workload)) % 2 == 0 else engines[::-1]
                for engine in order:
                    elapsed = checked_count(cases[name], workload, engine, REPEATS, KEYS * REPEATS)
                    samples[workload][name][engine].append(elapsed)
    summary = summarize(samples)
    for workload in workloads:
        for engine in engines:
            if summary[workload][ANCHOR][engine]['paired_floor_wu_samples'] != [3256] * PANELS:
                raise RuntimeError('Unmatched anchor timing panels')
    cpu_info = Path('/proc/cpuinfo').read_text().splitlines()
    cpu_model = next((line.partition(':')[2].strip() for line in cpu_info if line.startswith('model name')), platform.machine())
    result = {'status': 'PASS', 'algorithm_anchor': ANCHOR, 'anchor_checks': ANCHOR_CHECKS,
              'cpu': allowed[0], 'cpu_model': cpu_model, 'machine': platform.machine(),
              'python': platform.python_version(), 'liboqs': version, 'loaded_library': binary,
              'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
              'compiler_flags': flags, 'panels': PANELS, 'checks_per_sample': KEYS * REPEATS,
              'rotating_fixture_order': permutation, 'corpus': corpus,
              'thread_ns_per_sample': samples, 'summary': summary,
              'scope': 'Valid 32-byte payment digests on one host. Both engines call stock liboqs. Native samples reuse prepared buffers. Python samples include binding and iteration costs. Floors are paired calibration results. Block validation, input weight and worst-case verification require separate evidence.'}
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, delete=False) as staging:
        staged = Path(staging.name)
        try:
            json.dump(result, staging, indent=2, allow_nan=False)
            staging.write('\n')
        except BaseException:
            staged.unlink(missing_ok=True)
            raise
    try:
        persisted = json.loads(staged.read_text())
        if persisted != result:
            raise RuntimeError('Dataset round-trip mismatch')
        os.replace(staged, DATASET)
    finally:
        staged.unlink(missing_ok=True)
    compact = {w: {a: {e: summary[w][a][e]['median_modeled_floor_wu'] for e in engines}
                   for a in ALGORITHMS} for w in workloads}
    print(json.dumps({'status': 'PASS', 'dataset': 'benchmarks/' + DATASET.name,
                      'liboqs_sha256': binary['sha256'], 'median_modeled_floor_wu': compact}))


if __name__ == '__main__':
    main()
