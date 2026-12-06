"""Measure completion time for the same valid PQ payment checks in four orders.

Linux RunPod benchmark. Each lane owns its keys, messages and signatures. A lane
changes only the order of its two contiguous algorithm groups. There is no
barrier at the group boundary. The native timestamps measure actual overlap.
"""
import ctypes as ct
import hashlib
import json
import os
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from pathlib import Path
import platform
from statistics import geometric_mean, median
import subprocess
import tempfile
import threading

import oqs


SUITES = ('ML-DSA-44', 'Falcon-padded-512')
COUNTS = (512, 256)  # per worker
ORDERS = ('MM', 'MF', 'FM', 'FF')  # first algorithm on workers 0 and 1
SEQUENCES = ((0, 1, 3, 2), (1, 2, 0, 3), (2, 3, 1, 0), (3, 0, 2, 1))
OUTPUT = Path(__file__).resolve().parents[2] / 'benchmarks/pq_smt_payment_queue_order.json'

KERNEL = r'''
#define _GNU_SOURCE
#include <stddef.h>
#include <stdint.h>
#include <time.h>

typedef int (*verify_fn)(const void *, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *);
typedef struct {
    const uint8_t *pk, *msg, *sig;
    size_t sig_len;
} job;
typedef struct {
    uint64_t start, split, end, cpu;
} sample;

static uint64_t stamp(clockid_t clock) {
    struct timespec t;
    if (clock_gettime(clock, &t) != 0) return 0;
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

int measure(verify_fn verify, const void *const *contexts, const job *ml, size_t nm,
            const job *falcon, size_t nf, unsigned first, sample *out) {
    const job *groups[2] = {ml, falcon};
    const size_t counts[2] = {nm, nf};
    if (first > 1 || !nm || !nf) return -1;
    uint64_t before = stamp(CLOCK_THREAD_CPUTIME_ID);
    out->start = stamp(CLOCK_MONOTONIC_RAW);
    for (unsigned phase = 0; phase < 2; ++phase) {
        unsigned a = first ^ phase;
        for (size_t i = 0; i < counts[a]; ++i) {
            const job *j = &groups[a][i];
            if (verify(contexts[a], j->msg, 32, j->sig, j->sig_len, j->pk) != 0)
                return 1 + (int)a;
        }
        if (phase == 0) out->split = stamp(CLOCK_MONOTONIC_RAW);
    }
    out->end = stamp(CLOCK_MONOTONIC_RAW);
    uint64_t after = stamp(CLOCK_THREAD_CPUTIME_ID);
    if (!before || after <= before || !out->start || out->start >= out->split ||
        out->split >= out->end) return -2;
    out->cpu = after - before;
    return 0;
}
'''


class Job(ct.Structure):
    _fields_ = [('pk', ct.c_char_p), ('msg', ct.c_char_p), ('sig', ct.c_char_p),
                ('sig_len', ct.c_size_t)]


class Sample(ct.Structure):
    _fields_ = [(name, ct.c_uint64) for name in ('start', 'split', 'end', 'cpu')]


def core_layout():
    allowed = sorted(os.sched_getaffinity(0))
    cores = {}
    for cpu in allowed:
        base = Path(f'/sys/devices/system/cpu/cpu{cpu}')
        package = int((base / 'topology/physical_package_id').read_text())
        core = int((base / 'topology/core_id').read_text())
        nodes = tuple(sorted(p.name for p in base.glob('node[0-9]*')))
        cores.setdefault((package, nodes, core), []).append(cpu)
    pairs = [(k, v[:2]) for k, v in sorted(cores.items()) if len(v) >= 2]
    for i, (ka, a) in enumerate(pairs):
        for kb, b in pairs[i + 1:]:
            if ka[:2] == kb[:2]:
                return allowed, [a, b], [ka, kb]
    raise RuntimeError('Need two accessible physical cores with SMT siblings on the same package and NUMA node')


def loaded_library():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(None, 5)
        if len(fields) == 6 and Path(fields[5]).name.startswith('liboqs.so'):
            paths.add(Path(fields[5]).resolve(strict=True))
    if len(paths) != 1:
        raise RuntimeError(f'Expected exactly one mapped liboqs shared library, found {paths}')
    path = paths.pop()
    lib = ct.CDLL(str(path))
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = ct.c_char_p
    return path, lib


def make_fixtures(lane, digest):
    groups = []
    for alg, count in enumerate(COUNTS):
        rows = (Job * count)()
        with ExitStack() as stack:
            signers = [stack.enter_context(oqs.Signature(SUITES[alg])) for _ in range(4)]
            keys = [s.generate_keypair() for s in signers]
            for i in range(count):
                msg = hashlib.sha256(f'Sitoshi/queue-order/v1/{lane}/{alg}/{i}'.encode()).digest()
                key = keys[i % len(keys)]
                sig = signers[i % len(keys)].sign(msg)
                if not signers[i % len(keys)].verify(msg, sig, key):
                    raise RuntimeError('Fresh signature failed stock verification')
                # Assign directly into the ctypes array so it retains the binary buffers.
                rows[i].pk, rows[i].msg, rows[i].sig, rows[i].sig_len = key, msg, sig, len(sig)
                for blob in (key, msg, sig):
                    digest.update(len(blob).to_bytes(4, 'little'))
                    digest.update(blob)
        groups.append(rows)
    return groups


def native_contexts(lib, cleanup):
    handles = []
    for name in SUITES:
        ptr = lib.OQS_SIG_new(name.encode())
        if not ptr:
            raise RuntimeError(f'Native verifier unavailable for {name}')
        cleanup.callback(lib.OQS_SIG_free, ptr)
        handles.append(ptr)
    return (ct.c_void_p * 2)(*handles)


def interval_overlap(a, b):
    return max(0, min(a[1], b[1]) - max(a[0], b[0]))


def trial(pool, kernel, verify, contexts, fixtures, cpus, order):
    barrier = threading.Barrier(2, timeout=15)

    def worker(lane):
        os.sched_setaffinity(0, {cpus[lane]})
        if os.sched_getaffinity(0) != {cpus[lane]}:
            raise RuntimeError('Worker affinity mismatch')
        ml, falcon = fixtures[lane]
        first = int(order[lane] == 'F')
        s = Sample()
        barrier.wait()
        rc = kernel.measure(verify, contexts[lane], ml, len(ml), falcon, len(falcon), first, ct.byref(s))
        if rc:
            raise RuntimeError(f'Native timed verifier returned {rc}')
        return {'cpu': cpus[lane], 'first': order[lane], 'start_ns': s.start,
                'split_ns': s.split, 'end_ns': s.end, 'thread_cpu_ns': s.cpu}

    workers = list(pool.map(worker, (0, 1)))
    a, b = workers
    common = interval_overlap((a['start_ns'], a['end_ns']), (b['start_ns'], b['end_ns']))
    if common <= 0:
        raise RuntimeError('The two worker intervals did not overlap')
    phases = []
    for w in workers:
        parts = [(w['start_ns'], w['split_ns']), (w['split_ns'], w['end_ns'])]
        phases.append(parts if w['first'] == 'M' else parts[::-1])
    same = sum(interval_overlap(x, y) for x, y in zip(*phases))
    if not 0 <= same <= common:
        raise RuntimeError('Invalid phase overlap accounting')
    wall = max(w['end_ns'] for w in workers) - min(w['start_ns'] for w in workers)
    return {'order': order, 'workers': workers, 'wall_ns': wall,
            'total_cpu_ns': sum(w['thread_cpu_ns'] for w in workers),
            'start_skew_ns': abs(a['start_ns'] - b['start_ns']),
            'concurrent_wall_ns': common, 'same_algorithm_wall_ns': same,
            'same_fraction_of_concurrent_wall': same / common}


def summarize(rows):
    results = {}
    for topology in ('siblings', 'separate_cores'):
        paired = []
        for r in range(8):
            arms = {x['order']: x for x in rows if x['topology'] == topology and x['round'] == r}
            if set(arms) != set(ORDERS):
                raise RuntimeError('Incomplete paired round')
            def ratio(field):
                opposite = geometric_mean(arms[k][field] for k in ('MF', 'FM'))
                same = geometric_mean(arms[k][field] for k in ('MM', 'FF'))
                return opposite / same
            paired.append({'round': r, 'wall_ratio': ratio('wall_ns'), 'cpu_ratio': ratio('total_cpu_ns')})
        by_order = {}
        for order in ORDERS:
            group = [x for x in rows if x['topology'] == topology and x['order'] == order]
            by_order[order] = {'median_queue_ms': median(x['wall_ns'] for x in group) / 1e6,
                               'median_thread_cpu_sum_ms': median(x['total_cpu_ns'] for x in group) / 1e6,
                               'median_same_fraction': median(x['same_fraction_of_concurrent_wall'] for x in group)}
        results[topology] = {'by_first_algorithms': by_order, 'paired_rounds': paired,
                             'median_opposite_over_same_wall': median(x['wall_ratio'] for x in paired),
                             'median_opposite_over_same_cpu': median(x['cpu_ratio'] for x in paired),
                             'opposite_faster_rounds': sum(x['wall_ratio'] < 1 for x in paired)}
    return results


def run():
    allowed, pairs, core_ids = core_layout()
    digest = hashlib.sha256()
    fixtures = [make_fixtures(lane, digest) for lane in range(2)]
    path, lib = loaded_library()
    verify = ct.cast(lib.OQS_SIG_verify, ct.c_void_p)
    compiler = subprocess.check_output(['cc', '--version'], text=True).splitlines()[0]
    rows = []
    with tempfile.TemporaryDirectory() as tmp, ExitStack() as cleanup:
        source = Path(tmp) / 'queue.c'
        binary = Path(tmp) / 'queue.so'
        source.write_text(KERNEL)
        subprocess.run(['cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-shared', '-fPIC',
                        str(source), '-o', str(binary)], check=True)
        kernel = ct.CDLL(str(binary))
        kernel.measure.argtypes = [ct.c_void_p, ct.POINTER(ct.c_void_p), ct.POINTER(Job), ct.c_size_t,
                                   ct.POINTER(Job), ct.c_size_t, ct.c_uint, ct.POINTER(Sample)]
        kernel.measure.restype = ct.c_int
        contexts = [native_contexts(lib, cleanup) for _ in range(2)]
        # Exercise native failure propagation for both suites with known-wrong messages.
        for alg in (0, 1):
            test = (Job * 1)()
            original = fixtures[0][alg]
            ct.memmove(test, original, ct.sizeof(Job))
            test[0].msg = b'\xff' * 32
            ml, falcon = fixtures[0]
            ml, falcon = (test, falcon) if alg == 0 else (ml, test)
            rc = kernel.measure(verify, contexts[0], ml, 1, falcon, 1, alg, ct.byref(Sample()))
            if rc != alg + 1:
                raise RuntimeError('Wrong-message control failed')
        with ThreadPoolExecutor(max_workers=2) as pool:
            for r in range(8):
                anchor, other = (pairs if r < 4 else pairs[::-1])
                layouts = [('siblings', list(anchor)), ('separate_cores', [anchor[0], other[0]])]
                for name, cpus in (layouts if r % 2 == 0 else layouts[::-1]):
                    if r % 2:
                        cpus.reverse()
                    if r % 4 == 0:
                        trial(pool, kernel, verify, contexts, fixtures, cpus, 'MF')
                        trial(pool, kernel, verify, contexts, fixtures, cpus, 'FM')
                    for ix in SEQUENCES[r % 4]:
                        row = trial(pool, kernel, verify, contexts, fixtures, cpus, ORDERS[ix])
                        rows.append(dict(row, topology=name, round=r))
    cpuinfo = Path('/proc/cpuinfo').read_text().splitlines()
    return {'status': 'PASS', 'schema': 1, 'host': {'kernel': platform.release(),
            'cpu_model': next((s.partition(':')[2].strip() for s in cpuinfo if s.startswith('model name')), platform.machine()),
            'allowed_cpus': allowed, 'physical_core_ids': core_ids, 'sibling_cpu_pairs': pairs,
            'compiler': compiler, 'liboqs_version': lib.OQS_version().decode(),
            'liboqs_sha256': hashlib.sha256(path.read_bytes()).hexdigest()},
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'fixture_sha256': digest.hexdigest(), 'checks_per_trial': dict(zip(SUITES, (2*n for n in COUNTS))),
            'rounds_per_topology': 8, 'negative_controls_passed': list(SUITES), 'rows': rows,
            'summary': summarize(rows), 'scope': 'Valid stock verifications on generated 32-byte digests. Wall time spans first worker start to last worker finish. Phase overlap is elapsed time and includes scheduler preemption. Timings exclude key generation, worker dispatch, Bitcoin parsing and sighash construction. Two physical cores on one host; no inference about a consensus charge.'}


def main():
    report = run()
    payload = (json.dumps(report, indent=2, allow_nan=False) + '\n').encode()
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=OUTPUT.parent, prefix='.pq_queue_', delete=False) as f:
        tmp = Path(f.name)
    try:
        tmp.write_bytes(payload)
        saved = json.loads(tmp.read_bytes())
        if len(saved['rows']) != 64 or saved['summary'] != summarize(saved['rows']):
            raise RuntimeError('Dataset replay failed')
        os.replace(tmp, OUTPUT)
    finally:
        tmp.unlink(missing_ok=True)
    compact = {k: {field: value for field, value in v.items() if field != 'paired_rounds'}
               for k, v in report['summary'].items()}
    print(json.dumps({'status': 'PASS', 'dataset': 'benchmarks/' + OUTPUT.name,
                      'sha256': hashlib.sha256(payload).hexdigest(), 'summary': compact}))


if __name__ == '__main__':
    main()
