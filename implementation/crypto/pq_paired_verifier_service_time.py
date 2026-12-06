"""Measure the time to finish two fixed native verification queues on Linux.

Each concurrent observation has a sequential control on the same two logical
CPUs with the same keys, signatures and operation order. No consensus price or
block-work denominator enters the timing. Print raw paired observations before
summarizing so a council reviewer can recompute every ratio.
"""
import concurrent.futures
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import shlex
import shutil
import statistics
import subprocess
import tempfile
import threading


NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <oqs/oqs.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define KEYS 16
struct queue {
    OQS_SIG *algorithm;
    uint8_t *public_keys, *signatures;
    size_t lengths[KEYS];
    uint8_t messages[KEYS][32];
};
struct timing { uint64_t start, finish, cpu; };

void drop_queue(struct queue *q) {
    if (!q) return;
    OQS_SIG_free(q->algorithm);
    free(q->public_keys);
    free(q->signatures);
    free(q);
}

struct queue *make_queue(const char *name, const uint8_t *messages) {
    struct queue *q = calloc(1, sizeof(*q));
    if (!q) return NULL;
    OQS_SIG *a = OQS_SIG_new(name);
    q->algorithm = a;
    if (!a) { drop_queue(q); return NULL; }
    q->public_keys = calloc(KEYS, a->length_public_key);
    q->signatures = calloc(KEYS, a->length_signature);
    uint8_t *sk = calloc(1, a->length_secret_key);
    int ok = q->public_keys && q->signatures && sk;
    memcpy(q->messages, messages, sizeof(q->messages));
    for (unsigned i = 0; ok && i < KEYS; ++i) {
        uint8_t *pk = q->public_keys + i * a->length_public_key;
        uint8_t *sig = q->signatures + i * a->length_signature;
        uint8_t *msg = q->messages[i];
        ok = OQS_SIG_keypair(a, pk, sk) == OQS_SUCCESS &&
             OQS_SIG_sign(a, sig, &q->lengths[i], msg, 32, sk) == OQS_SUCCESS &&
             q->lengths[i] <= a->length_signature &&
             OQS_SIG_verify(a, msg, 32, sig, q->lengths[i], pk) == OQS_SUCCESS;
        if (ok) {
            msg[0] ^= 1;
            ok = OQS_SIG_verify(a, msg, 32, sig, q->lengths[i], pk) != OQS_SUCCESS;
            msg[0] ^= 1;
        }
    }
    if (sk) OQS_MEM_secure_free(sk, a->length_secret_key);
    if (!ok) { drop_queue(q); return NULL; }
    return q;
}

static uint64_t clock_ns(clockid_t id) {
    struct timespec ts;
    if (clock_gettime(id, &ts) != 0) return 0;
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + ts.tv_nsec;
}

int run_queue(const struct queue *q, unsigned cycles, struct timing *t) {
    const OQS_SIG *a = q->algorithm;
    t->start = clock_ns(CLOCK_MONOTONIC);
    uint64_t begin_cpu = clock_ns(CLOCK_THREAD_CPUTIME_ID);
    for (unsigned j = 0; j < cycles; ++j) {
        for (unsigned i = 0; i < KEYS; ++i) {
            const uint8_t *pk = q->public_keys + i * a->length_public_key;
            const uint8_t *sig = q->signatures + i * a->length_signature;
            if (OQS_SIG_verify(a, q->messages[i], 32, sig, q->lengths[i], pk) != OQS_SUCCESS) return 0;
        }
    }
    uint64_t end_cpu = clock_ns(CLOCK_THREAD_CPUTIME_ID);
    t->finish = clock_ns(CLOCK_MONOTONIC);
    if (!t->start || !begin_cpu || t->finish <= t->start || end_cpu <= begin_cpu) return 0;
    t->cpu = end_cpu - begin_cpu;
    return 1;
}
'''


class Timing(ct.Structure):
    _fields_ = [(name, ct.c_uint64) for name in ('start', 'finish', 'cpu')]


def emit(value):
    print(json.dumps(value, sort_keys=True), flush=True)


def build(tmp):
    source = tmp / 'service.c'
    binary = tmp / 'service.so'
    source.write_text(NATIVE, encoding='utf-8')
    flags = ['-loqs']
    if shutil.which('pkg-config'):
        query = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'], capture_output=True, text=True)
        if query.returncode == 0:
            flags = shlex.split(query.stdout)
    subprocess.run(['cc', '-std=c11', '-O2', '-fPIC', '-shared', str(source), '-o', str(binary), *flags], check=True)
    lib = ct.CDLL(str(binary))
    lib.make_queue.argtypes = [ct.c_char_p, ct.c_char_p]
    lib.make_queue.restype = ct.c_void_p
    lib.drop_queue.argtypes = [ct.c_void_p]
    lib.drop_queue.restype = None
    lib.run_queue.argtypes = [ct.c_void_p, ct.c_uint, ct.POINTER(Timing)]
    lib.run_queue.restype = ct.c_int
    return lib


def placements():
    cores = {}
    for cpu in sorted(os.sched_getaffinity(0)):
        topo = Path(f'/sys/devices/system/cpu/cpu{cpu}/topology')
        key = tuple(int((topo / f).read_text()) for f in ('physical_package_id', 'core_id'))
        cores.setdefault(key, []).append(cpu)
    for key, threads in cores.items():
        if len(threads) >= 2:
            for other, cpus in cores.items():
                if other != key and other[0] == key[0]:
                    return {'sibling': (threads[0], threads[1]), 'separate_core': (threads[0], cpus[0])}
    raise RuntimeError('Need an allowed SMT pair and another physical core on its socket')


def worker(lib, queue, cpu, cycles, gate):
    os.sched_setaffinity(0, {cpu})
    if os.sched_getaffinity(0) != {cpu}:
        raise RuntimeError(f'Affinity check failed for CPU {cpu}')
    if gate is not None:
        gate.wait(timeout=15)
    t = Timing()
    if not lib.run_queue(queue, cycles, ct.byref(t)):
        raise RuntimeError('Native verification or clock check failed')
    return {'start_ns': t.start, 'finish_ns': t.finish, 'thread_cpu_ns': t.cpu}


def measure(pool, lib, queues, cpus, cycles, parallel, order):
    gate = threading.Barrier(2) if parallel else None
    pending = {}
    rows = [None, None]
    for i in order:
        future = pool.submit(worker, lib, queues[i], cpus[i], cycles, gate)
        if parallel:
            pending[i] = future
        else:
            rows[i] = future.result()
    for i, future in pending.items():
        rows[i] = future.result()
    return rows


def duration(row):
    return row['finish_ns'] - row['start_ns']


def compare(serial, dual):
    serial_service = sum(map(duration, serial))
    dual_span = max(r['finish_ns'] for r in dual) - min(r['start_ns'] for r in dual)
    overlap = max(0, min(r['finish_ns'] for r in dual) - max(r['start_ns'] for r in dual))
    return {
        'two_queue_throughput_vs_serial': serial_service / dual_span,
        'combined_thread_cpu_vs_serial': sum(r['thread_cpu_ns'] for r in dual) / sum(r['thread_cpu_ns'] for r in serial),
        'queue_a_latency_vs_solo': duration(dual[0]) / duration(serial[0]),
        'queue_b_latency_vs_solo': duration(dual[1]) / duration(serial[1]),
        'overlap_fraction_of_shorter_queue': overlap / min(map(duration, dual)),
    }


def lib_identity():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and Path(fields[5]).name.startswith('liboqs.so'):
            paths.add(Path(fields[5]).resolve())
    return {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(paths) if p.is_file()}


def main():
    pairs = placements()
    rng = random.Random(2129)
    schemes = [(['Falcon-padded-512'], 64), (['ML-DSA-44'], 128), (['SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s'], 8)]
    with tempfile.TemporaryDirectory() as directory, concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        lib = build(Path(directory))
        emit({'placements': pairs, 'machine': platform.machine(), 'kernel': platform.release(), 'liboqs_files': lib_identity(), 'keys_per_queue': 16, 'paired_rounds': 8})
        for names, cycles in schemes:
            queues = []
            try:
                inputs = [b''.join(hashlib.sha256(f'Sitoshi-service/{names[0]}/{lane}/{i}'.encode()).digest() for i in range(16)) for lane in range(2)]
                for name in names:
                    first = lib.make_queue(name.encode(), inputs[0])
                    if first:
                        break
                else:
                    raise RuntimeError(f'No verified fixture for {names}')
                queues.append(first)
                second = lib.make_queue(name.encode(), inputs[1])
                if not second:
                    raise RuntimeError(f'Second fixture or negative control failed for {name}')
                queues.append(second)
                observations = {placement: [] for placement in pairs}
                for cpus in pairs.values():
                    measure(pool, lib, queues, cpus, 2, True, [0, 1])
                for round_no in range(8):
                    layouts = list(pairs)
                    rng.shuffle(layouts)
                    for layout in layouts:
                        cpus = pairs[layout]
                        order = [round_no % 2, 1 - round_no % 2]
                        dual_first = (round_no + int(layout == 'sibling')) % 2 == 0
                        samples = {}
                        for parallel in (dual_first, not dual_first):
                            samples[parallel] = measure(pool, lib, queues, cpus, cycles, parallel, order)
                        metrics = compare(samples[False], samples[True])
                        observations[layout].append(metrics)
                        emit({'scheme': name, 'placement': layout, 'round': round_no, 'checks_per_queue': cycles * 16, 'dual_first': dual_first, 'serial': samples[False], 'concurrent': samples[True], 'ratios': metrics})
                for layout, rows in observations.items():
                    medians = {key: statistics.median(r[key] for r in rows) for key in rows[0]}
                    emit({'scheme': name, 'placement': layout, 'paired_medians': medians, 'min_overlap_fraction': min(r['overlap_fraction_of_shorter_queue'] for r in rows), 'rounds_both_queues_slower_but_batch_faster': sum(min(r['queue_a_latency_vs_solo'], r['queue_b_latency_vs_solo']) > 1 and r['two_queue_throughput_vs_serial'] > 1 for r in rows)})
            finally:
                for queue in queues:
                    lib.drop_queue(queue)
    emit({'execution': 'PASS', 'scope': 'Fresh keys, rotating warm fixtures, two useful queues on one socket. Sequential service excludes dispatch gaps. Concurrent service spans first start to last finish. External host load is uncontrolled. These timings do not establish a consensus block ceiling.'})


if __name__ == '__main__':
    main()
