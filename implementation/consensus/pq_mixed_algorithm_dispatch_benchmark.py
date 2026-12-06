"""Measure how signature dispatch order affects valid, warm liboqs verification."""

import ctypes as ct
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import tempfile

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'pq_mixed_algorithm_dispatch.json'
SEED = 0x53495403
MODES = ('grouped', 'striped', 'shuffled', 'grouped_repeat')
FLOORS = {'ml': 3256, 'falcon': 1446, 'slh': 6721}
# Allocate an equal nominal floor budget to each algorithm before rounding.
COUNTS = {key: 150000 // floor for key, floor in FLOORS.items()}
COUNTS['mayo'] = COUNTS['falcon']
PANELS = {'r68_algorithms': ('ml', 'falcon', 'slh'),
          'mayo_substitution': ('ml', 'mayo', 'slh')}
NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <stddef.h>
#include <stdint.h>
#include <time.h>

typedef int (*verify_fn)(const void *, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *);
typedef struct {
    const void *algorithm;
    const uint8_t *message;
    size_t message_len;
    const uint8_t *signature;
    size_t signature_len;
    const uint8_t *public_key;
} Row;

size_t row_size(void) { return sizeof(Row); }

int run_batch(verify_fn verify, const Row *rows, const uint32_t *order,
              size_t count, uint64_t *cpu_ns) {
    struct timespec start, end;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &start)) return -1;
    for (size_t j = 0; j < count; ++j) {
        const Row *r = &rows[order[j]];
        if (verify(r->algorithm, r->message, r->message_len,
                   r->signature, r->signature_len, r->public_key) != 0) return 1;
    }
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &end)) return -1;
    *cpu_ns = (uint64_t)((int64_t)(end.tv_sec - start.tv_sec) * 1000000000LL
                         + end.tv_nsec - start.tv_nsec);
    return 0;
}
'''


class Row(ct.Structure):
    _fields_ = [('algorithm', ct.c_void_p), ('message', ct.c_char_p),
                ('message_len', ct.c_size_t), ('signature', ct.c_char_p),
                ('signature_len', ct.c_size_t), ('public_key', ct.c_char_p)]


def pick_algorithms():
    def normal(name):
        return ''.join(c for c in name.lower() if c.isalnum())

    enabled = {normal(n): n for n in oqs.get_enabled_sig_mechanisms()}
    options = {'ml': ['mldsa44'], 'falcon': ['falconpadded512'],
               'slh': ['slhdsapuresha2128s', 'slhdsasha2128s'], 'mayo': ['mayo1']}
    result = {}
    for key, aliases in options.items():
        matches = [enabled[a] for a in aliases if a in enabled]
        if not matches:
            raise RuntimeError(f'Missing requested liboqs mechanism: {key}')
        result[key] = matches[0]
    return result


def loaded_oqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and Path(fields[5]).name.split('.so')[0] == 'liboqs':
            paths.add(str(Path(fields[5]).resolve(strict=True)))
    if len(paths) != 1:
        raise RuntimeError(f'Expected one mapped liboqs shared library, found {paths}')
    path = paths.pop()
    lib = ct.CDLL(path)
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = ct.c_char_p
    return path, lib


def make_driver(directory):
    src = Path(directory) / 'dispatch.c'
    so = Path(directory) / 'dispatch.so'
    src.write_text(NATIVE, encoding='ascii')
    subprocess.run(['cc', '-O3', '-std=c11', '-Wall', '-Wextra', '-Werror',
                    '-fPIC', '-shared', str(src), '-o', str(so)], check=True)
    driver = ct.CDLL(str(so))
    driver.row_size.restype = ct.c_size_t
    if driver.row_size() != ct.sizeof(Row):
        raise RuntimeError('Native row layout differs from ctypes layout')
    driver.run_batch.argtypes = [ct.c_void_p, ct.POINTER(Row), ct.POINTER(ct.c_uint32),
                                 ct.c_size_t, ct.POINTER(ct.c_uint64)]
    driver.run_batch.restype = ct.c_int
    return driver


def message_for(key, i):
    role = 'candidate' if key in ('falcon', 'mayo') else key
    return hashlib.sha256(b'Sitoshi/dispatch/v1/' + role.encode() + i.to_bytes(4, 'big')).digest()


def make_corpus(names, handles):
    rows, ids, sizes = [], {}, {}
    corpus_hash = hashlib.sha256()
    for key, name in names.items():
        signed = [None] * COUNTS[key]
        for owner in range(8):
            with oqs.Signature(name) as signer:
                pk = bytes(signer.generate_keypair())
                for i in range(owner, len(signed), 8):
                    message = message_for(key, i)
                    signature = bytes(signer.sign(message))
                    if not signer.verify(message, signature, pk):
                        raise RuntimeError(f'Signing fixture failed for {key}/{i}')
                    signed[i] = (message, signature, pk)
        ids[key] = []
        sizes[key] = {'public_key_bytes': sorted({len(pk) for _, _, pk in signed}),
                      'signature_bytes': sorted({len(sig) for _, sig, _ in signed})}
        for message, signature, pk in signed:
            for field in (name.encode(), message, signature, pk):
                corpus_hash.update(len(field).to_bytes(4, 'big'))
                corpus_hash.update(field)
            ids[key].append(len(rows))
            rows.append(Row(handles[key], message, len(message), signature, len(signature), pk))
    return (Row * len(rows))(*rows), ids, sizes, corpus_hash.hexdigest()


def schedule(keys, ids, trial):
    # The two panels get the same role schedule, including the Falcon/MAYO slot.
    perm = list(itertools.permutations(keys))[trial % 6]
    grouped = [k for k in perm for _ in ids[k]]
    striped = [k for i in range(max(len(ids[k]) for k in keys)) for k in perm if i < len(ids[k])]
    shuffled = grouped.copy()
    random.Random(SEED + trial).shuffle(shuffled)
    orders = {}
    for mode, tags in zip(MODES, (grouped, striped, shuffled, grouped)):
        queues = {k: iter(ids[k]) for k in keys}
        indices = [next(queues[k]) for k in tags]
        for k in keys:
            if [i for i, tag in zip(indices, tags) if tag == k] != ids[k]:
                raise RuntimeError('Changed membership or within-algorithm order')
        orders[mode] = ((ct.c_uint32 * len(indices))(*indices),
                        sum(a != b for a, b in zip(tags, tags[1:])))
    return orders


def measure(driver, verify, rows, order):
    elapsed = ct.c_uint64()
    status = driver.run_batch(verify, rows, order, len(order), ct.byref(elapsed))
    if status or not elapsed.value:
        raise RuntimeError(f'Native verification or clock failed: {status}')
    return elapsed.value


def experiment(driver, lib, names, handles):
    rows, ids, sizes, digest = make_corpus(names, handles)
    verify = ct.cast(lib.OQS_SIG_verify, ct.c_void_p)
    zero = (ct.c_uint32 * 1)(0)
    for key in names:
        r = rows[ids[key][0]]
        # c_char_p field reads stop at NUL. Rebuild the full fixture digest by index.
        original = message_for(key, 0)
        changed = bytes([original[0] ^ 1]) + original[1:]
        bad = Row.from_buffer_copy(r)
        bad.message = changed
        result = driver.run_batch(verify, ct.byref(bad), zero, 1, ct.byref(ct.c_uint64()))
        if result != 1:
            raise RuntimeError(f'Wrong-message control failed for {key}')
    for keys in PANELS.values():
        for order, _ in schedule(keys, ids, 0).values():
            measure(driver, verify, rows, order)
    mode_orders = list(itertools.permutations(MODES))
    random.Random(SEED).shuffle(mode_orders)
    records = {p: [] for p in PANELS}
    for trial, execution in enumerate(mode_orders):
        panel_order = list(PANELS) if trial % 2 == 0 else list(reversed(PANELS))
        for panel in panel_order:
            orders = schedule(PANELS[panel], ids, trial)
            times = {mode: measure(driver, verify, rows, orders[mode][0]) for mode in execution}
            records[panel].append({'trial': trial, 'execution': execution, 'cpu_ns': times,
                                   'switches': {k: v[1] for k, v in orders.items()}})
    summary = {}
    for panel, trials in records.items():
        ratios = {}
        for mode in ('striped', 'shuffled', 'grouped_repeat'):
            values = []
            for t in trials:
                ns = t['cpu_ns']
                base = ns['grouped'] if mode == 'grouped_repeat' else (ns['grouped'] + ns['grouped_repeat']) / 2
                values.append(ns[mode] / base)
            ratios[mode] = {'median': statistics.median(values), 'minimum': min(values),
                            'maximum': max(values), 'above_one': sum(v > 1 for v in values)}
        summary[panel] = {'median_batch_cpu_ns': {m: statistics.median(t['cpu_ns'][m] for t in trials) for m in MODES},
                          'paired_ratios': ratios}
    return {'corpus_sha256': digest, 'observed_sizes': sizes, 'trials': records, 'summary': summary}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    names = pick_algorithms()
    path, lib = loaded_oqs()
    handles = {}
    try:
        for key, name in names.items():
            handles[key] = lib.OQS_SIG_new(name.encode())
            if not handles[key]:
                raise RuntimeError(f'OQS_SIG_new failed for {name}')
        with tempfile.TemporaryDirectory() as tmp:
            result = experiment(make_driver(tmp), lib, names, handles)
    finally:
        for handle in handles.values():
            if handle:
                lib.OQS_SIG_free(handle)
    cpu_model = next((line.split(':', 1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines()
                      if line.startswith('model name') and ':' in line), platform.machine())
    result.update({'status': 'PASS', 'mechanisms': names, 'counts': COUNTS, 'panels': PANELS,
                   'r68_reference_floor_wu': FLOORS,
                   'r68_sum_of_reference_floors_wu': sum(FLOORS[k] * COUNTS[k] for k in FLOORS),
                   'keys_per_algorithm': 8, 'seed_for_scheduling': SEED, 'pinned_cpu': cpu,
                   'cpu_model': cpu_model, 'platform': platform.platform(), 'python': platform.python_version(),
                   'cc': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
                   'liboqs_version': lib.OQS_version().decode(), 'liboqs_sha256': hashlib.sha256(Path(path).read_bytes()).hexdigest(),
                   'driver_sha256': hashlib.sha256(NATIVE.encode('ascii')).hexdigest(),
                   'scope': 'Warm single-thread native verification of signed 32-byte fixtures. Order changes code and data locality together. R6.8 floors set sample counts only. MAYO has no assigned debit. Transaction parsing, sighash, block weight and IBD wall time are outside the timer. Ratios compare striped and shuffled to the mean of both grouped controls per trial; repeat compares grouped_repeat directly to grouped.'})
    data = (json.dumps(result, indent=2, sort_keys=True) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, prefix='.dispatch-', delete=False) as f:
        temp_path = Path(f.name)
        try:
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            f.close()
            temp_path.unlink(missing_ok=True)
            raise
    try:
        os.replace(temp_path, DATASET)
    finally:
        temp_path.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)),
                      'sha256': hashlib.sha256(data).hexdigest(), 'summary': result['summary']}))


if __name__ == '__main__':
    main()
