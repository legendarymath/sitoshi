"""Measure the order sensitivity of native SIT-BIP-0002 signature checks.

Each pair changes only the verification order. The two key-reuse panels use
independently generated stock keys and signatures. Messages are synthetic
32-byte payment digests. Script execution, wire decoding, sighash computation
and FE-1 key reconstruction are outside the timer. The schedule is a benchmark
input and does not prescribe a script execution order.
"""
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import shlex
import statistics
import subprocess
import tempfile

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'pq_mixed_verify_schedule.json'
ALGS = ('Falcon-padded-512', 'ML-DSA-44')
N = 512
SEED = 204203
LABELS = ('group_fm', 'group_mf', 'alternate_fm', 'alternate_mf', 'shuffle_a', 'shuffle_b')
U8 = ct.c_uint8
BytesPtr = ct.POINTER(U8)
Verify = ct.CFUNCTYPE(ct.c_int, ct.c_void_p, BytesPtr, ct.c_size_t, BytesPtr, ct.c_size_t, BytesPtr)


class Record(ct.Structure):
    _fields_ = [('msg', BytesPtr), ('sig', BytesPtr), ('pk', BytesPtr),
                ('sig_len', ct.c_size_t), ('alg', ct.c_uint32)]


NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stddef.h>
#include <time.h>

typedef struct OQS_SIG OQS_SIG;
typedef int (*verify_fn)(const OQS_SIG *, const uint8_t *, size_t,
                         const uint8_t *, size_t, const uint8_t *);
struct record {
    const uint8_t *msg, *sig, *pk;
    size_t sig_len;
    uint32_t alg;
};
size_t record_size(void) { return sizeof(struct record); }
static uint64_t ns(struct timespec t) {
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
int measure(verify_fn verify, const OQS_SIG *const *ctx, const struct record *records,
            const uint32_t *order, size_t count, uint64_t *elapsed) {
    struct timespec before, after;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &before)) return -1;
    for (size_t i = 0; i < count; ++i) {
        const struct record *r = &records[order[i]];
        if (verify(ctx[r->alg], r->msg, 32, r->sig, r->sig_len, r->pk) != 0) return 1;
    }
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &after)) return -1;
    *elapsed = ns(after) - ns(before);
    return 0;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha_file(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def loaded_oqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(None, 5)
        if len(fields) == 6:
            path = Path(fields[5])
            if path.name.startswith('liboqs.so') and path.is_file():
                paths.add(path.resolve())
    require(len(paths) == 1, f'Expected one loaded liboqs shared object, found {paths}')
    path = paths.pop()
    lib = ct.CDLL(str(path))
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = ct.c_char_p
    return lib, path


def compile_timer(folder):
    src, so = folder / 'timer.c', folder / 'timer.so'
    src.write_text(NATIVE)
    cc = shlex.split(os.environ.get('CC') or 'cc')
    subprocess.run([*cc, '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-fPIC', '-shared', str(src), '-o', str(so)], check=True)
    shim = ct.CDLL(str(so))
    shim.record_size.restype = ct.c_size_t
    require(shim.record_size() == ct.sizeof(Record), 'C record size mismatch')
    shim.measure.argtypes = [Verify, ct.POINTER(ct.c_void_p), ct.POINTER(Record), ct.POINTER(ct.c_uint32), ct.c_size_t, ct.POINTER(ct.c_uint64)]
    shim.measure.restype = ct.c_int
    version = subprocess.check_output([*cc, '--version'], text=True).splitlines()[0]
    return shim, version


def buf(data):
    return (U8 * len(data)).from_buffer_copy(data)


def corpus(reuse):
    records = (Record * (2 * N))()
    storage = []
    digest = hashlib.sha256()
    seen_keys = set()
    for alg, name in enumerate(ALGS):
        for start in range(0, N, reuse):
            with oqs.Signature(name) as signer:
                pk = signer.generate_keypair()
                require(pk not in seen_keys, 'Unexpected repeated generated key')
                seen_keys.add(pk)
                key_buf = buf(pk)
                storage.append(key_buf)
                for i in range(start, start + reuse):
                    label = f'Sitoshi/mixed-verify/v1/{name}/{i}'.encode('ascii')
                    msg = hashlib.sha256(label).digest()
                    sig = signer.sign(msg)
                    require(signer.verify(msg, sig, pk), 'Stock signature verification failed')
                    require(len(sig) == (666, 2420)[alg], 'Unexpected stock signature length')
                    msg_buf, sig_buf = buf(msg), buf(sig)
                    storage.extend((msg_buf, sig_buf))
                    records[alg * N + i] = Record(msg_buf, sig_buf, key_buf, len(sig), alg)
                    for value in (msg, pk, sig):
                        digest.update(len(value).to_bytes(4, 'little'))
                        digest.update(value)
    require(len(seen_keys) == 2 * N // reuse, 'Wrong key count')
    return records, storage, digest.hexdigest()


def schedules(rng):
    lanes = [list(range(N)), list(range(N, 2 * N))]
    for lane in lanes:
        rng.shuffle(lane)
    mask = [0] * N + [1] * N
    rng.shuffle(mask)
    patterns = ([0] * N + [1] * N, [1] * N + [0] * N, [0, 1] * N, [1, 0] * N, mask, [1 - x for x in mask])
    result = {}
    for label, pattern in zip(LABELS, patterns, strict=True):
        readers = [iter(lane) for lane in lanes]
        order = [next(readers[k]) for k in pattern]
        require(sorted(order) == list(range(2 * N)), f'Invalid permutation for {label}')
        require([i for i in order if i < N] == lanes[0] and [i for i in order if i >= N] == lanes[1], 'Within-algorithm order changed')
        result[label] = (ct.c_uint32 * len(order))(*order)
    return result


def execution_rows(rng):
    # Each schedule occupies every position once per cycle. Within a cycle,
    # each ordered pair of different schedules occurs once in adjacent slots.
    base = [0, 1, 5, 2, 4, 3]
    for _ in range(3):
        labels = list(LABELS)
        rng.shuffle(labels)
        rows = [[labels[(v + offset) % 6] for v in base] for offset in range(6)]
        require(len({(a, b) for row in rows for a, b in zip(row, row[1:])}) == 30, 'Carryover balance failed')
        rng.shuffle(rows)
        yield from rows


def panel(reuse, shim, verify, contexts):
    records, storage, corpus_sha = corpus(reuse)
    require(len(storage) == 4 * N + 2 * N // reuse, 'Unexpected buffer ownership')

    def run(order, expected=0):
        elapsed = ct.c_uint64()
        rc = shim.measure(verify, contexts, records, order, len(order), ct.byref(elapsed))
        require(rc == expected, f'Native verifier returned {rc}, expected {expected}')
        if expected == 0:
            require(elapsed.value > 0, 'Empty CPU timing')
        return elapsed.value

    for index in (0, N):
        single = (ct.c_uint32 * 1)(index)
        run(single)
        records[index].msg[0] ^= 1
        try:
            run(single, expected=1)
        finally:
            records[index].msg[0] ^= 1
        run(single)
    # Pre-touch both algorithms and warm every schedule. The timing panel is
    # steady-state and does not measure disk access or process startup.
    for order in schedules(random.Random(SEED - 1)).values():
        run(order)
    rng = random.Random(SEED)
    raw = []
    for row in execution_rows(random.Random(SEED + 1)):
        orders = schedules(rng)
        times = {name: run(orders[name]) for name in row}
        denom = times['group_fm'] + times['group_mf']
        raw.append({'order': row, 'thread_cpu_ns': times,
                    'alternate_over_group': (times['alternate_fm'] + times['alternate_mf']) / denom,
                    'shuffle_over_group': (times['shuffle_a'] + times['shuffle_b']) / denom})
    require(len(raw) == 18, 'Incomplete panel')
    summary = {}
    for metric in ('alternate_over_group', 'shuffle_over_group'):
        values = [r[metric] for r in raw]
        q1, _, q3 = statistics.quantiles(values, n=4, method='inclusive')
        summary[metric] = {'median': statistics.median(values), 'q1': q1, 'q3': q3,
                           'rounds_above_one': sum(v > 1 for v in values)}
    return {'checks_per_key': reuse, 'keys_per_algorithm': N // reuse,
            'corpus_sha256': corpus_sha, 'rounds': raw, 'paired_ratios': summary}


def main():
    available = sorted(os.sched_getaffinity(0))
    cpu = (available[1:] or available)[os.getpid() % max(1, len(available) - 1)]
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU pin failed')
    require(set(ALGS) <= set(oqs.get_enabled_sig_mechanisms()), 'Required algorithms unavailable')
    lib, lib_path = loaded_oqs()
    verify = Verify(('OQS_SIG_verify', lib))
    contexts = (ct.c_void_p * 2)()
    try:
        for i, name in enumerate(ALGS):
            contexts[i] = lib.OQS_SIG_new(name.encode('ascii'))
            require(contexts[i], f'Could not initialize {name}')
        with tempfile.TemporaryDirectory() as temp:
            shim, compiler = compile_timer(Path(temp))
            panels = [panel(reuse, shim, verify, contexts) for reuse in (1, 8)]
    finally:
        for ctx in contexts:
            if ctx:
                lib.OQS_SIG_free(ctx)
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity changed')
    cpu_model = next((line.partition(':')[2].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), platform.machine())
    report = {'schema_version': 1, 'benchmark': 'pq_mixed_verify_schedule',
              'scope': 'Steady-state native signature verification of synthetic payment digests',
              'algorithms': ALGS, 'checks_per_algorithm_per_schedule': N,
              'clock': 'CLOCK_THREAD_CPUTIME_ID', 'schedule_seed': SEED,
              'cpu': cpu, 'cpu_model': cpu_model, 'kernel': platform.release(),
              'compiler': compiler, 'python': platform.python_version(),
              'liboqs_version': lib.OQS_version().decode(), 'liboqs_sha256': sha_file(lib_path),
              'source_sha256': sha_file(Path(__file__)), 'panels': panels}
    encoded = json.dumps(report, indent=2, allow_nan=False) + '\n'
    require(len(json.loads(encoded)['panels']) == 2, 'Dataset serialization failed')
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as out:
        temp_path = Path(out.name)
        out.write(encoded)
    try:
        os.replace(temp_path, DATASET)
    finally:
        temp_path.unlink(missing_ok=True)
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), 'sha256': sha_file(DATASET),
                      'paired_ratios_by_checks_per_key': {p['checks_per_key']: p['paired_ratios'] for p in panels}}))


if __name__ == '__main__':
    main()
